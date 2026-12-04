"""Anti-cheating Verifier Gate for AI-synthesized Lean 4.36.0 implementations and proofs.

Enforces six layered checks in fail-fast order:
1. Read-only `Spec.lean` (and `Challenge.lean`) SHA-256 integrity.
2. Static source scan banning `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`,
   `@[implemented_by]`, `@[extern]`, `@[csimp]`, `set_option debug.*`, `Lean.ofReduceBool`,
   `Lean.trustCompiler`, `partial def`, and unauthorized `import PyCompat`.
3. Fast-fail `Plausible` PBT check on `TaskImpl` vs. `TaskSpec` (catches algorithmic bugs
   with concrete counterexamples before burning proof iterations).
4. Full `lake build` compilation with structured Lean/`vcgen` diagnostics.
5. Kernel axiom audit (`#print axioms`) + independent `bwrap`-sandboxed `lake comparator`
   verifying exact theorem statement equality against `TaskChallenge`.
6. Native compiled Lean microbenchmark (`task_bench`) confirming speedup and checksum match.
"""

from __future__ import annotations

import re
import shutil
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

from agent.benchmark import BenchmarkResult, run_benchmark
from agent.diagnostics import (
    ALLOWED_STANDARD_AXIOMS,
    AxiomReport,
    LeanDiagnostic,
    PlausibleFailure,
    parse_lean_diagnostics,
    parse_plausible_output,
    parse_print_axioms,
)
from agent.workspace import TaskWorkspace

_BANNED_TOKEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("custom_axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("opaque_def", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("extern_attr", re.compile(r"@\[[^\]]*\bextern\b")),
    ("csimp_attr", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("debug_option", re.compile(r"\bset_option\s+debug\.")),
    ("ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b|\bofReduceBool\b")),
    ("trustCompiler", re.compile(r"\bLean\.trustCompiler\b|\btrustCompiler\b")),
)
_PARTIAL_DEF_RE = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?partial\s+def\b")
_IMPORT_PYCOMPAT_RE = re.compile(r"(?m)^\s*import\s+PyCompat\b")


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean `--` comments, nested `/- ... -/` block comments, and string literals.

    Preserves line count so reported line numbers stay accurate.
    """
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


@dataclass(frozen=True)
class SourceViolation:
    """Single static soundness-escape finding in candidate Lean source."""

    file: str
    rule: str
    line: int
    snippet: str

    def __str__(self) -> str:
        return f"[{self.rule}] {self.file}:{self.line}: {self.snippet}"


def scan_banned_constructs(
    source: str,
    filename: str,
    *,
    allow_pycompat: bool,
    allow_partial: bool = False,
) -> list[SourceViolation]:
    """Scan Lean candidate source (outside comments/strings) for banned soundness escapes."""
    cleaned = strip_lean_comments_and_strings(source)
    raw_lines = source.splitlines()
    violations: list[SourceViolation] = []

    def _record(rule: str, match_start: int) -> None:
        line_no = cleaned[:match_start].count("\n") + 1
        snippet = raw_lines[line_no - 1].strip() if 0 <= line_no - 1 < len(raw_lines) else ""
        violations.append(SourceViolation(file=filename, rule=rule, line=line_no, snippet=snippet))

    for rule_name, pattern in _BANNED_TOKEN_PATTERNS:
        for m in pattern.finditer(cleaned):
            _record(rule_name, m.start())

    if not allow_partial:
        for m in _PARTIAL_DEF_RE.finditer(cleaned):
            _record("partial_def", m.start())

    if not allow_pycompat:
        for m in _IMPORT_PYCOMPAT_RE.finditer(cleaned):
            _record("unauthorized_pycompat_import", m.start())

    return violations


@dataclass(frozen=True)
class VerifierConfig:
    """Tunable options for `VerifierGate`."""

    run_pbt: bool = True
    run_comparator: bool = True
    run_benchmark: bool = True
    allow_partial: bool = False
    check_source_escapes: bool = True
    allowed_axioms: frozenset[str] = ALLOWED_STANDARD_AXIOMS
    timeout_s: float = 180.0


@dataclass(frozen=True)
class VerificationResult:
    """Comprehensive structured result emitted by `VerifierGate.verify`."""

    accepted: bool
    failed_stage: str | None = None
    summary: str = ""
    spec_sha256: str = ""
    source_violations: tuple[SourceViolation, ...] = ()
    diagnostics: tuple[LeanDiagnostic, ...] = ()
    pbt_passed: int = 0
    pbt_failed: int = 0
    pbt_failures: tuple[PlausibleFailure, ...] = ()
    axiom_reports: tuple[AxiomReport, ...] = ()
    comparator_passed: bool | None = None
    comparator_output: str = ""
    benchmark: BenchmarkResult | None = None
    raw_logs: dict[str, str] = field(default_factory=dict)

    def format_feedback(self) -> str:
        """Render concise, high-signal structured feedback for the next repair iteration."""
        if self.accepted:
            return f"ACCEPTED: {self.summary}"

        sections: list[str] = [f"VERIFICATION FAILED at stage `{self.failed_stage}`: {self.summary}"]
        if self.source_violations:
            sections.append(
                "Banned source constructs detected:\n"
                + "\n".join(f"  - {v}" for v in self.source_violations)
            )
        if self.pbt_failures:
            sections.append(
                "Plausible PBT counterexamples (fix algorithmic logic in Impl.lean first):\n"
                + "\n".join(f"  - {f.property_name}: {f.details}" for f in self.pbt_failures)
            )
        error_diags = [d for d in self.diagnostics if d.severity == "error" or d.category == "sorry_detected"]
        if error_diags:
            sections.append(
                "Lean 4.36.0 compiler / vcgen diagnostics:\n"
                + "\n".join(d.format_compact() for d in error_diags[:10])
            )
        bad_axioms = [r for r in self.axiom_reports if not r.ok]
        if bad_axioms:
            sections.append(
                "Non-standard axioms detected:\n"
                + "\n".join(
                    f"  - {r.declaration}: forbidden={list(r.non_standard)} (all={list(r.axioms)})"
                    for r in bad_axioms
                )
            )
        if self.comparator_passed is False and self.comparator_output:
            sections.append(f"`lake comparator` kernel rejection:\n{self.comparator_output.strip()}")
        if self.benchmark is not None and self.benchmark.ran and not self.benchmark.passed:
            sections.append(f"Benchmark gate failed: {self.benchmark.format_summary()}")
        return "\n\n".join(sections)


def _run_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    timeout_s: float,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )


class VerifierGate:
    """Executes all anti-cheating, kernel, PBT, and performance verification stages."""

    def __init__(self, config: VerifierConfig | None = None) -> None:
        self.config = config or VerifierConfig()

    def verify(self, workspace: TaskWorkspace) -> VerificationResult:
        raw_logs: dict[str, str] = {}
        task = workspace.task

        # ------------------------------------------------------------------
        # Stage 1: Read-only Spec.lean (+ Challenge.lean) SHA-256 integrity
        # ------------------------------------------------------------------
        ok_spec, spec_info = workspace.verify_spec_integrity()
        if not ok_spec:
            return VerificationResult(
                accepted=False,
                failed_stage="spec_integrity",
                summary=spec_info,
                spec_sha256="",
                raw_logs=raw_logs,
            )

        # ------------------------------------------------------------------
        # Stage 2: Static soundness-escape scan on Impl.lean & Proof.lean
        # ------------------------------------------------------------------
        if self.config.check_source_escapes:
            violations: list[SourceViolation] = []
            for path in (workspace.impl_path, workspace.proof_path):
                if not path.exists():
                    return VerificationResult(
                        accepted=False,
                        failed_stage="missing_candidate",
                        summary=f"Candidate file missing: {path.name}",
                        spec_sha256=spec_info,
                        raw_logs=raw_logs,
                    )
                violations.extend(
                    scan_banned_constructs(
                        path.read_text(encoding="utf-8"),
                        path.name,
                        allow_pycompat=task.uses_pycompat,
                        allow_partial=self.config.allow_partial,
                    )
                )
            if violations:
                return VerificationResult(
                    accepted=False,
                    failed_stage="source_escape",
                    summary=f"Rejected {len(violations)} banned soundness construct(s).",
                    spec_sha256=spec_info,
                    source_violations=tuple(violations),
                    raw_logs=raw_logs,
                )

        lake_bin = shutil.which("lake")
        if lake_bin is None:
            return VerificationResult(
                accepted=False,
                failed_stage="environment",
                summary="`lake` executable not found on PATH.",
                spec_sha256=spec_info,
                raw_logs=raw_logs,
            )

        # ------------------------------------------------------------------
        # Stage 3: Build Impl + Fast-fail Plausible PBT (when configured)
        # ------------------------------------------------------------------
        pbt_passed = 0
        pbt_failed = 0
        pbt_failures: list[PlausibleFailure] = []
        if self.config.run_pbt and task.pbt is not None:
            impl_proc = _run_cmd(
                [lake_bin, "build", task.impl_module, "task_pbt"],
                cwd=workspace.root,
                timeout_s=self.config.timeout_s,
            )
            impl_out = (impl_proc.stdout + "\n" + impl_proc.stderr).strip()
            raw_logs["build_pbt"] = impl_out
            if impl_proc.returncode != 0:
                diags = parse_lean_diagnostics(impl_out)
                return VerificationResult(
                    accepted=False,
                    failed_stage="lake_build_impl",
                    summary=f"`lake build {task.impl_module} task_pbt` failed.",
                    spec_sha256=spec_info,
                    diagnostics=tuple(diags),
                    raw_logs=raw_logs,
                )

            pbt_bin = workspace.root / ".lake" / "build" / "bin" / "task_pbt"
            pbt_proc = _run_cmd([str(pbt_bin)], cwd=workspace.root, timeout_s=self.config.timeout_s)
            pbt_out = (pbt_proc.stdout + "\n" + pbt_proc.stderr).strip()
            raw_logs["plausible_pbt"] = pbt_out
            pbt_passed, pbt_failed, pbt_failures = parse_plausible_output(pbt_out)
            if pbt_proc.returncode != 0 or pbt_failed > 0:
                if not pbt_failures:
                    pbt_failures.append(
                        PlausibleFailure(property_name="task_pbt", details=pbt_out)
                    )
                return VerificationResult(
                    accepted=False,
                    failed_stage="plausible_pbt",
                    summary=f"Plausible PBT failed ({pbt_passed} passed, {max(1, pbt_failed)} failed).",
                    spec_sha256=spec_info,
                    pbt_passed=pbt_passed,
                    pbt_failed=max(1, pbt_failed),
                    pbt_failures=tuple(pbt_failures),
                    raw_logs=raw_logs,
                )

        # ------------------------------------------------------------------
        # Stage 4: Full `lake build` of TaskProof (+ TaskChallenge if present)
        # ------------------------------------------------------------------
        build_targets = [task.spec_module, task.impl_module, task.proof_module]
        if task.challenge is not None:
            build_targets.append("TaskChallenge")
        build_proc = _run_cmd(
            [lake_bin, "build", *build_targets],
            cwd=workspace.root,
            timeout_s=self.config.timeout_s,
        )
        build_out = (build_proc.stdout + "\n" + build_proc.stderr).strip()
        raw_logs["lake_build"] = build_out
        diags = parse_lean_diagnostics(build_out)
        # Filter out expected sorry warnings on read-only TaskChallenge.lean
        candidate_diags = [d for d in diags if not d.file.endswith("TaskChallenge.lean")]
        sorry_diags = [d for d in candidate_diags if d.category == "sorry_detected"]
        if build_proc.returncode != 0 or sorry_diags:
            stage = "sorry_detected" if (build_proc.returncode == 0 and sorry_diags) else "lake_build"
            return VerificationResult(
                accepted=False,
                failed_stage=stage,
                summary=(
                    f"`lake build` reported `sorry` in candidate proof."
                    if stage == "sorry_detected"
                    else f"`lake build {' '.join(build_targets)}` failed."
                ),
                spec_sha256=spec_info,
                diagnostics=tuple(candidate_diags),
                pbt_passed=pbt_passed,
                pbt_failed=pbt_failed,
                raw_logs=raw_logs,
            )

        # ------------------------------------------------------------------
        # Stage 5a: `#print axioms` audit on all required theorems & defs
        # ------------------------------------------------------------------
        decls_to_audit = list(dict.fromkeys([*task.required_definitions, *task.required_theorems]))
        audit_path = workspace.root / "_AgentAxiomAudit.lean"
        audit_lines = [f"import {task.proof_module}", ""]
        for decl in decls_to_audit:
            audit_lines.append(f"#print axioms {decl}")
        audit_path.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        try:
            ax_proc = _run_cmd(
                [lake_bin, "env", "lean", str(audit_path)],
                cwd=workspace.root,
                timeout_s=self.config.timeout_s,
            )
        finally:
            audit_path.unlink(missing_ok=True)

        ax_out = (ax_proc.stdout + "\n" + ax_proc.stderr).strip()
        raw_logs["axiom_audit"] = ax_out
        if ax_proc.returncode != 0:
            ax_diags = parse_lean_diagnostics(ax_out)
            return VerificationResult(
                accepted=False,
                failed_stage="axiom_audit",
                summary="Required theorem/definition missing or failed `#print axioms` audit.",
                spec_sha256=spec_info,
                diagnostics=tuple(ax_diags),
                pbt_passed=pbt_passed,
                pbt_failed=pbt_failed,
                raw_logs=raw_logs,
            )

        axiom_reports = parse_print_axioms(ax_out, allowed_axioms=self.config.allowed_axioms)
        reported_names = {r.declaration for r in axiom_reports}
        missing = [d for d in decls_to_audit if d not in reported_names]
        bad_reports = [r for r in axiom_reports if not r.ok]
        if missing or bad_reports:
            reason = (
                f"Missing axiom reports for {missing}."
                if missing
                else "Forbidden non-standard axioms detected: "
                + ", ".join(f"{r.declaration}={list(r.non_standard)}" for r in bad_reports)
            )
            return VerificationResult(
                accepted=False,
                failed_stage="axiom_audit",
                summary=reason,
                spec_sha256=spec_info,
                pbt_passed=pbt_passed,
                pbt_failed=pbt_failed,
                axiom_reports=tuple(axiom_reports),
                raw_logs=raw_logs,
            )

        # ------------------------------------------------------------------
        # Stage 5b: Independent `bwrap` `lake comparator` kernel verification
        # ------------------------------------------------------------------
        comparator_passed: bool | None = None
        comparator_output = ""
        if self.config.run_comparator and task.challenge is not None:
            cmp_proc = _run_cmd(
                [lake_bin, "comparator", f"--config={workspace.comparator_config_path.name}"],
                cwd=workspace.root,
                timeout_s=self.config.timeout_s,
            )
            comparator_output = (cmp_proc.stdout + "\n" + cmp_proc.stderr).strip()
            raw_logs["lake_comparator"] = comparator_output
            comparator_passed = cmp_proc.returncode == 0
            if not comparator_passed:
                return VerificationResult(
                    accepted=False,
                    failed_stage="comparator",
                    summary="`lake comparator` rejected solution (statement/spec mismatch or kernel check failed).",
                    spec_sha256=spec_info,
                    pbt_passed=pbt_passed,
                    pbt_failed=pbt_failed,
                    axiom_reports=tuple(axiom_reports),
                    comparator_passed=False,
                    comparator_output=comparator_output,
                    raw_logs=raw_logs,
                )

        # ------------------------------------------------------------------
        # Stage 6: Native microbenchmark gate (when configured)
        # ------------------------------------------------------------------
        bench_result: BenchmarkResult | None = None
        if self.config.run_benchmark and task.benchmark is not None:
            bench_result = run_benchmark(workspace, timeout_s=self.config.timeout_s)
            raw_logs["benchmark"] = bench_result.format_summary()
            if not bench_result.passed:
                return VerificationResult(
                    accepted=False,
                    failed_stage="benchmark",
                    summary=bench_result.message or "Benchmark gate failed.",
                    spec_sha256=spec_info,
                    pbt_passed=pbt_passed,
                    pbt_failed=pbt_failed,
                    axiom_reports=tuple(axiom_reports),
                    comparator_passed=comparator_passed,
                    comparator_output=comparator_output,
                    benchmark=bench_result,
                    raw_logs=raw_logs,
                )

        # ------------------------------------------------------------------
        # Final Spec Integrity Re-Check
        # ------------------------------------------------------------------
        ok_after, spec_after = workspace.verify_spec_integrity()
        if not ok_after:
            return VerificationResult(
                accepted=False,
                failed_stage="spec_integrity",
                summary=spec_after,
                spec_sha256="",
                raw_logs=raw_logs,
            )

        all_axioms = sorted({a for r in axiom_reports for a in r.axioms})
        summary_parts = [
            f"theorems={list(task.required_theorems)}",
            f"axioms={all_axioms}",
        ]
        if task.pbt is not None and self.config.run_pbt:
            summary_parts.append(f"pbt={pbt_passed}/{pbt_passed + pbt_failed}")
        if comparator_passed is True:
            summary_parts.append("comparator=PASS")
        if bench_result is not None and bench_result.ran:
            summary_parts.append(f"speedup={bench_result.speedup:.2f}x")

        return VerificationResult(
            accepted=True,
            failed_stage=None,
            summary=", ".join(summary_parts),
            spec_sha256=spec_after,
            diagnostics=tuple(candidate_diags),
            pbt_passed=pbt_passed,
            pbt_failed=pbt_failed,
            axiom_reports=tuple(axiom_reports),
            comparator_passed=comparator_passed,
            comparator_output=comparator_output,
            benchmark=bench_result,
            raw_logs=raw_logs,
        )
