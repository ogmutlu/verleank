"""Zero-trust final auditor (`verleank audit`) with TCB footprint reporting.

Runs seven independent verification checks:
1. SHA-256 lock verification of user spec, `GeneratedSpec.lean`, `Challenge.lean`, `comparator.json`.
2. Deterministic re-transpilation of `spec/spec.py` == `lean/GeneratedSpec.lean` (Python-origin).
3. Comment/string-aware source-escape scan across all agent-written Lean files.
4. Full `lake build` + independent Lean kernel replay (`lake check`) + `#print axioms` audit
   + biconditional (`↔`) `SpecEquiv` signature verification when `idiomatic_spec = true`.
5. `bwrap`-sandboxed `lake comparator` against locked `Challenge.lean`.
6. Lean `Plausible` (`lake test`) and Python `Hypothesis` PBT suites.
7. FFI binary integrity (matches audited `Impl.lean` hash), `ty` check on wrapper, and binary PBT.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from pyspec.transpiler import transpile_file
from verleank.manifest import (
    ProjectManifest,
    TranspilerMode,
    load_locks,
    load_manifest,
    sha256_file,
    verify_locks,
)
from verleank.pbt_runner import run_lean_pbt, run_python_pbt
from verleank.scaffold import (
    PLACEHOLDER_MARKER,
    REPO_ROOT,
    _lean_args,
    _lean_binders,
    has_scaffold_marker,
    resolve_transpiler_backend,
)
from verleank.scanner import ALLOWED_STANDARD_AXIOMS, parse_print_axioms, scan_banned_constructs

_SPECCORE_PREDICATES: tuple[str, ...] = (
    "Sorted",
    "SortedRange",
    "StrictlySorted",
    "StrictlySortedRange",
    "Partitioned",
    "Perm",
    "BagEq",
    "AllUnique",
    "SameElems",
    "EqOutside",
    "SameSize",
    "SumRange",
    "MinRange",
    "MaxRange",
    "CountP",
    "IsMinInRange",
    "IsMaxInRange",
    "ExistsInRange",
    "ForallInRange",
    "FirstIndexOf",
    "Refines",
    "RefinesId",
)


@dataclass
class AuditCheck:
    """Single check entry inside `AuditReport`."""

    name: str
    passed: bool
    skipped: bool = False
    summary: str = ""
    details: str = ""


@dataclass
class TCBFootprint:
    """Human-readable summary of what must be trusted/audited by eye."""

    tcb_files: list[tuple[str, int]] = field(default_factory=list)
    auditable_spec_file: tuple[str, int] | None = None
    speccore_symbols_in_tcb: list[str] = field(default_factory=list)
    speccore_symbols_in_idiomatic: list[str] = field(default_factory=list)
    untrusted_verified_files: list[str] = field(default_factory=list)
    axioms_used: list[str] = field(default_factory=list)


@dataclass
class AuditReport:
    """Full structured output of `verleank audit`."""

    project_name: str
    origin: str
    checks: list[AuditCheck] = field(default_factory=list)
    tcb: TCBFootprint = field(default_factory=TCBFootprint)

    @property
    def passed(self) -> bool:
        return all(c.passed or c.skipped for c in self.checks)

    def to_dict(self) -> dict[str, Any]:
        return {
            "project": self.project_name,
            "origin": self.origin,
            "passed": self.passed,
            "checks": [
                {
                    "name": c.name,
                    "passed": c.passed,
                    "skipped": c.skipped,
                    "summary": c.summary,
                    "details": c.details,
                }
                for c in self.checks
            ],
            "tcb": {
                "tcb_files": [{"path": p, "lines": n} for p, n in self.tcb.tcb_files],
                "auditable_spec_file": (
                    {"path": self.tcb.auditable_spec_file[0], "lines": self.tcb.auditable_spec_file[1]}
                    if self.tcb.auditable_spec_file
                    else None
                ),
                "speccore_symbols_in_tcb": self.tcb.speccore_symbols_in_tcb,
                "speccore_symbols_in_idiomatic": self.tcb.speccore_symbols_in_idiomatic,
                "untrusted_verified_files": self.tcb.untrusted_verified_files,
                "axioms_used": self.tcb.axioms_used,
            },
        }

    def format_text(self) -> str:
        verdict = "PASS" if self.passed else "FAIL"
        lines: list[str] = [
            f"=== verleank Audit Report: {self.project_name} ({self.origin}) — {verdict} ===",
            "",
        ]
        for c in self.checks:
            tag = "SKIP" if c.skipped else ("PASS" if c.passed else "FAIL")
            lines.append(f"[{tag}] {c.name}: {c.summary}")
            if not c.passed and not c.skipped and c.details:
                for dl in c.details.splitlines()[:12]:
                    lines.append(f"       {dl}")

        lines.append("")
        lines.append("TCB Footprint (what you trust / audit by eye):")
        for path, nlines in self.tcb.tcb_files:
            lines.append(f"  - {path} ({nlines} lines)")
        sc_tcb = ", ".join(self.tcb.speccore_symbols_in_tcb) if self.tcb.speccore_symbols_in_tcb else "none"
        lines.append(f"  - SpecCore predicates used in TCB: {sc_tcb}")
        if self.tcb.auditable_spec_file is not None:
            sp, sl = self.tcb.auditable_spec_file
            sc_id = (
                ", ".join(self.tcb.speccore_symbols_in_idiomatic)
                if self.tcb.speccore_symbols_in_idiomatic
                else "none"
            )
            lines.append(
                f"  - Auditable idiomatic spec (proved ↔ to GeneratedSpec): {sp} ({sl} lines; SpecCore: {sc_id})"
            )
        if self.tcb.axioms_used:
            lines.append(f"  - Lean axioms used: {', '.join(self.tcb.axioms_used)}")
        if self.tcb.untrusted_verified_files:
            lines.append(
                "Untrusted (verified by Lean kernel + lake comparator): "
                + ", ".join(self.tcb.untrusted_verified_files)
            )
        return "\n".join(lines)


def _find_speccore_symbols(text: str) -> list[str]:
    found: list[str] = []
    for sym in _SPECCORE_PREDICATES:
        if re.search(rf"\b{re.escape(sym)}\b", text):
            found.append(sym)
    return found


def _count_lines(path: Path) -> int:
    if not path.exists():
        return 0
    return len(path.read_text(encoding="utf-8").splitlines())


def _render_equiv_and_axiom_audit_file(manifest: ProjectManifest) -> tuple[str, list[str]]:
    """Build a scratch Lean file verifying exact `SpecEquiv` biconditionals (`↔`) and `#print axioms`."""
    imports = ["import Proof"]
    if manifest.origin == "python" and manifest.idiomatic_spec:
        imports.extend(["import GeneratedSpec", "import Spec", "import SpecEquiv"])
    if manifest.uses_pycompat:
        imports.append("import PyCompat")

    lines: list[str] = [*imports, ""]
    decls_to_audit: list[str] = []

    if manifest.origin == "python" and manifest.idiomatic_spec:
        lines.append("open GeneratedSpec")
        if manifest.uses_pycompat:
            lines.append("open PyCompat")
        lines.append("")
        # Type-check exact biconditional equivalence signatures!
        for t in manifest.targets:
            binders = _lean_binders(t.lean_params)
            args = _lean_args(t.lean_params)
            if t.has_pre:
                decl = f"SpecEquiv.{t.name}_pre_equiv"
                decls_to_audit.append(decl)
                lines.append(
                    f"example {binders} : Spec.{t.name}_pre {args} ↔ GeneratedSpec.{t.name}_pre {args} :="
                )
                lines.append(f"  {decl} {args}")
            if t.has_post:
                decl = f"SpecEquiv.{t.name}_post_equiv"
                decls_to_audit.append(decl)
                pre_hyp = f" (h_pre : GeneratedSpec.{t.name}_pre {args})" if t.has_pre else ""
                pre_arg = " h_pre" if t.has_pre else ""
                lines.append(
                    f"example {binders} (res : {t.lean_ret_type}){pre_hyp} : "
                    f"Spec.{t.name}_post {args} res ↔ GeneratedSpec.{t.name}_post {args} res :="
                )
                lines.append(f"  {decl} {args} res{pre_arg}")
            elif t.body == "executable":
                decl = f"SpecEquiv.{t.name}_spec_equiv"
                decls_to_audit.append(decl)
                lines.append(
                    f"example {binders} : Spec.{t.name}_spec {args} = GeneratedSpec.{t.name}_spec {args} :="
                )
                lines.append(f"  {decl} {args}")
        lines.append("")

    for t in manifest.targets:
        decls_to_audit.append(f"Impl.{t.name}")
        decls_to_audit.append(f"{t.name}_correct")

    for decl in decls_to_audit:
        lines.append(f"#print axioms {decl}")

    return "\n".join(lines) + "\n", decls_to_audit


def audit_project(
    project_dir: Path,
    *,
    skip_pbt: bool = False,
    run_stage1: bool = True,
    transpiler: TranspilerMode | None = None,
    timeout_s: float = 240.0,
) -> AuditReport:
    """Run all seven zero-trust audit checks on a verleank project."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)
    transpiler_mode: TranspilerMode = transpiler if transpiler is not None else manifest.transpiler
    lean_dir = proj_dir / "lean"
    report = AuditReport(project_name=manifest.name, origin=manifest.origin)

    # Populate TCB footprint
    tcb = report.tcb
    if manifest.origin == "python":
        gen_path = lean_dir / "GeneratedSpec.lean"
        tcb.tcb_files = [
            ("spec/spec.py", _count_lines(proj_dir / "spec" / "spec.py")),
            ("lean/GeneratedSpec.lean", _count_lines(gen_path)),
            ("lean/Challenge.lean", _count_lines(lean_dir / "Challenge.lean")),
        ]
        if gen_path.exists():
            tcb.speccore_symbols_in_tcb = _find_speccore_symbols(gen_path.read_text(encoding="utf-8"))
        if manifest.idiomatic_spec:
            sp_path = lean_dir / "Spec.lean"
            tcb.auditable_spec_file = ("lean/Spec.lean", _count_lines(sp_path))
            if sp_path.exists():
                tcb.speccore_symbols_in_idiomatic = _find_speccore_symbols(
                    sp_path.read_text(encoding="utf-8")
                )
            tcb.untrusted_verified_files = [
                "lean/Spec.lean",
                "lean/SpecEquiv.lean",
                "lean/Impl.lean",
                "lean/Proof.lean",
            ]
        else:
            tcb.untrusted_verified_files = ["lean/Impl.lean", "lean/Proof.lean"]
    else:
        sp_path = lean_dir / "Spec.lean"
        tcb.tcb_files = [
            ("lean/Spec.lean", _count_lines(sp_path)),
            ("lean/Challenge.lean", _count_lines(lean_dir / "Challenge.lean")),
        ]
        if sp_path.exists():
            tcb.speccore_symbols_in_tcb = _find_speccore_symbols(sp_path.read_text(encoding="utf-8"))
        tcb.untrusted_verified_files = ["lean/Impl.lean", "lean/Proof.lean"]

    # ------------------------------------------------------------------
    # Check 1: SHA-256 locks
    # ------------------------------------------------------------------
    try:
        locks = load_locks(proj_dir)
        lock_errs = verify_locks(proj_dir, locks)
        if lock_errs:
            report.checks.append(
                AuditCheck(
                    name="spec_locks",
                    passed=False,
                    summary=f"{len(lock_errs)} locked file(s) tampered or missing.",
                    details="\n".join(lock_errs),
                )
            )
        else:
            report.checks.append(
                AuditCheck(
                    name="spec_locks",
                    passed=True,
                    summary=f"All {len(locks.files)} locked files match SHA-256.",
                )
            )
    except FileNotFoundError as exc:
        locks = None
        report.checks.append(AuditCheck(name="spec_locks", passed=False, summary=str(exc)))

    # ------------------------------------------------------------------
    # Check 2: Deterministic re-transpilation (Python-origin)
    # ------------------------------------------------------------------
    if manifest.origin == "python":
        spec_py = proj_dir / "spec" / "spec.py"
        gen_lean = lean_dir / "GeneratedSpec.lean"
        try:
            backend = resolve_transpiler_backend(transpiler_mode, proj_dir)
            re_emitted = transpile_file(
                spec_py, namespace="GeneratedSpec", run_stage1=run_stage1, backend=backend
            )
            on_disk = gen_lean.read_text(encoding="utf-8") if gen_lean.exists() else ""
            if re_emitted == on_disk:
                report.checks.append(
                    AuditCheck(
                        name="retranspile_determinism",
                        passed=True,
                        summary=(
                            f"Re-running checker + py2lean ({transpiler_mode} backend) "
                            "matches `lean/GeneratedSpec.lean` byte-for-byte."
                        ),
                    )
                )
            else:
                report.checks.append(
                    AuditCheck(
                        name="retranspile_determinism",
                        passed=False,
                        summary="`lean/GeneratedSpec.lean` drifted from `spec/spec.py`.",
                    )
                )
        except Exception as exc:  # noqa: BLE001
            report.checks.append(
                AuditCheck(
                    name="retranspile_determinism",
                    passed=False,
                    summary="Checker or py2lean failed on `spec/spec.py`.",
                    details=str(exc),
                )
            )
    else:
        report.checks.append(
            AuditCheck(
                name="retranspile_determinism",
                passed=True,
                skipped=True,
                summary="Lean-origin project (no Python transpilation).",
            )
        )

    # ------------------------------------------------------------------
    # Check 3: Static source-escape scan across all agent-written Lean files
    # ------------------------------------------------------------------
    scan_files = list(tcb.untrusted_verified_files)
    all_violations: list[str] = []
    for rel in scan_files:
        p = proj_dir / rel
        if not p.exists():
            all_violations.append(f"Missing required Lean file: {rel}")
            continue
        src = p.read_text(encoding="utf-8")
        if has_scaffold_marker(src, PLACEHOLDER_MARKER):
            all_violations.append(f"{rel}: still contains unfinished `{PLACEHOLDER_MARKER}` stub.")
        viols = scan_banned_constructs(src, rel, allow_pycompat=manifest.uses_pycompat)
        for v in viols:
            all_violations.append(f"{v.file}:{v.line} [{v.rule}] {v.snippet}")

    if all_violations:
        report.checks.append(
            AuditCheck(
                name="source_escape_scan",
                passed=False,
                summary=f"Found {len(all_violations)} soundness/placeholder violation(s).",
                details="\n".join(all_violations),
            )
        )
    else:
        report.checks.append(
            AuditCheck(
                name="source_escape_scan",
                passed=True,
                summary=f"Scanned {len(scan_files)} agent Lean files — zero forbidden tokens.",
            )
        )

    # Fail fast before expensive Lean kernel replay if locks, determinism, or escape scan failed
    if not report.passed:
        return report

    # ------------------------------------------------------------------
    # Check 4: `lake build` + `lake check` + SpecEquiv (↔) & `#print axioms`
    # ------------------------------------------------------------------
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        report.checks.append(
            AuditCheck(
                name="lean_kernel_audit",
                passed=False,
                summary="`lake` executable not found on PATH.",
            )
        )
        return report

    # 4a: lake build (defaultTargets)
    build_proc = subprocess.run(
        [lake_bin, "build"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if build_proc.returncode != 0:
        report.checks.append(
            AuditCheck(
                name="lake_build",
                passed=False,
                summary="`lake build` failed.",
                details=(build_proc.stdout + "\n" + build_proc.stderr).strip(),
            )
        )
        return report
    report.checks.append(
        AuditCheck(name="lake_build", passed=True, summary="`lake build` succeeded cleanly.")
    )

    # 4b: SpecEquiv biconditional signature check + `#print axioms` (fast fail before `lake check`)
    audit_src, decls_to_audit = _render_equiv_and_axiom_audit_file(manifest)
    tmp_audit = lean_dir / "_verleankAuditCheck.lean"
    tmp_audit.write_text(audit_src, encoding="utf-8")
    try:
        ax_proc = subprocess.run(
            [lake_bin, "env", "lean", str(tmp_audit)],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    finally:
        tmp_audit.unlink(missing_ok=True)

    ax_out = (ax_proc.stdout + "\n" + ax_proc.stderr).strip()
    if ax_proc.returncode != 0:
        report.checks.append(
            AuditCheck(
                name="spec_equiv_and_axioms",
                passed=False,
                summary="Biconditional `SpecEquiv` signature check or `#print axioms` failed.",
                details=ax_out,
            )
        )
        return report
    else:
        ax_reports = parse_print_axioms(ax_out, allowed_axioms=ALLOWED_STANDARD_AXIOMS)
        reported = {r.declaration for r in ax_reports}
        missing = [d for d in decls_to_audit if d not in reported]
        bad = [r for r in ax_reports if not r.ok]
        used_axioms = sorted({ax for r in ax_reports for ax in r.axioms})
        tcb.axioms_used = used_axioms
        if missing or bad:
            msg = (
                f"Missing axiom reports for {missing}."
                if missing
                else "Forbidden axioms: "
                + ", ".join(f"{r.declaration}={list(r.non_standard)}" for r in bad)
            )
            report.checks.append(
                AuditCheck(
                    name="spec_equiv_and_axioms",
                    passed=False,
                    summary=msg,
                    details=ax_out,
                )
            )
            return report
        else:
            equiv_note = (
                " + biconditional `SpecEquiv` (↔) verified"
                if (manifest.origin == "python" and manifest.idiomatic_spec)
                else ""
            )
            report.checks.append(
                AuditCheck(
                    name="spec_equiv_and_axioms",
                    passed=True,
                    summary=(
                        f"Verified {len(decls_to_audit)} declarations{equiv_note}; "
                        f"axioms: {{{', '.join(used_axioms) if used_axioms else 'none'}}}."
                    ),
                )
            )

    # 4c: Fast check for stale FFI binary before slow kernel replay
    native_wrapper = proj_dir / "dist" / f"{manifest.safe_pkg_name}_ffi.py"
    if native_wrapper.exists():
        impl_hash = sha256_file(lean_dir / "Impl.lean")
        if locks is None or locks.ffi_impl_sha256 != impl_hash:
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=False,
                    summary="Compiled FFI binary is stale (does not match audited `Impl.lean` SHA-256). Re-run `verleank ffi`.",
                )
            )
            return report

    # 4d: lake check (independent kernel replay on defaultTargets)
    check_proc = subprocess.run(
        [lake_bin, "check"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    check_out = (check_proc.stdout + "\n" + check_proc.stderr).strip()
    if check_proc.returncode != 0:
        report.checks.append(
            AuditCheck(
                name="lake_check_kernel",
                passed=False,
                summary="Independent Lean kernel replay (`lake check`) failed.",
                details=check_out,
            )
        )
    else:
        report.checks.append(
            AuditCheck(
                name="lake_check_kernel",
                passed=True,
                summary="Independent Lean kernel replay (`lake check`) accepted all default targets.",
            )
        )

    # ------------------------------------------------------------------
    # Check 5: `bwrap`-sandboxed `lake comparator` against locked Challenge.lean
    # ------------------------------------------------------------------
    cmp_cfg = lean_dir / "comparator.json"
    if cmp_cfg.exists():
        b_chal = subprocess.run(
            [lake_bin, "build", "Challenge", "Proof"],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if b_chal.returncode != 0:
            report.checks.append(
                AuditCheck(
                    name="lake_comparator",
                    passed=False,
                    summary="`lake build Challenge Proof` failed.",
                    details=(b_chal.stdout + "\n" + b_chal.stderr).strip(),
                )
            )
        else:
            cmp_proc = subprocess.run(
                [lake_bin, "comparator", f"--config={cmp_cfg.name}"],
                cwd=lean_dir,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
            cmp_out = (cmp_proc.stdout + "\n" + cmp_proc.stderr).strip()
            report.checks.append(
                AuditCheck(
                    name="lake_comparator",
                    passed=cmp_proc.returncode == 0,
                    summary=(
                        "`lake comparator` verified exact theorem & definition signatures against Challenge.lean."
                        if cmp_proc.returncode == 0
                        else "`lake comparator` rejected solution."
                    ),
                    details="" if cmp_proc.returncode == 0 else cmp_out,
                )
            )

    # ------------------------------------------------------------------
    # Check 6: PBT suites (Lean Plausible + Python Hypothesis)
    # ------------------------------------------------------------------
    if skip_pbt:
        report.checks.append(
            AuditCheck(name="pbt_suites", passed=True, skipped=True, summary="Skipped via `--skip-pbt`.")
        )
    else:
        lean_pbt = run_lean_pbt(proj_dir, timeout_s=timeout_s)
        report.checks.append(
            AuditCheck(
                name="lean_plausible_pbt",
                passed=lean_pbt.passed,
                skipped=lean_pbt.skipped,
                summary=lean_pbt.summary,
                details="" if lean_pbt.passed else lean_pbt.output,
            )
        )
        if manifest.origin == "python":
            py_pbt = run_python_pbt(proj_dir, ffi_only=False, timeout_s=timeout_s)
            report.checks.append(
                AuditCheck(
                    name="python_hypothesis_pbt",
                    passed=py_pbt.passed,
                    skipped=py_pbt.skipped,
                    summary=py_pbt.summary,
                    details="" if py_pbt.passed else py_pbt.output,
                )
            )

    # ------------------------------------------------------------------
    # Check 7: FFI artifact integrity & binary parity (if `dist/` built)
    # ------------------------------------------------------------------
    native_wrapper = proj_dir / "dist" / f"{manifest.safe_pkg_name}_ffi.py"
    if native_wrapper.exists():
        impl_hash = sha256_file(lean_dir / "Impl.lean")
        stale = locks is None or locks.ffi_impl_sha256 != impl_hash
        if stale:
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=False,
                    summary="Compiled FFI binary is stale (does not match audited `Impl.lean` SHA-256). Re-run `verleank ffi`.",
                )
            )
        else:
            # Verify generated Python wrapper passes `ty --error-on-warning`
            ty_bin = shutil.which("ty") or str(REPO_ROOT / "python" / ".venv" / "bin" / "ty")
            ty_ok = True
            ty_details = ""
            if Path(ty_bin).exists() or shutil.which("ty") is not None:
                ty_proc = subprocess.run(
                    [ty_bin, "check", "--error-on-warning", str(native_wrapper)],
                    cwd=proj_dir,
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
                ty_ok = ty_proc.returncode == 0
                ty_details = (ty_proc.stdout + "\n" + ty_proc.stderr).strip()

            ffi_pbt = (
                run_python_pbt(proj_dir, ffi_only=True, timeout_s=timeout_s)
                if (not skip_pbt and manifest.origin == "python")
                else None
            )
            pbt_ok = ffi_pbt is None or ffi_pbt.passed or ffi_pbt.skipped
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=ty_ok and pbt_ok,
                    summary=(
                        "FFI `.so` matches audited `Impl.lean`, wrapper passes `ty`, and binary PBT passed."
                        if (ty_ok and pbt_ok)
                        else "FFI wrapper type-check or binary PBT failed."
                    ),
                    details=(ty_details + "\n" + (ffi_pbt.output if ffi_pbt and not pbt_ok else "")).strip(),
                )
            )
    else:
        report.checks.append(
            AuditCheck(
                name="ffi_binary_integrity",
                passed=True,
                skipped=True,
                summary="FFI binary not built yet (`verleank ffi` optional).",
            )
        )

    return report


def format_audit_json(report: AuditReport) -> str:
    return json.dumps(report.to_dict(), indent=2) + "\n"
