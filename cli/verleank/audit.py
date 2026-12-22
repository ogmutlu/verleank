"""Zero-trust final auditor (`verleank audit`) with TCB footprint reporting.

Runs seven independent verification checks:
1. SHA-256 lock verification of user spec, `GeneratedSpec.lean`, `Challenge.lean`, `comparator.json`.
2. Deterministic re-transpilation of `spec/spec.py` == `lean/GeneratedSpec.lean` (Python-origin).
3. Comment/string-aware source-escape scan across all agent-written Lean files.
4. Full `lake build` + fast-fail `#print axioms` & biconditional (`↔`) `SpecEquiv` check.
5. `bwrap`-sandboxed `lake comparator` (independent Lean kernel replay, axiom check, and exact
   theorem / definition-hole matching against locked `Challenge.lean`, including `Spec` &
   `SpecEquiv` in `idiomatic` (`↔`) or `extend` (`→`) mode).
6. Lean `Plausible` (`lake test`) and Python `Hypothesis` PBT suites.
7. FFI binary integrity (matches audited `Impl.lean` hash), `ty` check on wrapper, and binary PBT.
"""

from __future__ import annotations

import contextlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from collections.abc import Generator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from pyspec.transpiler import transpile_file_split
from verleank.manifest import (
    ProjectManifest,
    TranspilerMode,
    ffi_source_hash,
    load_locks,
    load_manifest,
    spec_fingerprint,
    verify_ffi_artifact_locks,
    verify_locks,
)
from verleank.lean_sandbox import LeanRunner, LeanSandboxError, is_lake_package, make_lean_runner
from verleank.pbt_runner import run_lean_pbt, run_python_pbt
from verleank.sandbox import AgentSandbox, SandboxError, escaping_symlinks
from verleank.scaffold import (
    PLACEHOLDER_MARKER,
    REPO_ROOT,
    _lean_args,
    _lean_binders,
    has_scaffold_marker,
    resolve_transpiler_backend,
)
from verleank.scanner import (
    ALLOWED_STANDARD_AXIOMS,
    parse_print_axioms,
    scan_banned_constructs,
    strip_lean_comments_and_strings,
)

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
    spec_relations: list[tuple[str, str]] = field(default_factory=list)
    speccore_symbols_in_tcb: list[str] = field(default_factory=list)
    speccore_symbols_in_idiomatic: list[str] = field(default_factory=list)
    untrusted_verified_files: list[str] = field(default_factory=list)
    axioms_used: list[str] = field(default_factory=list)
    ffi_preconditions: list[tuple[str, str]] = field(default_factory=list)
    # Rust + Aeneas only: external translators whose Rust -> Lean model is trusted (name, version)
    trusted_toolchain: list[tuple[str, str]] = field(default_factory=list)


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
        payload = self._base_dict()
        if self.tcb.trusted_toolchain:
            payload["tcb"]["trusted_toolchain"] = [
                {"name": name, "version": version} for name, version in self.tcb.trusted_toolchain
            ]
        return payload

    def _base_dict(self) -> dict[str, Any]:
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
                "spec_relations": [
                    {"target": tgt, "relation": rel} for tgt, rel in self.tcb.spec_relations
                ],
                "speccore_symbols_in_tcb": self.tcb.speccore_symbols_in_tcb,
                "speccore_symbols_in_idiomatic": self.tcb.speccore_symbols_in_idiomatic,
                "untrusted_verified_files": self.tcb.untrusted_verified_files,
                "axioms_used": self.tcb.axioms_used,
                "ffi_preconditions": [
                    {"target": tgt, "status": st} for tgt, st in self.tcb.ffi_preconditions
                ],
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
                f"  - Idiomatic spec in TCB: {sp} ({sl} lines; SpecCore: {sc_id})"
            )
        if self.tcb.spec_relations:
            rel_summary = ", ".join(f"{tgt} ({rel})" for tgt, rel in self.tcb.spec_relations)
            lines.append(f"  - Spec.lean contract relation: {rel_summary}")
        if self.tcb.trusted_toolchain:
            tools = ", ".join(f"{name} {version}".strip() for name, version in self.tcb.trusted_toolchain)
            lines.append(f"  - Trusted Rust → Lean translation: {tools}")
        if self.tcb.axioms_used:
            lines.append(f"  - Lean axioms used: {', '.join(self.tcb.axioms_used)}")
        if self.tcb.ffi_preconditions:
            pre_summary = ", ".join(f"{tgt} ({st})" for tgt, st in self.tcb.ffi_preconditions)
            lines.append(f"  - FFI preconditions: {pre_summary}")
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


def _external_path_requires(lean_dir: Path) -> list[tuple[str, Path]]:
    """Return `(name, resolved_dir)` for `[[require]] path = ...` Lake packages outside `lean_dir`."""
    lakefile = lean_dir / "lakefile.toml"
    if not lakefile.exists():
        return []
    try:
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    except ValueError:
        return []
    lean_abs = lean_dir.resolve()
    external: list[tuple[str, Path]] = []
    for req in data.get("require", []):
        if (
            isinstance(req, dict)
            and isinstance(req.get("name"), str)
            and isinstance(req.get("path"), str)
        ):
            dep_abs = (lean_abs / req["path"]).resolve()
            try:
                dep_abs.relative_to(lean_abs)
            except ValueError:
                if is_lake_package(dep_abs):
                    external.append((req["name"], dep_abs))
    return external


def _copy_if_exists(src: Path, dst: Path) -> None:
    if src.is_dir():
        shutil.copytree(
            src,
            dst,
            dirs_exist_ok=True,
            ignore=shutil.ignore_patterns(".git", "__pycache__"),
        )
    elif src.is_file():
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)


def _stage_verleank_dep(src_lean_dir: Path, dst_pkg_dir: Path, *, include_plausible: bool) -> None:
    """Stage a minimal self-contained `verleank` (`SpecCore`) package for `bwrap`."""
    dst_pkg_dir.mkdir(parents=True, exist_ok=True)
    _copy_if_exists(src_lean_dir / "lean-toolchain", dst_pkg_dir / "lean-toolchain")
    _copy_if_exists(src_lean_dir / "SpecCore.lean", dst_pkg_dir / "SpecCore.lean")
    if (src_lean_dir / "SpecCore").is_dir():
        ignore_fn = (
            shutil.ignore_patterns()
            if include_plausible
            else shutil.ignore_patterns("PBT.lean")
        )
        shutil.copytree(
            src_lean_dir / "SpecCore",
            dst_pkg_dir / "SpecCore",
            dirs_exist_ok=True,
            ignore=ignore_fn,
        )

    # Copy prebuilt `.olean`/`.ilean`/`.trace` caches if available to avoid unnecessary recompilation
    src_lib = src_lean_dir / ".lake" / "build" / "lib" / "lean"
    dst_lib = dst_pkg_dir / ".lake" / "build" / "lib" / "lean"
    if src_lib.is_dir():
        dst_lib.mkdir(parents=True, exist_ok=True)
        for item in src_lib.glob("SpecCore*"):
            _copy_if_exists(item, dst_lib / item.name)

    req_block = (
        '\n[[require]]\nname = "plausible"\npath = "../plausible"\n'
        if include_plausible
        else ""
    )
    (dst_pkg_dir / "lakefile.toml").write_text(
        'name = "verleank"\n'
        'version = "0.1.0"\n'
        'defaultTargets = ["SpecCore"]\n'
        f"{req_block}\n"
        "[[lean_lib]]\n"
        'name = "SpecCore"\n',
        encoding="utf-8",
    )


def lean_sandbox_check(runner: LeanRunner) -> AuditCheck:
    """Report whether agent code (Lean, Rust, Python) ran only inside the `bwrap` sandbox."""
    if runner.sandboxed:
        return AuditCheck(
            name="lean_sandbox",
            passed=True,
            summary=(
                "Agent Lean, Rust and Python code runs only inside `bwrap`: no network, `$HOME`, `/tmp` "
                "and `/run` hidden, empty environment, project read-only except Lean's `.lake/`."
            ),
        )
    return AuditCheck(
        name="lean_sandbox",
        passed=True,
        skipped=True,
        summary=(
            "TAINTED: `--allow-unsandboxed` ran agent code (Lean elaboration, `lake test`, `cargo`, Python "
            "tests) without a sandbox, with this user's privileges. Do not rely on this audit."
        ),
    )


def lean_sandbox_failure(exc: SandboxError) -> AuditCheck:
    return AuditCheck(
        name="lean_sandbox",
        passed=False,
        summary=(
            "Cannot sandbox agent code; refusing to run it. If `bwrap` is missing, install it / enable "
            "unprivileged user namespaces, or pass `--allow-unsandboxed` (result marked TAINTED)."
        ),
        details=str(exc),
    )


@contextlib.contextmanager
def _bwrap_audit_workspace(
    lean_dir: Path,
    runner: LeanRunner,
    *,
    extra_targets: list[str],
    timeout_s: float,
) -> Generator[tuple[Path, str | None], None, None]:
    """Provide a self-contained Lean workspace compatible with `bwrap` (`lake comparator`).

    When `<project>/lean/lakefile.toml` uses external `[[require]] path = ...` dependencies
    (e.g. pointing to the local `verleank` repo outside `<project>/lean`), `lake comparator`
    runs inside `bwrap` with `/home` masked off so external paths are invisible. This context
    manager stages a temporary self-contained copy with dependencies under `.lake/packages/`
    and runs genuine, unmodified `bwrap`-sandboxed `lake comparator`.
    """
    ext_reqs = _external_path_requires(lean_dir)
    if not ext_reqs:
        yield lean_dir, None
        return

    with tempfile.TemporaryDirectory(prefix="verleank_bwrap_audit_") as tmpdir:
        stage_dir = Path(tmpdir) / "lean"
        stage_dir.mkdir(parents=True, exist_ok=True)

        # Copy all project sources/configs except `.lake/`, `lakefile.toml`, `lake-manifest.json`, PBT files
        skip_names = {
            ".lake",
            "lakefile.toml",
            "lake-manifest.json",
            "PBT.lean",
            "DomainPBT.lean",
            "Sandbox.lean",
            "FFIExports.lean",
            # A `lakefile.lean` would take precedence over the generated `lakefile.toml`.
            "lakefile.lean",
            "_verleankAuditCheck.lean",
            "_verleankInspectSpec.lean",
        }
        for entry in lean_dir.iterdir():
            if entry.name in skip_names:
                continue
            _copy_if_exists(entry, stage_dir / entry.name)

        # Detect whether any staged `.lean` proof/spec module actually imports `Plausible` / `SpecCore.PBT`
        needs_plausible = False
        for lf in stage_dir.rglob("*.lean"):
            txt = lf.read_text(encoding="utf-8")
            if re.search(r"(?m)^\s*import\s+(?:Plausible\b|SpecCore\.PBT\b)", txt):
                needs_plausible = True
                break

        raw_cfg = tomllib.loads((lean_dir / "lakefile.toml").read_text(encoding="utf-8"))
        pkg_name = str(raw_cfg.get("name", "project"))
        pkg_ver = str(raw_cfg.get("version", "0.1.0"))
        default_targets = [str(t) for t in raw_cfg.get("defaultTargets", [])]
        excluded_libs = {"DomainPBT", "FFIExports"}
        lean_libs = [
            str(lib["name"])
            for lib in raw_cfg.get("lean_lib", [])
            if isinstance(lib, dict)
            and isinstance(lib.get("name"), str)
            and lib["name"] not in excluded_libs
        ]

        pkgs_dir = stage_dir / ".lake" / "packages"
        pkgs_dir.mkdir(parents=True, exist_ok=True)

        lines: list[str] = [
            f'name = "{pkg_name}"',
            f'version = "{pkg_ver}"',
            "defaultTargets = [" + ", ".join(f'"{t}"' for t in default_targets) + "]",
        ]

        ext_map = dict(ext_reqs)
        staged_packages: list[str] = []
        for req in raw_cfg.get("require", []):
            if not isinstance(req, dict) or not isinstance(req.get("name"), str):
                continue
            rname = req["name"]
            if rname == "plausible" and not needs_plausible:
                continue
            if rname in ext_map:
                dep_src = ext_map[rname]
                dep_dst = pkgs_dir / rname
                if rname == "verleank":
                    _stage_verleank_dep(dep_src, dep_dst, include_plausible=needs_plausible)
                else:
                    _copy_if_exists(dep_src, dep_dst)
                staged_packages.append(rname)
                lines.extend(["", "[[require]]", f'name = "{rname}"', f'path = ".lake/packages/{rname}"'])
            elif isinstance(req.get("path"), str):
                lines.extend(["", "[[require]]", f'name = "{rname}"', f'path = "{req["path"]}"'])
            elif isinstance(req.get("git"), str):
                lines.extend(["", "[[require]]", f'name = "{rname}"', f'git = "{req["git"]}"'])
                if isinstance(req.get("rev"), str):
                    lines.append(f'rev = "{req["rev"]}"')

        for lib in lean_libs:
            lines.extend(["", "[[lean_lib]]", f'name = "{lib}"'])
        lines.append("")
        (stage_dir / "lakefile.toml").write_text("\n".join(lines), encoding="utf-8")

        # Build default targets + comparator targets once so `lake-manifest.json` & `.olean`s exist for `bwrap`
        build_targets: list[str] = []
        for t in [*default_targets, *extra_targets]:
            if t not in build_targets:
                build_targets.append(t)
        # Trusted staged packages first (their `.lake` is writable only in this agent-free step) ...
        if staged_packages:
            deps = runner.build_dependencies(staged_packages, cwd=stage_dir, timeout_s=timeout_s)
            if deps.returncode != 0:
                yield stage_dir, (deps.stdout + "\n" + deps.stderr).strip()
                return
        # ... then the agent's modules, with `.lake/packages` read-only.
        prep = runner.run(["lake", "build", *build_targets], cwd=stage_dir, timeout_s=timeout_s)
        if prep.returncode != 0:
            yield stage_dir, (prep.stdout + "\n" + prep.stderr).strip()
            return
        yield stage_dir, None


def _render_equiv_and_axiom_audit_file(
    manifest: ProjectManifest,
    *,
    has_ffi_exports: bool = False,
) -> tuple[str, list[str]]:
    """Build a scratch Lean file verifying exact `SpecEquiv` (`↔` / `→`) signatures and `#print axioms`."""
    imports = ["import Proof"]
    if manifest.uses_python_files and (manifest.uses_spec_lean or manifest.has_python_impl):
        imports.append("import GeneratedSpec")
    if manifest.uses_spec_lean:
        imports.append("import Spec")
    if manifest.needs_spec_equiv:
        imports.append("import SpecEquiv")
    if has_ffi_exports:
        imports.append("import FFIExports")

    lines: list[str] = [*imports, ""]
    decls_to_audit: list[str] = []

    if manifest.needs_spec_equiv:
        mode = manifest.effective_spec_mode
        if manifest.has_types:
            lines.append("open GeneratedTypes")
        lines.append("open GeneratedSpec")
        lines.append("")
        # Type-check exact SpecEquiv signatures (`↔` in idiomatic mode, `→` in extend mode)
        for t in manifest.targets:
            if not t.has_spec_equiv_for(mode):
                continue
            binders = _lean_binders(t.lean_params)
            args = _lean_args(t.lean_params)
            if mode == "extend":
                if t.source_has_pre:
                    decl = f"SpecEquiv.{t.name}_pre_implies"
                    decls_to_audit.append(decl)
                    lines.append(
                        f"example {binders} : GeneratedSpec.{t.name}_pre {args} → Spec.{t.name}_pre {args} :="
                    )
                    lines.append(f"  {decl} {args}")
                if t.source_has_pre:
                    pre_hyp = f" (h_pre : GeneratedSpec.{t.name}_pre {args})"
                    pre_arg = " h_pre"
                elif t.has_pre:
                    pre_hyp = f" (h_pre : Spec.{t.name}_pre {args})"
                    pre_arg = " h_pre"
                else:
                    pre_hyp = ""
                    pre_arg = ""
                if t.source_has_post:
                    decl = f"SpecEquiv.{t.name}_post_implies"
                    decls_to_audit.append(decl)
                    lines.append(
                        f"example {binders} (res : {t.lean_ret_type}){pre_hyp} : "
                        f"Spec.{t.name}_post {args} res → GeneratedSpec.{t.name}_post {args} res :="
                    )
                    lines.append(f"  {decl} {args} res{pre_arg}")
                elif t.body == "executable" and t.impl != "python":
                    decl = f"SpecEquiv.{t.name}_post_implies"
                    decls_to_audit.append(decl)
                    lines.append(
                        f"example {binders} (res : {t.lean_ret_type}){pre_hyp} : "
                        f"Spec.{t.name}_post {args} res → res = GeneratedSpec.{t.name}_spec {args} :="
                    )
                    lines.append(f"  {decl} {args} res{pre_arg}")
            else:
                pre_hyp = f" (h_pre : GeneratedSpec.{t.name}_pre {args})" if t.has_pre else ""
                pre_arg = " h_pre" if t.has_pre else ""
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
        if t.impl == "python":
            decls_to_audit.append(f"GeneratedSpec.{t.name}_spec")
        else:
            decls_to_audit.append(f"Impl.{t.name}")
        decls_to_audit.append(f"{t.name}_correct")

    for p in manifest.props:
        decls_to_audit.append(p.name)

    if has_ffi_exports:
        for t in manifest.targets:
            if t.ffi:
                decls_to_audit.append(f"FFIExports.export_{t.name}")
                decls_to_audit.append(f"FFIExports.export_{t.name}_sound")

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
    aeneas_dir: str | None = None,
    allow_unsandboxed: bool = False,
) -> AuditReport:
    """Run all seven zero-trust audit checks on a verleank project."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)
    if links := escaping_symlinks(proj_dir):
        report = AuditReport(project_name=manifest.name, origin=f"{manifest.spec_lang}->{manifest.impl_lang}")
        report.checks.append(
            AuditCheck(
                name="project_symlinks",
                passed=False,
                summary=f"{len(links)} symlink(s) lead outside the project; refusing to follow them.",
                details="\n".join(links),
            )
        )
        return report
    if manifest.is_rust_project:
        # Optional Rust + Aeneas frontend (lazy import keeps Python/Lean audits independent).
        from verleank.rust_audit import audit_rust_project

        return audit_rust_project(
            proj_dir,
            skip_pbt=skip_pbt,
            run_stage1=run_stage1,
            transpiler=transpiler,
            aeneas_dir=aeneas_dir,
            timeout_s=max(timeout_s, 900.0),
            allow_unsandboxed=allow_unsandboxed,
        )
    if aeneas_dir is not None:
        raise ValueError("`--aeneas-dir` only applies to Rust + Aeneas projects (`--impl rust`).")
    transpiler_mode: TranspilerMode = transpiler if transpiler is not None else manifest.transpiler
    lean_dir = proj_dir / "lean"
    report = AuditReport(
        project_name=manifest.name,
        origin=f"{manifest.spec_lang}->{manifest.impl_lang}",
    )

    # Populate TCB footprint
    tcb = report.tcb
    gen_path = lean_dir / "GeneratedSpec.lean"
    types_path = lean_dir / "GeneratedTypes.lean"
    sp_path = lean_dir / "Spec.lean"

    tcb_files: list[tuple[str, int]] = []
    if manifest.uses_python_files:
        tcb_files.append(("spec/spec.py", _count_lines(proj_dir / "spec" / "spec.py")))
        if manifest.has_types or types_path.exists():
            tcb_files.append(("lean/GeneratedTypes.lean", _count_lines(types_path)))
        tcb_files.append(("lean/GeneratedSpec.lean", _count_lines(gen_path)))
        if gen_path.exists():
            tcb.speccore_symbols_in_tcb = _find_speccore_symbols(gen_path.read_text(encoding="utf-8"))
    if manifest.uses_spec_lean:
        tcb_files.append(("lean/Spec.lean", _count_lines(sp_path)))
        if not manifest.uses_python_files and sp_path.exists():
            tcb.speccore_symbols_in_tcb = _find_speccore_symbols(sp_path.read_text(encoding="utf-8"))
    if manifest.lock_impl and manifest.needs_lean_impl:
        tcb_files.append(("lean/Impl.lean", _count_lines(lean_dir / "Impl.lean")))
    tcb_files.append(("lean/Challenge.lean", _count_lines(lean_dir / "Challenge.lean")))
    tcb.tcb_files = tcb_files

    untrusted: list[str] = []
    if manifest.is_idiomatic:
        tcb.auditable_spec_file = ("lean/Spec.lean", _count_lines(sp_path))
        if sp_path.exists():
            tcb.speccore_symbols_in_idiomatic = _find_speccore_symbols(sp_path.read_text(encoding="utf-8"))
        tcb.spec_relations = [
            (t.name, "biconditional: Spec ↔ GeneratedSpec") for t in manifest.targets
        ]
        if manifest.needs_spec_equiv:
            untrusted.append("lean/SpecEquiv.lean")
    elif manifest.is_extend:
        tcb.auditable_spec_file = ("lean/Spec.lean", _count_lines(sp_path))
        if sp_path.exists():
            tcb.speccore_symbols_in_idiomatic = _find_speccore_symbols(sp_path.read_text(encoding="utf-8"))
        tcb.spec_relations = [
            (
                t.name,
                "Lean-only in locked Spec.lean"
                if t.lean_only
                else (
                    "extended (locked Spec.lean): Spec → GeneratedSpec"
                    if t.has_spec_equiv_for("extend")
                    else "locked Spec.lean (direct)"
                ),
            )
            for t in manifest.targets
        ]
        if manifest.needs_spec_equiv:
            untrusted.append("lean/SpecEquiv.lean")

    if manifest.needs_lean_impl and not manifest.lock_impl:
        untrusted.append("lean/Impl.lean")
    untrusted.append("lean/Proof.lean")
    tcb.untrusted_verified_files = untrusted

    tcb.ffi_preconditions = [
        (
            t.name,
            "none (unconditional)"
            if not t.has_pre
            else (
                "caller's responsibility (assumed by the proof; the Python wrapper can check it, off by default)"
                if (manifest.spec_lang == "python" and t.source_has_pre and t.pre_decidable)
                else "caller's responsibility (assumed by the proof; not checked)"
            ),
        )
        for t in manifest.targets
        if t.ffi
    ]

    native_wrapper_path = proj_dir / "dist" / f"{manifest.safe_pkg_name}_ffi.py"
    if native_wrapper_path.exists():
        for ffi_rel in (
            "lean/FFIExports.lean",
            f"dist/{manifest.safe_pkg_name}_shim.c",
            f"dist/{manifest.safe_pkg_name}_ffi.py",
        ):
            ffi_p = proj_dir / ffi_rel
            if ffi_p.exists():
                tcb.tcb_files.append((ffi_rel, _count_lines(ffi_p)))

    # ------------------------------------------------------------------
    # Check 1: SHA-256 locks
    # ------------------------------------------------------------------
    try:
        locks = load_locks(proj_dir)
        lock_errs = verify_locks(proj_dir, locks)
        required_locks = ["lean/Challenge.lean", "lean/comparator.json"]
        if manifest.uses_python_files:
            required_locks.extend(["spec/spec.py", "lean/GeneratedSpec.lean"])
            if manifest.has_types:
                required_locks.append("lean/GeneratedTypes.lean")
        if manifest.has_user_locked_spec_lean:
            required_locks.append("lean/Spec.lean")
        if manifest.lock_impl and manifest.needs_lean_impl:
            required_locks.append("lean/Impl.lean")
        for rel in required_locks:
            if rel not in locks.files:
                lock_errs.append(f"Required file missing from `.verleank/locks.json`: {rel}")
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
    # Check 2: Deterministic re-transpilation (when Python `spec/spec.py` is used)
    # ------------------------------------------------------------------
    if manifest.uses_python_files:
        spec_py = proj_dir / "spec" / "spec.py"
        gen_lean = lean_dir / "GeneratedSpec.lean"
        types_lean = lean_dir / "GeneratedTypes.lean"
        try:
            backend = resolve_transpiler_backend(transpiler_mode)
            split = transpile_file_split(
                spec_py,
                types_namespace="GeneratedTypes",
                spec_namespace="GeneratedSpec",
                run_stage1=run_stage1,
                backend=backend,
            )
            on_disk_spec = gen_lean.read_text(encoding="utf-8") if gen_lean.exists() else ""
            spec_match = split.spec_lean == on_disk_spec
            if split.types_lean is not None:
                on_disk_types = types_lean.read_text(encoding="utf-8") if types_lean.exists() else ""
                types_match = split.types_lean == on_disk_types
            else:
                types_match = not types_lean.exists()
            if spec_match and types_match:
                suffix = " + `lean/GeneratedTypes.lean`" if split.types_lean is not None else ""
                report.checks.append(
                    AuditCheck(
                        name="retranspile_determinism",
                        passed=True,
                        summary=(
                            f"Re-running checker + py2lean ({transpiler_mode} backend) "
                            f"matches `lean/GeneratedSpec.lean`{suffix} byte-for-byte."
                        ),
                    )
                )
            else:
                drifted = []
                if not spec_match:
                    drifted.append("`lean/GeneratedSpec.lean`")
                if not types_match:
                    drifted.append("`lean/GeneratedTypes.lean`")
                report.checks.append(
                    AuditCheck(
                        name="retranspile_determinism",
                        passed=False,
                        summary=f"{' and '.join(drifted)} drifted from `spec/spec.py`.",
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
                summary="Pure Lean project (no Python transpilation).",
            )
        )

    # ------------------------------------------------------------------
    # Check 3: Static source-escape scan across all agent/editable + Spec Lean files
    # ------------------------------------------------------------------
    scan_files = list(tcb.untrusted_verified_files)
    if manifest.uses_spec_lean and "lean/Spec.lean" not in scan_files:
        scan_files.insert(0, "lean/Spec.lean")
    if manifest.lock_impl and manifest.needs_lean_impl and "lean/Impl.lean" not in scan_files:
        scan_files.append("lean/Impl.lean")
    if (lean_dir / "FFIExports.lean").exists() and "lean/FFIExports.lean" not in scan_files:
        scan_files.append("lean/FFIExports.lean")
    all_violations: list[str] = []
    for rel in scan_files:
        p = proj_dir / rel
        if not p.exists():
            all_violations.append(f"Missing required Lean file: {rel}")
            continue
        src = p.read_text(encoding="utf-8")
        if has_scaffold_marker(src, PLACEHOLDER_MARKER):
            all_violations.append(f"{rel}: still contains unfinished `{PLACEHOLDER_MARKER}` stub.")
        viols = scan_banned_constructs(src, rel)
        for v in viols:
            all_violations.append(f"{v.file}:{v.line} [{v.rule}] {v.snippet}")
        if rel == "lean/Spec.lean":
            stripped = strip_lean_comments_and_strings(src)
            forbidden = (
                {"GeneratedSpec", "Impl", "Proof", "SpecEquiv", "Challenge"}
                if manifest.is_idiomatic
                else {"Impl", "Proof", "SpecEquiv", "Challenge"}
            )
            for m_imp in re.finditer(r"(?m)^\s*import\s+([A-Za-z0-9_.']+)", stripped):
                mod = m_imp.group(1)
                root_mod = mod.split(".", 1)[0]
                if root_mod in forbidden:
                    all_violations.append(
                        f"lean/Spec.lean: must not `import {mod}` "
                        + (
                            "(idiomatic `Spec.lean` must not depend on `GeneratedSpec`, `Impl`, `SpecEquiv`, or `Proof`)."
                            if manifest.is_idiomatic
                            else "(locked `Spec.lean` must not depend on `Impl`, `SpecEquiv`, or `Proof`)."
                        )
                    )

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
                summary=f"Scanned {len(scan_files)} Lean files — zero forbidden tokens.",
            )
        )

    # Fail fast before expensive Lean kernel replay if locks, determinism, or escape scan failed
    if not report.passed:
        return report

    # ------------------------------------------------------------------
    # Check 4: `lake build` + fast-fail SpecEquiv (↔) & `#print axioms`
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

    try:
        runner = make_lean_runner(lean_dir, allow_unsandboxed=allow_unsandboxed)
    except LeanSandboxError as exc:
        report.checks.append(lean_sandbox_failure(exc))
        return report
    report.checks.append(lean_sandbox_check(runner))
    sandbox = AgentSandbox(runner.bwrap)

    # 4a: lake build (defaultTargets)
    has_ffi_exports = (lean_dir / "FFIExports.lean").exists()
    build_proc = runner.run(["lake", "build"], cwd=lean_dir, timeout_s=timeout_s)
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

    # 4b: SpecEquiv biconditional signature check + FFIExports soundness build + `#print axioms`
    if has_ffi_exports:
        ffi_build_proc = runner.run(["lake", "build", "FFIExports"], cwd=lean_dir, timeout_s=timeout_s)
        if ffi_build_proc.returncode != 0:
            report.checks.append(
                AuditCheck(
                    name="spec_equiv_and_axioms",
                    passed=False,
                    summary="`lake build FFIExports` (soundness / precondition theorem check) failed.",
                    details=(ffi_build_proc.stdout + "\n" + ffi_build_proc.stderr).strip(),
                )
            )
            return report

    audit_src, decls_to_audit = _render_equiv_and_axiom_audit_file(
        manifest, has_ffi_exports=has_ffi_exports
    )
    tmp_audit = lean_dir / "_verleankAuditCheck.lean"
    tmp_audit.write_text(audit_src, encoding="utf-8")
    try:
        ax_proc = runner.run(["lake", "env", "lean", str(tmp_audit)], cwd=lean_dir, timeout_s=timeout_s)
    finally:
        tmp_audit.unlink(missing_ok=True)

    ax_out = (ax_proc.stdout + "\n" + ax_proc.stderr).strip()
    if ax_proc.returncode != 0:
        report.checks.append(
            AuditCheck(
                name="spec_equiv_and_axioms",
                passed=False,
                summary="`SpecEquiv` signature check or `#print axioms` failed.",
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
            if manifest.needs_spec_equiv:
                equiv_note = (
                    " + one-way `SpecEquiv` (→) verified"
                    if manifest.is_extend
                    else " + biconditional `SpecEquiv` (↔) verified"
                )
            else:
                equiv_note = ""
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

    # 4c: Fast check for stale or tampered FFI binary before slow kernel replay
    native_wrapper = proj_dir / "dist" / f"{manifest.safe_pkg_name}_ffi.py"
    if native_wrapper.exists():
        impl_hash = ffi_source_hash(manifest, lean_dir)
        artifact_errs = verify_ffi_artifact_locks(proj_dir, locks) if locks is not None else []
        if locks is None or locks.ffi_impl_sha256 != impl_hash:
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=False,
                    summary="Compiled FFI binary is stale (does not match audited Lean implementation SHA-256). Re-run `verleank ffi`.",
                )
            )
            return report
        if artifact_errs:
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=False,
                    summary=f"FFI artifact tampered or missing ({len(artifact_errs)} error(s)). Re-run `verleank ffi`.",
                    details="\n".join(artifact_errs),
                )
            )
            return report

    # ------------------------------------------------------------------
    # Check 5: `bwrap`-sandboxed `lake comparator` against locked Challenge.lean
    # (independent Lean kernel replay, permitted axioms, exact `*_correct`,
    #  and `Spec` / `SpecEquiv` when `spec_mode` is `idiomatic` or `extend`)
    # ------------------------------------------------------------------
    cmp_cfg = lean_dir / "comparator.json"
    if not cmp_cfg.exists():
        report.checks.append(
            AuditCheck(
                name="lake_comparator",
                passed=False,
                summary="Missing locked `lean/comparator.json`.",
            )
        )
    else:
        with _bwrap_audit_workspace(
            lean_dir,
            runner,
            extra_targets=["Challenge", "Proof"],
            timeout_s=timeout_s,
        ) as (audit_lean_dir, stage_err):
            if stage_err is not None:
                report.checks.append(
                    AuditCheck(
                        name="lake_comparator",
                        passed=False,
                        summary="Staging self-contained `bwrap` audit workspace failed.",
                        details=stage_err,
                    )
                )
            else:
                chal_ok = True
                chal_err = ""
                if audit_lean_dir == lean_dir:
                    b_chal = runner.run(
                        ["lake", "build", "Challenge", "Proof"], cwd=audit_lean_dir, timeout_s=timeout_s
                    )
                    chal_ok = b_chal.returncode == 0
                    chal_err = (b_chal.stdout + "\n" + b_chal.stderr).strip()
                if not chal_ok:
                    report.checks.append(
                        AuditCheck(
                            name="lake_comparator",
                            passed=False,
                            summary="`lake build Challenge Proof` failed.",
                            details=chal_err,
                        )
                    )
                else:
                    cmp_proc = subprocess.run(
                        [lake_bin, "comparator", f"--config={cmp_cfg.name}"],
                        cwd=audit_lean_dir,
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
                                "`lake comparator` independently verified kernel replay, axioms, and exact signatures against Challenge.lean."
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
        lean_pbt = run_lean_pbt(proj_dir, timeout_s=timeout_s, runner=runner)
        report.checks.append(
            AuditCheck(
                name="lean_plausible_pbt",
                passed=lean_pbt.passed,
                skipped=lean_pbt.skipped,
                summary=lean_pbt.summary,
                details="" if lean_pbt.passed else lean_pbt.output,
            )
        )
        if manifest.uses_python_files:
            py_pbt = run_python_pbt(proj_dir, ffi_only=False, timeout_s=timeout_s, sandbox=sandbox)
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
        impl_hash = ffi_source_hash(manifest, lean_dir)
        stale = locks is None or locks.ffi_impl_sha256 != impl_hash
        artifact_errs = verify_ffi_artifact_locks(proj_dir, locks) if locks is not None else []
        if stale:
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=False,
                    summary="Compiled FFI binary is stale (does not match audited Lean implementation SHA-256). Re-run `verleank ffi`.",
                )
            )
        elif artifact_errs:
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=False,
                    summary=f"FFI artifact tampered or missing ({len(artifact_errs)} error(s)). Re-run `verleank ffi`.",
                    details="\n".join(artifact_errs),
                )
            )
        elif rederive_errs := _rederive_ffi_artifacts(
            proj_dir, manifest, lean_dir, runner=runner, timeout_s=timeout_s
        ):
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=False,
                    summary=(
                        f"FFI artifacts are not reproducible from the audited sources "
                        f"({len(rederive_errs)} error(s)). Re-run `verleank ffi`."
                    ),
                    details="\n".join(rederive_errs),
                )
            )
        else:
            # Verify generated Python wrapper passes `ty --error-on-warning`
            venv_ty = Path(sys.executable).parent / "ty"
            ty_bin = (
                str(venv_ty)
                if venv_ty.exists()
                else (shutil.which("ty") or str(REPO_ROOT / ".venv" / "bin" / "ty"))
            )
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
                run_python_pbt(
                    proj_dir,
                    ffi_only=True,
                    timeout_s=timeout_s,
                    sandbox=sandbox,
                    sandbox_read_only=(runner.prefix,),  # the `.so` links to `libleanshared`
                )
                if not skip_pbt
                else None
            )
            pbt_ok = ffi_pbt is None or ffi_pbt.passed or ffi_pbt.skipped
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=ty_ok and pbt_ok,
                    summary=(
                        "FFI `.so`, shim, wrapper and exports re-derived byte-for-byte from the audited sources; wrapper passes `ty`; binary PBT passed."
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


def _rederive_ffi_artifacts(
    proj_dir: Path, manifest: ProjectManifest, lean_dir: Path, *, runner: LeanRunner, timeout_s: float
) -> list[str]:
    """Re-derive every `dist/` FFI artifact from the audited sources and compare byte-for-byte.

    `locks.json` is writable by the agent, so hash-matching `dist/` against it alone proves nothing.
    Instead the audit regenerates `FFIExports.lean`, the C shim and the Python wrapper from
    `verleank.toml` + the project's Lean sources (in verified mode), rebuilds `FFIExports`, relinks the
    extension into a fresh directory, and requires all four artifacts to be identical.
    """
    from pyspec.ffi_gen import (  # local import: keeps audit importable without a C toolchain
        FFIBuildError,
        generate_lean_exports,
        generate_python_wrapper,
        link_extension_module,
    )
    from verleank.ffi_cmd import project_ffi_module_spec

    errs: list[str] = []
    try:
        spec = project_ffi_module_spec(proj_dir, manifest, verified=True, runner=runner)
    except Exception as exc:  # noqa: BLE001 - any derivation failure must fail the audit closed
        return [f"could not re-derive the FFI module spec: {exc}"]

    exports_path = lean_dir / "FFIExports.lean"
    expected_exports = generate_lean_exports(spec)
    if not exports_path.exists() or exports_path.read_text(encoding="utf-8") != expected_exports:
        errs.append(
            "lean/FFIExports.lean differs from the verified-mode export module re-derived from "
            "`verleank.toml` (tampered, stale, or built with `--allow-unverified`)."
        )
        return errs

    proc = runner.run(["lake", "build", spec.lean_module], cwd=lean_dir, timeout_s=timeout_s)
    if proc.returncode != 0:
        return [f"`lake build {spec.lean_module}` failed:\n{proc.stdout}\n{proc.stderr}"]

    dist = proj_dir / "dist"
    with tempfile.TemporaryDirectory(prefix="verleank-ffi-audit-") as tmp:
        try:
            so_path, shim_path, _ = link_extension_module(
                spec, Path(tmp), lean_project_dir=lean_dir, timeout_s=timeout_s
            )
        except FFIBuildError as exc:
            return [f"re-linking the FFI extension failed: {exc}"]
        for fresh, label in ((shim_path, "C shim"), (so_path, "compiled extension")):
            shipped = dist / fresh.name
            if not shipped.exists() or shipped.read_bytes() != fresh.read_bytes():
                errs.append(
                    f"dist/{fresh.name} ({label}) differs from the artifact re-derived from the audited "
                    "Lean sources. Re-run `verleank ffi`."
                )
        wrapper = dist / f"{spec.module_name}_ffi.py"
        expected_wrapper = generate_python_wrapper(spec, so_path.name)
        if not wrapper.exists() or wrapper.read_text(encoding="utf-8") != expected_wrapper:
            errs.append(
                f"dist/{wrapper.name} (Python wrapper) differs from the re-derived wrapper. Re-run `verleank ffi`."
            )
    return errs


def check_spec_fingerprint(report: AuditReport, project_dir: Path, expected: str | None) -> None:
    """Append the `spec_fingerprint` check: the human trust anchor independent of `locks.json`."""
    proj_dir = project_dir.resolve()
    try:
        locks = load_locks(proj_dir)
    except FileNotFoundError:
        report.checks.append(
            AuditCheck(
                name="spec_fingerprint",
                passed=False,
                summary="No `.verleank/locks.json`; nothing to fingerprint.",
            )
        )
        return
    actual = spec_fingerprint(proj_dir, locks)
    if expected is None:
        report.checks.append(
            AuditCheck(
                name="spec_fingerprint",
                passed=True,
                skipped=True,
                summary=(
                    f"Spec fingerprint {actual}. Not pinned: `locks.json` is agent-writable, so record this "
                    "value after reviewing the spec and re-run with `--expect-fingerprint`."
                ),
            )
        )
        return
    ok = actual == expected.strip().lower()
    report.checks.append(
        AuditCheck(
            name="spec_fingerprint",
            passed=ok,
            summary=(
                f"Spec fingerprint {actual} matches the pinned value."
                if ok
                else f"Spec fingerprint {actual} does NOT match the pinned {expected.strip()} (spec or locks changed)."
            ),
        )
    )


def format_audit_json(report: AuditReport) -> str:
    return json.dumps(report.to_dict(), indent=2) + "\n"
