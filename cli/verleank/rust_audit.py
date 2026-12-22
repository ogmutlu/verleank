"""Zero-trust audit for Rust + Aeneas projects (`verleank audit` on `--impl rust` projects).

Checks, in order (cheap static gates first, so nothing untrusted is compiled before it is vetted):
1. `spec_locks`             : SHA-256 of the locked spec / types / `Cargo.toml` / `Challenge.lean`.
2. `rust_escape_scan`       : safe-Rust policy (`unsafe`, FFI, `cfg`, `build.rs`, leftover `todo!()`, ...)
                              and `cargo check` with `RUSTFLAGS="-F unsafe-code"`.
3. `retranslate_determinism`: a fresh Charon + Aeneas run must reproduce `lean/<Crate>/` byte-for-byte
                              and the locked declarations recorded by `verleank sync`.
4. `source_escape_scan`     : banned Lean constructs / unfinished placeholder in `lean/Proof.lean`.
5. `lake_build`             : the user's workspace builds.
6. `spec_equiv_and_axioms`  : in a fresh, self-contained stage built from scratch: `#print axioms` of
                              every theorem and target, and the locked-spec closure check on Lean's
                              elaborated `Environment`.
7. `lake_comparator`        : `bwrap`-sandboxed kernel replay against locked `Challenge.lean`.
8. `rust_cargo_pbt`         : dependency-free Rust property tests (`cargo test`).
"""

from __future__ import annotations

import re
import shutil
import subprocess
from pathlib import Path

from pyspec.transpiler import transpile_file_split
from pyspec.ffi_gen import FFIBuildError
from verleank.aeneas import (
    LOCKED_RUST_SOURCES,
    AeneasError,
    AeneasToolchain,
    TranslationReport,
    compare_translation,
    extract_decl_sources,
    lake_dep_path,
    make_stage_dir,
    render_aeneas_lake_manifest,
    render_aeneas_lakefile,
    project_rust_bridge_lean,
    resolve_aeneas_toolchain,
    rust_crate_name,
    stage_aeneas_packages,
    translate_rust_crate,
    write_aeneas_lake_config,
)
from verleank.analyze import AnalysisError, RustEnvDecl, check_locked_spec_closure, inspect_rust_lean_env
from verleank.audit import (
    AuditCheck,
    AuditReport,
    _count_lines,
    lean_sandbox_check,
    lean_sandbox_failure,
)
from verleank.lean_sandbox import LeanSandboxError, make_lean_runner
from verleank.manifest import (
    LockState,
    ProjectManifest,
    TranspilerMode,
    load_locks,
    load_manifest,
    rust_ffi_source_hash,
    verify_ffi_artifact_locks,
    verify_locks,
)
from verleank.pbt_runner import run_cargo, run_python_pbt, run_rust_pbt
from verleank.rust_ffi import (
    generate_pyo3_cargo_toml,
    generate_pyo3_lib_rs,
    generate_rust_python_wrapper,
    read_py_spec,
    rust_pyo3_module_name,
)
from verleank.rust_scaffold import (
    check_translation_against_locks,
    rust_locked_relpaths,
    rust_namespace_for,
    rust_spec_equiv_obligations,
)
from verleank.sandbox import SandboxError, is_within, make_agent_sandbox
from verleank.scaffold import (
    PLACEHOLDER_MARKER,
    has_scaffold_marker,
    resolve_transpiler_backend,
)
from verleank.scanner import (
    ALLOWED_STANDARD_AXIOMS,
    parse_print_axioms,
    scan_banned_constructs,
    strip_lean_comments_and_strings,
    strip_rust_comments_and_strings,
    validate_rust_crate_policy,
)
from verleank.time_spec import (
    check_timed_targets_complexity_policy,
    generate_timed_funs_lean,
    render_time_m_lean,
)

_AUDIT_CHECK_FILE = "_verleankAuditCheck.lean"


def _run(cmd: list[str], cwd: Path, timeout_s: float) -> tuple[int, str]:
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout_s, check=False)
    return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()


def _populate_tcb(report: AuditReport, proj_dir: Path, manifest: ProjectManifest) -> None:
    tcb = report.tcb
    spec_src = manifest.spec_lang
    tcb_rels: list[str] = []
    if spec_src == "rust":
        tcb_rels.append("rust/src/spec.rs")
    elif spec_src == "python":
        tcb_rels.append("spec/spec.py")
        if manifest.has_types or (proj_dir / "lean" / "GeneratedTypes.lean").exists():
            tcb_rels.append("lean/GeneratedTypes.lean")
        tcb_rels.extend(["lean/GeneratedSpec.lean", "lean/RustBridge.lean"])
    if manifest.uses_spec_lean:
        tcb_rels.append("lean/Spec.lean")
    if manifest.has_time_bounds:
        tcb_rels.append("lean/TimeM.lean")
    if (proj_dir / "rust" / "src" / "types.rs").exists():
        tcb_rels.append("rust/src/types.rs")
    tcb_rels.extend(["rust/Cargo.toml", "lean/Challenge.lean"])
    tcb.tcb_files = [(rel, _count_lines(proj_dir / rel)) for rel in tcb_rels]
    primary_label = "GeneratedSpec" if spec_src == "python" else f"{manifest.rust_namespace}.spec"
    if manifest.is_idiomatic:
        tcb.auditable_spec_file = ("lean/Spec.lean", _count_lines(proj_dir / "lean" / "Spec.lean"))
        tcb.spec_relations = [
            (t.name, f"biconditional: Spec ↔ {primary_label}") for t in manifest.targets
        ]
    elif manifest.is_extend:
        tcb.auditable_spec_file = ("lean/Spec.lean", _count_lines(proj_dir / "lean" / "Spec.lean"))
        tcb.spec_relations = [
            (
                t.name,
                "Lean-only in locked Spec.lean"
                if t.lean_only
                else f"extended (locked Spec.lean): Spec → {primary_label}",
            )
            for t in manifest.targets
        ]
    ns = manifest.rust_namespace
    src_dir = proj_dir / "rust" / "src"
    rust_impl = [
        p.relative_to(proj_dir).as_posix()
        for p in (sorted(src_dir.rglob("*.rs")) if src_dir.is_dir() else [])
        if p.relative_to(proj_dir).as_posix() not in tcb_rels
    ]
    untrusted_extra: list[str] = []
    if manifest.needs_spec_equiv:
        untrusted_extra.append("lean/SpecEquiv.lean")
    if manifest.has_time_bounds:
        untrusted_extra.append("lean/TimedFuns.lean (generated)")
    tcb.untrusted_verified_files = [*rust_impl, f"lean/{ns}/Funs.lean (generated)", *untrusted_extra, "lean/Proof.lean"]


def _write_if_changed(path: Path, content: str) -> None:
    if not path.exists() or path.read_text(encoding="utf-8") != content:
        path.write_text(content, encoding="utf-8")


def _refresh_project_lake_config(
    lean_dir: Path, manifest: ProjectManifest, toolchain: AeneasToolchain
) -> None:
    """Keep the (derived, untrusted) workspace Lake config pointing at the resolved toolchain."""
    from verleank.aeneas import CORE_LEAN_DIR

    ns = manifest.rust_namespace
    with_spec = manifest.uses_spec_lean
    with_py = manifest.spec_lang == "python"
    with_equiv = manifest.needs_spec_equiv
    aeneas_path = lake_dep_path(toolchain.lean_dir, lean_dir)
    verleank_path = lake_dep_path(CORE_LEAN_DIR, lean_dir) if with_py else ""
    expected_lakefile = render_aeneas_lakefile(
        manifest.safe_pkg_name,
        ns,
        aeneas_path=aeneas_path,
        with_spec=with_spec,
        verleank_path=verleank_path,
        with_types=manifest.has_types,
        with_spec_equiv=with_equiv,
        with_time=manifest.has_time_bounds,
    )
    lakefile = lean_dir / "lakefile.toml"
    manifest_file = lean_dir / "lake-manifest.json"
    expected_manifest = render_aeneas_lake_manifest(
        manifest.safe_pkg_name,
        toolchain,
        aeneas_path=aeneas_path,
        packages_base=f"{aeneas_path}/.lake/packages",
        verleank_path=verleank_path,
    )
    if (
        not lakefile.exists()
        or lakefile.read_text(encoding="utf-8") != expected_lakefile
        or not manifest_file.exists()
        or manifest_file.read_text(encoding="utf-8") != expected_manifest
    ):
        write_aeneas_lake_config(
            lean_dir,
            manifest.safe_pkg_name,
            ns,
            toolchain,
            with_spec=with_spec,
            with_python_spec=with_py,
            with_types=manifest.has_types,
            with_spec_equiv=with_equiv,
            with_time=manifest.has_time_bounds,
        )


def build_audit_stage(
    stage_lean: Path,
    proj_dir: Path,
    manifest: ProjectManifest,
    translation: TranslationReport,
    toolchain: AeneasToolchain,
) -> None:
    """Populate a self-contained Lean workspace: fresh translation, locked files, `Proof.lean`."""
    ns = manifest.rust_namespace
    with_spec = manifest.uses_spec_lean
    with_py = manifest.spec_lang == "python"
    with_equiv = manifest.needs_spec_equiv
    with_time = manifest.has_time_bounds
    lean_dir = proj_dir / "lean"
    stage_lean.mkdir(parents=True, exist_ok=True)
    stage_aeneas_packages(toolchain, stage_lean / ".lake" / "packages", with_verleank=with_py)
    (stage_lean / ns).mkdir(parents=True, exist_ok=True)
    (stage_lean / ns / "Types.lean").write_text(translation.types_lean, encoding="utf-8")
    (stage_lean / ns / "Funs.lean").write_text(translation.funs_lean, encoding="utf-8")
    to_copy: list[str] = []
    if with_py:
        if manifest.has_types:
            to_copy.append("GeneratedTypes.lean")
        to_copy.extend(["GeneratedSpec.lean", "RustBridge.lean"])
    if with_spec:
        to_copy.append("Spec.lean")
    if with_equiv:
        to_copy.append("SpecEquiv.lean")
    if with_time:
        to_copy.append("TimeM.lean")
    to_copy.extend(["Challenge.lean", "Proof.lean", "comparator.json"])
    for name in to_copy:
        shutil.copyfile(lean_dir / name, stage_lean / name)
    if with_time:
        timed_targets = [t.name for t in manifest.targets if t.has_time_bound]
        (stage_lean / "TimedFuns.lean").write_text(
            generate_timed_funs_lean(translation, timed_targets), encoding="utf-8"
        )
    verleank_stage_path = ".lake/packages/verleank" if with_py else ""
    (stage_lean / "lean-toolchain").write_text(toolchain.lean_toolchain + "\n", encoding="utf-8")
    (stage_lean / "lakefile.toml").write_text(
        render_aeneas_lakefile(
            manifest.safe_pkg_name,
            ns,
            aeneas_path=".lake/packages/aeneas",
            with_spec=with_spec,
            verleank_path=verleank_stage_path,
            with_types=manifest.has_types,
            with_spec_equiv=with_equiv,
            with_time=with_time,
        ),
        encoding="utf-8",
    )
    (stage_lean / "lake-manifest.json").write_text(
        render_aeneas_lake_manifest(
            manifest.safe_pkg_name,
            toolchain,
            aeneas_path=".lake/packages/aeneas",
            packages_base=".lake/packages",
            verleank_path=verleank_stage_path,
        ),
        encoding="utf-8",
    )


def _render_axiom_audit_file(manifest: ProjectManifest) -> tuple[str, list[str]]:
    ns = manifest.rust_namespace
    with_equiv = manifest.needs_spec_equiv
    imports = ["import Proof"]
    if with_equiv:
        imports = ["import Aeneas", f"import {ns}.Types"]
        if manifest.spec_lang == "rust":
            imports.append(f"import {ns}.Funs")
        elif manifest.spec_lang == "python":
            if manifest.has_types:
                imports.append("import GeneratedTypes")
            imports.extend(["import GeneratedSpec", "import RustBridge"])
        imports.extend(["import Spec", "import SpecEquiv", "import Proof"])
    lines: list[str] = [*imports, ""]
    decls: list[str] = []
    if with_equiv:
        lines.append("open Aeneas Aeneas.Std Result")
        if manifest.spec_lang == "python" and manifest.has_types:
            lines.append("open GeneratedTypes")
        lines.append("")
        for thm, binders, stmt, apply_args in rust_spec_equiv_obligations(manifest):
            decl = f"SpecEquiv.{thm}"
            decls.append(decl)
            ex_head = f"example {binders}".rstrip()
            lines.append(f"{ex_head} : {stmt} :=")
            lines.append(f"  {decl} {apply_args}".rstrip())
        lines.append("")
    for t in manifest.targets:
        decls.append(f"{ns}.{t.name}")
        decls.append(f"{t.name}_correct")
        if t.has_time_bound:
            decls.append(f"{ns}.Timed.{t.name}")
            decls.append(f"{t.name}_time_bound")
    for p in manifest.props:
        decls.append(p.name)
    lines.extend(f"#print axioms {d}" for d in decls)
    return "\n".join(lines) + "\n", decls


def audit_rust_project(
    project_dir: Path,
    *,
    skip_pbt: bool = False,
    run_stage1: bool = True,
    transpiler: TranspilerMode | None = None,
    aeneas_dir: str | None = None,
    timeout_s: float = 900.0,
    allow_unsandboxed: bool = False,
) -> AuditReport:
    """Run the full zero-trust audit of a Rust + Aeneas project."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)
    rust_dir = proj_dir / "rust"
    lean_dir = proj_dir / "lean"
    ns = manifest.rust_namespace
    with_spec = manifest.uses_spec_lean
    with_py = manifest.spec_lang == "python"
    with_equiv = manifest.needs_spec_equiv
    report = AuditReport(
        project_name=manifest.name,
        origin=f"{manifest.spec_lang}->{manifest.impl_lang}",
    )
    _populate_tcb(report, proj_dir, manifest)
    tcb = report.tcb

    if not ns or (not manifest.targets and not manifest.props):
        report.checks.append(
            AuditCheck(name="spec_locks", passed=False, summary="Project has no synced targets (run `verleank sync`).")
        )
        return report

    # ------------------------------------------------------------------
    # Check 1: SHA-256 locks
    # ------------------------------------------------------------------
    locks: LockState | None
    try:
        locks = load_locks(proj_dir)
        lock_errs = verify_locks(proj_dir, locks)
        for rel in rust_locked_relpaths(proj_dir, manifest):
            if rel not in locks.files:
                lock_errs.append(f"File must be locked but is missing from `.verleank/locks.json`: {rel}")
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
    # Check 1b (`--spec python`): deterministic re-transpilation of `spec/spec.py`
    # ------------------------------------------------------------------
    if with_py:
        spec_py = proj_dir / "spec" / "spec.py"
        transpiler_mode: TranspilerMode = transpiler if transpiler is not None else manifest.transpiler
        try:
            backend = resolve_transpiler_backend(transpiler_mode)
            fresh = transpile_file_split(
                spec_py,
                types_namespace="GeneratedTypes",
                spec_namespace="GeneratedSpec",
                run_stage1=run_stage1,
                backend=backend,
            )
            py_mismatches: list[str] = []
            gen_spec_path = lean_dir / "GeneratedSpec.lean"
            if not gen_spec_path.exists() or gen_spec_path.read_text(encoding="utf-8") != fresh.spec_lean:
                py_mismatches.append("`lean/GeneratedSpec.lean` differs from fresh transpilation of `spec/spec.py`.")
            gen_types_path = lean_dir / "GeneratedTypes.lean"
            if fresh.types_lean is not None:
                if not gen_types_path.exists() or gen_types_path.read_text(encoding="utf-8") != fresh.types_lean:
                    py_mismatches.append("`lean/GeneratedTypes.lean` differs from fresh transpilation of `spec/spec.py`.")
            elif gen_types_path.exists():
                py_mismatches.append("Unexpected `lean/GeneratedTypes.lean` when `spec/spec.py` declares no ADTs.")
            report.checks.append(
                AuditCheck(
                    name="retranspile_determinism",
                    passed=not py_mismatches,
                    summary=(
                        f"Re-transpiling `spec/spec.py` ({transpiler_mode}) matches `lean/GeneratedSpec.lean` byte-for-byte."
                        if not py_mismatches
                        else f"{len(py_mismatches)} Python-spec transpilation mismatch(es)."
                    ),
                    details="\n".join(py_mismatches),
                )
            )
        except Exception as exc:  # noqa: BLE001
            report.checks.append(
                AuditCheck(
                    name="retranspile_determinism",
                    passed=False,
                    summary="Re-transpiling `spec/spec.py` failed.",
                    details=str(exc),
                )
            )

    # ------------------------------------------------------------------
    # Check 2: safe-Rust policy (static) + `cargo check -F unsafe-code`
    # ------------------------------------------------------------------
    violations = validate_rust_crate_policy(rust_dir, allow_todo=False)
    if violations:
        report.checks.append(
            AuditCheck(
                name="rust_escape_scan",
                passed=False,
                summary=f"Found {len(violations)} safe-Rust policy violation(s).",
                details="\n".join(f"{v.file}:{v.line} [{v.rule}] {v.snippet}" for v in violations),
            )
        )
        # Never hand a crate that failed the static policy to cargo / Charon.
        return report
    if shutil.which("cargo") is None:
        report.checks.append(
            AuditCheck(name="rust_escape_scan", passed=False, summary="`cargo` executable not found on PATH.")
        )
        return report
    try:
        sandbox = make_agent_sandbox(allow_unsandboxed=allow_unsandboxed)
        cargo_check = run_cargo(["check", "--lib"], rust_dir=rust_dir, sandbox=sandbox, timeout_s=timeout_s)
    except SandboxError as exc:
        report.checks.append(lean_sandbox_failure(exc))
        return report
    if cargo_check.returncode != 0:
        report.checks.append(
            AuditCheck(
                name="rust_escape_scan",
                passed=False,
                summary='`cargo check` with `RUSTFLAGS="-F unsafe-code"` failed.',
                details=(cargo_check.stdout + "\n" + cargo_check.stderr).strip(),
            )
        )
        return report
    n_rs = len(list((rust_dir / "src").rglob("*.rs")))
    report.checks.append(
        AuditCheck(
            name="rust_escape_scan",
            passed=True,
            summary=f"Scanned {n_rs} Rust source file(s) — safe-Rust policy holds and `cargo check -F unsafe-code` passed.",
        )
    )

    # ------------------------------------------------------------------
    # Check 3: deterministic re-translation with Charon + Aeneas
    # ------------------------------------------------------------------
    translation: TranslationReport | None = None
    toolchain: AeneasToolchain | None = None
    try:
        if (
            aeneas_dir is None
            and manifest.aeneas_dir
            and is_within(Path(manifest.aeneas_dir).expanduser().resolve(), proj_dir)
        ):
            raise AeneasError(
                "`verleank.toml` `[rust].aeneas_dir` points inside the project, so the agent controls the "
                "translator. Pass `--aeneas-dir` to choose a trusted Aeneas checkout."
            )
        toolchain = resolve_aeneas_toolchain(aeneas_dir, manifest_aeneas_dir=manifest.aeneas_dir)
        crate = rust_crate_name(rust_dir)
        if crate != manifest.rust_crate_name or rust_namespace_for(crate) != ns:
            raise AeneasError(
                f"Crate name `{crate}` does not match the synced project (`{manifest.rust_crate_name}`)."
            )
        translation = translate_rust_crate(
            rust_dir, None, ns, toolchain, timeout_s=timeout_s, sandbox=sandbox
        )
        drift = compare_translation(translation, lean_dir / ns)
        drift.extend(check_translation_against_locks(manifest, translation, locks))
        if with_py:
            spec_types = [
                ty for t in manifest.targets for ty in (*(p for _, p in t.spec_lean_params), t.spec_lean_ret_type)
            ]
            expected_bridge = project_rust_bridge_lean(
                (proj_dir / "spec" / "spec.py").read_text(encoding="utf-8"), spec_types, translation.rust_adts, ns
            )
            bridge_path = lean_dir / "RustBridge.lean"
            if not bridge_path.exists() or bridge_path.read_text(encoding="utf-8") != expected_bridge:
                drift.append(
                    "`lean/RustBridge.lean` differs from the bridge derived from `spec/spec.py` and the Rust types "
                    "(manual edit or stale output; run `verleank sync`)."
                )
        if manifest.has_time_bounds:
            timed_targets = [t.name for t in manifest.targets if t.has_time_bound]
            expected_tm = render_time_m_lean()
            tm_path = lean_dir / "TimeM.lean"
            if not tm_path.exists() or tm_path.read_text(encoding="utf-8") != expected_tm:
                drift.append("`lean/TimeM.lean` differs from canonical generated `TimeM` module.")
            expected_tf = generate_timed_funs_lean(translation, timed_targets)
            tf_path = lean_dir / "TimedFuns.lean"
            if not tf_path.exists() or tf_path.read_text(encoding="utf-8") != expected_tf:
                drift.append(
                    "`lean/TimedFuns.lean` differs from a fresh derivation of `Funs.lean` "
                    "(manual edit or stale output; run `verleank translate`)."
                )
        if drift:
            report.checks.append(
                AuditCheck(
                    name="retranslate_determinism",
                    passed=False,
                    summary=f"{len(drift)} translation / locked-declaration mismatch(es).",
                    details="\n".join(drift),
                )
            )
        else:
            n_locked = len(locks.rust_locked_decls) if locks is not None else 0
            report.checks.append(
                AuditCheck(
                    name="retranslate_determinism",
                    passed=True,
                    summary=(
                        f"Re-running Charon {translation.charon_version} + Aeneas {translation.aeneas_version} "
                        f"reproduces `lean/{ns}/` byte-for-byte ({n_locked} locked declaration(s) unchanged)."
                    ),
                )
            )
        tcb.trusted_toolchain = [
            ("Charon", translation.charon_version),
            ("Aeneas", translation.aeneas_version),
        ]
    except (AeneasError, SandboxError, OSError, subprocess.TimeoutExpired) as exc:
        report.checks.append(
            AuditCheck(
                name="retranslate_determinism",
                passed=False,
                summary="Charon + Aeneas translation of `rust/` failed.",
                details=str(exc),
            )
        )

    # ------------------------------------------------------------------
    # Check 4: static source-escape scan of agent-written + Spec Lean files
    # ------------------------------------------------------------------
    scan_rels = ["lean/Proof.lean"]
    if with_spec:
        scan_rels.insert(0, "lean/Spec.lean")
    if with_equiv:
        scan_rels.insert(1 if with_spec else 0, "lean/SpecEquiv.lean")
    scan_errors: list[str] = []
    for rel in scan_rels:
        fpath = proj_dir / rel
        if not fpath.exists():
            scan_errors.append(f"Missing required Lean file: {rel}")
            continue
        fsrc = fpath.read_text(encoding="utf-8")
        if has_scaffold_marker(fsrc, PLACEHOLDER_MARKER):
            scan_errors.append(f"{rel}: still contains unfinished `{PLACEHOLDER_MARKER}` stub.")
        scan_errors.extend(
            f"{v.file}:{v.line} [{v.rule}] {v.snippet}" for v in scan_banned_constructs(fsrc, rel)
        )
        if rel == "lean/Spec.lean":
            stripped = strip_lean_comments_and_strings(fsrc)
            if manifest.is_idiomatic:
                forbidden_exact = {
                    "GeneratedSpec",
                    "RustBridge",
                    "Proof",
                    "SpecEquiv",
                    "TimeM",
                    "TimedFuns",
                    "Challenge",
                    ns,
                }
                forbidden_prefixes = (
                    "GeneratedSpec.",
                    "RustBridge.",
                    "Proof.",
                    "SpecEquiv.",
                    "TimeM.",
                    "TimedFuns.",
                    "Challenge.",
                    f"{ns}.Funs",
                    f"{ns}.spec",
                )
            else:
                forbidden_exact = {"Proof", "SpecEquiv", "TimedFuns", "Challenge", ns}
                forbidden_prefixes = (
                    "Proof.",
                    "SpecEquiv.",
                    "TimedFuns.",
                    "Challenge.",
                    f"{ns}.Funs",
                    f"{ns}.spec",
                )
            for m_imp in re.finditer(r"(?m)^\s*import\s+([A-Za-z0-9_.']+)", stripped):
                mod = m_imp.group(1)
                if mod in forbidden_exact or any(
                    mod == p or mod.startswith(p + ".") if not p.endswith(".") else mod.startswith(p)
                    for p in forbidden_prefixes
                ):
                    scan_errors.append(
                        f"lean/Spec.lean: must not `import {mod}` "
                        + (
                            f"(idiomatic Aeneas spec allows `Aeneas`, `{ns}.Types`, and optional `SpecCore.*` / `GeneratedTypes`; "
                            "put equivalence proofs in `SpecEquiv.lean`)."
                            if manifest.is_idiomatic
                            else f"(locked Aeneas spec must not depend on `Proof`, `SpecEquiv`, `TimedFuns`, or `{ns}.Funs`)."
                        )
                    )
    if scan_errors:
        report.checks.append(
            AuditCheck(
                name="source_escape_scan",
                passed=False,
                summary=f"Found {len(scan_errors)} soundness/placeholder violation(s).",
                details="\n".join(scan_errors),
            )
        )
    else:
        n_scanned = len(scan_rels)
        noun = "file" if n_scanned == 1 else "files"
        report.checks.append(
            AuditCheck(
                name="source_escape_scan",
                passed=True,
                summary=f"Scanned {n_scanned} agent Lean {noun} — zero forbidden tokens.",
            )
        )

    if not report.passed or translation is None or toolchain is None:
        return report

    # ------------------------------------------------------------------
    # Check 5: the user's workspace builds
    # ------------------------------------------------------------------
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        report.checks.append(
            AuditCheck(name="lean_kernel_audit", passed=False, summary="`lake` executable not found on PATH.")
        )
        return report
    _refresh_project_lake_config(lean_dir, manifest, toolchain)
    try:
        runner = make_lean_runner(lean_dir, allow_unsandboxed=allow_unsandboxed)
    except LeanSandboxError as exc:
        report.checks.append(lean_sandbox_failure(exc))
        return report
    report.checks.append(lean_sandbox_check(runner))

    def _lake(args: list[str], cwd: Path) -> tuple[int, str]:
        proc = runner.run(["lake", *args], cwd=cwd, timeout_s=timeout_s)
        return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()

    rc, out = _lake(["build"], lean_dir)
    if rc != 0:
        report.checks.append(
            AuditCheck(name="lake_build", passed=False, summary="`lake build` failed.", details=out)
        )
        return report
    report.checks.append(AuditCheck(name="lake_build", passed=True, summary="`lake build` succeeded cleanly."))

    # ------------------------------------------------------------------
    # Checks 6 + 7: fresh self-contained stage -> axioms, spec closure, `bwrap` comparator
    # ------------------------------------------------------------------
    stage_root = make_stage_dir(proj_dir, toolchain)
    try:
        stage_lean = stage_root / "lean"
        try:
            build_audit_stage(stage_lean, proj_dir, manifest, translation, toolchain)
            stage_err = ""
        except (AeneasError, OSError) as exc:
            stage_err = str(exc)
        if not stage_err:
            # The prebuilt Aeneas / Mathlib packages must be reusable as-is (never rebuilt here).
            rc, out = _lake(["build", "--no-build", "@aeneas/Aeneas"], stage_lean)
            if rc != 0:
                stage_err = "Staged Aeneas Lean library is not up to date (rebuild `backends/lean`):\n" + out
        if not stage_err and with_py:
            dep_proc = runner.build_dependencies(["verleank/SpecCore"], cwd=stage_lean, timeout_s=timeout_s)
            if dep_proc.returncode != 0:
                stage_err = (
                    "Building staged `verleank/SpecCore` failed:\n"
                    + (dep_proc.stdout + "\n" + dep_proc.stderr).strip()
                )
        if not stage_err:
            build_targets = [
                ns,
                *(
                    [
                        *(["GeneratedTypes"] if manifest.has_types else []),
                        "GeneratedSpec",
                        "RustBridge",
                    ]
                    if with_py
                    else []
                ),
                *(["Spec"] if with_spec else []),
                *(["SpecEquiv"] if with_equiv else []),
                *(["TimeM", "TimedFuns"] if manifest.has_time_bounds else []),
                "Challenge",
                "Proof",
            ]
            rc, out = _lake(["build", *build_targets], stage_lean)
            if rc != 0:
                stage_err = f"`lake build {' '.join(build_targets)}` failed in the fresh audit stage:\n" + out
        if stage_err:
            report.checks.append(
                AuditCheck(
                    name="spec_equiv_and_axioms",
                    passed=False,
                    summary="Building the self-contained audit workspace failed.",
                    details=stage_err,
                )
            )
            return report

        audit_src, decls_to_audit = _render_axiom_audit_file(manifest)
        tmp_audit = stage_lean / _AUDIT_CHECK_FILE
        tmp_audit.write_text(audit_src, encoding="utf-8")
        try:
            rc, ax_out = _lake(["env", "lean", str(tmp_audit)], stage_lean)
        finally:
            tmp_audit.unlink(missing_ok=True)
        if rc != 0:
            report.checks.append(
                AuditCheck(
                    name="spec_equiv_and_axioms",
                    passed=False,
                    summary="`#print axioms` failed.",
                    details=ax_out,
                )
            )
            return report
        ax_reports = parse_print_axioms(ax_out, allowed_axioms=ALLOWED_STANDARD_AXIOMS)
        reported = {r.declaration for r in ax_reports}
        missing = [d for d in decls_to_audit if d not in reported]
        bad = [r for r in ax_reports if not r.ok]
        used_axioms = sorted({ax for r in ax_reports for ax in r.axioms})
        tcb.axioms_used = used_axioms
        if missing or bad:
            report.checks.append(
                AuditCheck(
                    name="spec_equiv_and_axioms",
                    passed=False,
                    summary=(
                        f"Missing axiom reports for {missing}."
                        if missing
                        else "Forbidden axioms: " + ", ".join(f"{r.declaration}={list(r.non_standard)}" for r in bad)
                    ),
                    details=ax_out,
                )
            )
            return report

        closure_note = "all Rust sources locked (`--lock-impl`)"
        timed_targets = [t.name for t in manifest.targets if t.has_time_bound]
        env_decls_stage: list[RustEnvDecl] | None = None
        if not manifest.lock_impl or timed_targets:
            try:
                env_decls_stage = inspect_rust_lean_env(
                    stage_lean,
                    ns,
                    with_spec=manifest.has_user_locked_spec_lean,
                    with_python_spec=with_py,
                    with_challenge=True,
                    timeout_s=timeout_s,
                    runner=runner,
                )
                if manifest.is_idiomatic and not manifest.lock_impl:
                    idiomatic_spec_decls = inspect_rust_lean_env(
                        stage_lean,
                        ns,
                        with_spec=True,
                        with_python_spec=False,
                        with_challenge=False,
                        timeout_s=timeout_s,
                        runner=runner,
                    )
                    env_decls_stage.extend(d for d in idiomatic_spec_decls if d.module == "Spec")
            except (AnalysisError, AeneasError) as exc:
                report.checks.append(
                    AuditCheck(
                        name="spec_equiv_and_axioms",
                        passed=False,
                        summary="Inspecting elaborated Lean environment in audit stage failed.",
                        details=str(exc),
                    )
                )
                return report

        if not manifest.lock_impl and env_decls_stage is not None:
            try:
                closure_errors = check_locked_spec_closure(
                    env_decls_stage,
                    namespace=ns,
                    decl_sources=extract_decl_sources(translation.types_lean, translation.funs_lean, ns),
                    locked_sources=LOCKED_RUST_SOURCES,
                    target_names=[t.name for t in manifest.targets],
                    with_challenge=True,
                )
            except (AnalysisError, AeneasError) as exc:
                closure_errors = [str(exc)]
            if closure_errors:
                report.checks.append(
                    AuditCheck(
                        name="spec_equiv_and_axioms",
                        passed=False,
                        summary="The locked specification depends on agent-editable Rust code.",
                        details="\n".join(closure_errors),
                    )
                )
                return report
            closure_note = "locked spec closure is self-contained"

        if timed_targets and env_decls_stage is not None:
            time_errors = check_timed_targets_complexity_policy(env_decls_stage, translation, timed_targets)
            if time_errors:
                report.checks.append(
                    AuditCheck(
                        name="time_complexity_policy",
                        passed=False,
                        summary=f"{len(time_errors)} complexity anti-cheat violation(s) (hidden loop/recursion).",
                        details="\n".join(time_errors),
                    )
                )
                return report
            report.checks.append(
                AuditCheck(
                    name="time_complexity_policy",
                    passed=True,
                    summary=(
                        f"Verified loop-free O(1) bodies/setup for {len(timed_targets)} timed target(s): "
                        + ", ".join(timed_targets)
                    ),
                )
            )
        if with_equiv:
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
                    f"Verified {len(decls_to_audit)} declarations{equiv_note} in a fresh workspace; {closure_note}; "
                    f"axioms: {{{', '.join(used_axioms) if used_axioms else 'none'}}}."
                ),
            )
        )

        rc, cmp_out = _run([lake_bin, "comparator", "--config=comparator.json"], stage_lean, timeout_s)
        report.checks.append(
            AuditCheck(
                name="lake_comparator",
                passed=rc == 0,
                summary=(
                    "`lake comparator` independently verified kernel replay, axioms, and exact signatures against Challenge.lean."
                    if rc == 0
                    else "`lake comparator` rejected solution."
                ),
                details="" if rc == 0 else cmp_out,
            )
        )
    finally:
        shutil.rmtree(stage_root, ignore_errors=True)

    # ------------------------------------------------------------------
    # Check 8: Rust property tests
    # ------------------------------------------------------------------
    if skip_pbt:
        report.checks.append(
            AuditCheck(name="pbt_suites", passed=True, skipped=True, summary="Skipped via `--skip-pbt`.")
        )
    else:
        rust_pbt = run_rust_pbt(proj_dir, timeout_s=timeout_s, sandbox=sandbox)
        report.checks.append(
            AuditCheck(
                name="rust_cargo_pbt",
                passed=rust_pbt.passed,
                skipped=rust_pbt.skipped,
                summary=rust_pbt.summary,
                details="" if rust_pbt.passed else rust_pbt.output,
            )
        )

    # ------------------------------------------------------------------
    # Check 9: Rust PyO3 + rust-numpy FFI integrity & binary PBT / counterexample replay
    # ------------------------------------------------------------------
    wrapper_rel = f"dist/{manifest.safe_pkg_name}_ffi.py"
    bridge_dir = proj_dir / "dist" / "py_bridge"
    has_ffi_artifacts = (
        (proj_dir / wrapper_rel).exists()
        or bridge_dir.is_dir()
        or (locks is not None and bool(locks.ffi_artifacts))
    )
    if not has_ffi_artifacts:
        report.checks.append(
            AuditCheck(
                name="ffi_binary_integrity",
                passed=True,
                skipped=True,
                summary="No Rust PyO3 FFI library built under `dist/` (run `verleank ffi` to build and lock Python/NumPy bindings).",
            )
        )
        return report

    ffi_targets = [t for t in manifest.targets if t.ffi]
    ffi_errors: list[str] = []
    if locks is None or not locks.ffi_artifacts or locks.ffi_impl_sha256 is None or locks.ffi_impl_sha256 == "":
        ffi_errors.append(
            "FFI files exist under `dist/` without matching FFI locks in `.verleank/locks.json` "
            "(rebuild with `verleank ffi`)."
        )
    else:
        cur_rust_hash = rust_ffi_source_hash(rust_dir)
        if cur_rust_hash != locks.ffi_impl_sha256:
            ffi_errors.append(
                "`rust/src/` changed since `verleank ffi` built `dist/` "
                "(stale FFI library; rebuild with `verleank ffi`)."
            )
        ffi_errors.extend(verify_ffi_artifact_locks(proj_dir, locks))

        mod_prefix = f"dist/{rust_pyo3_module_name(manifest)}"
        so_rels = [rel for rel in locks.ffi_artifacts if rel.startswith(mod_prefix)]
        if not so_rels:
            ffi_errors.append(f"Missing locked PyO3 shared library `{mod_prefix}*` in `.verleank/locks.json`.")
        elif ffi_targets:
            so_filename = Path(so_rels[0]).name
            try:
                expected_files = {
                    "dist/py_bridge/Cargo.toml": generate_pyo3_cargo_toml(manifest, ffi_targets),
                    "dist/py_bridge/src/lib.rs": generate_pyo3_lib_rs(manifest, ffi_targets, translation),
                    wrapper_rel: generate_rust_python_wrapper(
                        manifest,
                        ffi_targets,
                        so_filename,
                        translation,
                        spec_source=read_py_spec(proj_dir, manifest),
                    ),
                }
            except FFIBuildError as exc:
                expected_files = {}
                ffi_errors.append(f"Re-deriving the FFI bridge failed: {exc}")
            for rel, expected_src in expected_files.items():
                p = proj_dir / rel
                if not p.exists():
                    ffi_errors.append(f"Missing generated FFI file: {rel}")
                elif p.read_text(encoding="utf-8") != expected_src:
                    ffi_errors.append(
                        f"Generated FFI file `{rel}` differs from a fresh deterministic derivation "
                        "(manual edit or stale build; rebuild with `verleank ffi`)."
                    )
            lib_rs_path = proj_dir / "dist" / "py_bridge" / "src" / "lib.rs"
            if lib_rs_path.exists():
                stripped_bridge = strip_rust_comments_and_strings(lib_rs_path.read_text(encoding="utf-8"))
                if re.search(r"\bunsafe\b", stripped_bridge):
                    ffi_errors.append("`dist/py_bridge/src/lib.rs` contains forbidden handwritten `unsafe` code.")

    for rel in ("dist/py_bridge/src/lib.rs", wrapper_rel):
        p = proj_dir / rel
        if p.exists():
            tcb.tcb_files.append((rel, _count_lines(p)))
    tcb.trusted_toolchain.append(("PyO3 / rustc", "cdylib"))

    if ffi_errors:
        report.checks.append(
            AuditCheck(
                name="ffi_binary_integrity",
                passed=False,
                summary=f"{len(ffi_errors)} Rust PyO3 FFI integrity violation(s).",
                details="\n".join(ffi_errors),
            )
        )
        return report

    if not skip_pbt and with_py:
        ffi_pbt = run_python_pbt(proj_dir, ffi_only=True, timeout_s=timeout_s, sandbox=sandbox)
        if not ffi_pbt.passed and not ffi_pbt.skipped:
            report.checks.append(
                AuditCheck(
                    name="ffi_binary_integrity",
                    passed=False,
                    summary=f"Rust PyO3 FFI binary PBT / counterexample replay failed: {ffi_pbt.summary}",
                    details=ffi_pbt.output,
                )
            )
            return report
        pbt_note = f"; FFI binary PBT: {ffi_pbt.summary}" if not ffi_pbt.skipped else ""
    else:
        pbt_note = ""

    n_arts = len(locks.ffi_artifacts) if locks is not None else 0
    report.checks.append(
        AuditCheck(
            name="ffi_binary_integrity",
            passed=True,
            summary=(
                f"Verified {n_arts} PyO3 FFI artifact lock(s), fresh rust source hash, "
                f"and deterministic zero-unsafe bridge{pbt_note}."
            ),
        )
    )
    return report
