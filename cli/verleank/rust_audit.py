"""Zero-trust audit for Rust + Aeneas projects (`verleank audit` on `--from rust` projects).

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

import shutil
import subprocess
from pathlib import Path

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
    resolve_aeneas_toolchain,
    rust_crate_name,
    stage_aeneas_packages,
    translate_rust_crate,
    write_aeneas_lake_config,
)
from verleank.analyze import AnalysisError, check_locked_spec_closure, inspect_rust_lean_env
from verleank.audit import (
    AuditCheck,
    AuditReport,
    _count_lines,
    lean_sandbox_check,
    lean_sandbox_failure,
)
from verleank.lean_sandbox import LeanSandboxError, make_lean_runner
from verleank.manifest import LockState, ProjectManifest, load_locks, load_manifest, verify_locks
from verleank.pbt_runner import run_rust_pbt, rust_cargo_env
from verleank.rust_scaffold import (
    check_translation_against_locks,
    rust_locked_relpaths,
    rust_namespace_for,
)
from verleank.scaffold import PLACEHOLDER_MARKER, has_scaffold_marker
from verleank.scanner import (
    ALLOWED_STANDARD_AXIOMS,
    parse_print_axioms,
    scan_banned_constructs,
    validate_rust_crate_policy,
)

_AUDIT_CHECK_FILE = "_verleankAuditCheck.lean"


def _run(cmd: list[str], cwd: Path, timeout_s: float, env: dict[str, str] | None = None) -> tuple[int, str]:
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout_s, check=False)
    return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()


def _populate_tcb(report: AuditReport, proj_dir: Path, manifest: ProjectManifest) -> None:
    tcb = report.tcb
    spec_rel = "rust/src/spec.rs" if manifest.effective_spec_source == "rust" else "lean/Spec.lean"
    tcb_rels = [spec_rel]
    if (proj_dir / "rust" / "src" / "types.rs").exists():
        tcb_rels.append("rust/src/types.rs")
    tcb_rels.extend(["rust/Cargo.toml", "lean/Challenge.lean"])
    tcb.tcb_files = [(rel, _count_lines(proj_dir / rel)) for rel in tcb_rels]
    ns = manifest.rust_namespace
    src_dir = proj_dir / "rust" / "src"
    rust_impl = [
        p.relative_to(proj_dir).as_posix()
        for p in (sorted(src_dir.rglob("*.rs")) if src_dir.is_dir() else [])
        if p.relative_to(proj_dir).as_posix() not in tcb_rels
    ]
    tcb.untrusted_verified_files = [*rust_impl, f"lean/{ns}/Funs.lean (generated)", "lean/Proof.lean"]


def _write_if_changed(path: Path, content: str) -> None:
    if not path.exists() or path.read_text(encoding="utf-8") != content:
        path.write_text(content, encoding="utf-8")


def _refresh_project_lake_config(
    lean_dir: Path, manifest: ProjectManifest, toolchain: AeneasToolchain
) -> None:
    """Keep the (derived, untrusted) workspace Lake config pointing at the resolved toolchain."""
    ns = manifest.rust_namespace
    aeneas_path = lake_dep_path(toolchain.lean_dir, lean_dir)
    expected_lakefile = render_aeneas_lakefile(
        manifest.safe_pkg_name,
        ns,
        aeneas_path=aeneas_path,
        with_spec=manifest.effective_spec_source == "lean",
    )
    lakefile = lean_dir / "lakefile.toml"
    manifest_file = lean_dir / "lake-manifest.json"
    expected_manifest = render_aeneas_lake_manifest(
        manifest.safe_pkg_name,
        toolchain,
        aeneas_path=aeneas_path,
        packages_base=f"{aeneas_path}/.lake/packages",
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
            with_spec=manifest.effective_spec_source == "lean",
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
    with_spec = manifest.effective_spec_source == "lean"
    lean_dir = proj_dir / "lean"
    stage_lean.mkdir(parents=True, exist_ok=True)
    stage_aeneas_packages(toolchain, stage_lean / ".lake" / "packages")
    (stage_lean / ns).mkdir(parents=True, exist_ok=True)
    (stage_lean / ns / "Types.lean").write_text(translation.types_lean, encoding="utf-8")
    (stage_lean / ns / "Funs.lean").write_text(translation.funs_lean, encoding="utf-8")
    for name in (*(["Spec.lean"] if with_spec else []), "Challenge.lean", "Proof.lean", "comparator.json"):
        shutil.copyfile(lean_dir / name, stage_lean / name)
    (stage_lean / "lean-toolchain").write_text(toolchain.lean_toolchain + "\n", encoding="utf-8")
    (stage_lean / "lakefile.toml").write_text(
        render_aeneas_lakefile(
            manifest.safe_pkg_name, ns, aeneas_path=".lake/packages/aeneas", with_spec=with_spec
        ),
        encoding="utf-8",
    )
    (stage_lean / "lake-manifest.json").write_text(
        render_aeneas_lake_manifest(
            manifest.safe_pkg_name,
            toolchain,
            aeneas_path=".lake/packages/aeneas",
            packages_base=".lake/packages",
        ),
        encoding="utf-8",
    )


def _render_axiom_audit_file(manifest: ProjectManifest) -> tuple[str, list[str]]:
    ns = manifest.rust_namespace
    decls: list[str] = []
    for t in manifest.targets:
        decls.append(f"{ns}.{t.name}")
        decls.append(f"{t.name}_correct")
    lines = ["import Proof", "", *(f"#print axioms {d}" for d in decls)]
    return "\n".join(lines) + "\n", decls


def audit_rust_project(
    project_dir: Path,
    *,
    skip_pbt: bool = False,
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
    with_spec = manifest.effective_spec_source == "lean"
    report = AuditReport(project_name=manifest.name, origin=manifest.origin)
    _populate_tcb(report, proj_dir, manifest)
    tcb = report.tcb

    if not ns or not manifest.targets:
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
    cargo_bin = shutil.which("cargo")
    if cargo_bin is None:
        report.checks.append(
            AuditCheck(name="rust_escape_scan", passed=False, summary="`cargo` executable not found on PATH.")
        )
        return report
    rc, out = _run(
        [cargo_bin, "check", "--lib", "--manifest-path", str(rust_dir / "Cargo.toml")],
        rust_dir,
        timeout_s,
        env=rust_cargo_env(),
    )
    if rc != 0:
        report.checks.append(
            AuditCheck(
                name="rust_escape_scan",
                passed=False,
                summary='`cargo check` with `RUSTFLAGS="-F unsafe-code"` failed.',
                details=out,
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
        toolchain = resolve_aeneas_toolchain(aeneas_dir, manifest_aeneas_dir=manifest.aeneas_dir)
        crate = rust_crate_name(rust_dir)
        if crate != manifest.rust_crate_name or rust_namespace_for(crate) != ns:
            raise AeneasError(
                f"Crate name `{crate}` does not match the synced project (`{manifest.rust_crate_name}`)."
            )
        translation = translate_rust_crate(rust_dir, None, ns, toolchain, timeout_s=timeout_s)
        drift = compare_translation(translation, lean_dir / ns)
        drift.extend(check_translation_against_locks(manifest, translation, locks))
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
    except (AeneasError, OSError, subprocess.TimeoutExpired) as exc:
        report.checks.append(
            AuditCheck(
                name="retranslate_determinism",
                passed=False,
                summary="Charon + Aeneas translation of `rust/` failed.",
                details=str(exc),
            )
        )

    # ------------------------------------------------------------------
    # Check 4: static source-escape scan of the agent-written Lean proof
    # ------------------------------------------------------------------
    proof_rel = "lean/Proof.lean"
    proof_path = proj_dir / proof_rel
    scan_errors: list[str] = []
    if not proof_path.exists():
        scan_errors.append(f"Missing required Lean file: {proof_rel}")
    else:
        proof_src = proof_path.read_text(encoding="utf-8")
        if has_scaffold_marker(proof_src, PLACEHOLDER_MARKER):
            scan_errors.append(f"{proof_rel}: still contains unfinished `{PLACEHOLDER_MARKER}` stub.")
        scan_errors.extend(
            f"{v.file}:{v.line} [{v.rule}] {v.snippet}" for v in scan_banned_constructs(proof_src, proof_rel)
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
        report.checks.append(
            AuditCheck(
                name="source_escape_scan",
                passed=True,
                summary="Scanned 1 agent Lean file — zero forbidden tokens.",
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
        if not stage_err:
            build_targets = [ns, *(["Spec"] if with_spec else []), "Challenge", "Proof"]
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
        if not manifest.lock_impl:
            try:
                env_decls = inspect_rust_lean_env(
                    stage_lean, ns, with_spec=with_spec, with_challenge=True, timeout_s=timeout_s
                )
                closure_errors = check_locked_spec_closure(
                    env_decls,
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
        report.checks.append(
            AuditCheck(
                name="spec_equiv_and_axioms",
                passed=True,
                summary=(
                    f"Verified {len(decls_to_audit)} declarations in a fresh workspace; {closure_note}; "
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
        rust_pbt = run_rust_pbt(proj_dir, timeout_s=timeout_s)
        report.checks.append(
            AuditCheck(
                name="rust_cargo_pbt",
                passed=rust_pbt.passed,
                skipped=rust_pbt.skipped,
                summary=rust_pbt.summary,
                details="" if rust_pbt.passed else rust_pbt.output,
            )
        )

    report.checks.append(
        AuditCheck(
            name="ffi_binary_integrity",
            passed=True,
            skipped=True,
            summary="Rust + Aeneas verifies safe Rust directly (no FFI required).",
        )
    )
    return report
