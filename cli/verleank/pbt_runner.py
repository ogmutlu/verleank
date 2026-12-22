"""Unified PBT runner (`verleank pbt`) across Python Hypothesis, Lean Plausible, and FFI `.so`."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from verleank.lean_sandbox import LeanRunner
from verleank.manifest import load_manifest
from verleank.sandbox import AgentSandbox, SandboxError
from verleank.scaffold import (
    AUTOGEN_LEAN_HEADER,
    PLACEHOLDER_MARKER,
    REPO_ROOT,
    _render_domain_pbt_stub,
    _render_lean_pbt,
    _render_lean_sandbox,
    _write_if_missing_or_marker,
    has_scaffold_marker,
)


@dataclass
class PBTSuiteOutcome:
    """Result of executing a single PBT backend (`python`, `lean`, or `ffi`)."""

    kind: str
    passed: bool
    skipped: bool = False
    summary: str = ""
    output: str = ""


@dataclass
class PBTRunReport:
    """Aggregated result across requested PBT suites."""

    outcomes: list[PBTSuiteOutcome] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return all(o.passed or o.skipped for o in self.outcomes)


_VERLEANK_PYTHON_DIRS = (REPO_ROOT / "core" / "python", REPO_ROOT / "cli")


def _python_env(project_dir: Path) -> dict[str, str]:
    env = dict(os.environ)
    py_paths = [*(str(p) for p in _VERLEANK_PYTHON_DIRS), str(REPO_ROOT), str(project_dir)]
    existing = env.get("PYTHONPATH", "")
    if existing:
        py_paths.append(existing)
    env["PYTHONPATH"] = os.pathsep.join(py_paths)
    return env


def python_runner_cmd(
    project_dir: Path,
    *,
    extra_packages: tuple[str, ...] = (),
) -> list[str]:
    """Build the Python invocation prefix respecting `[hunt].python` / `[hunt].packages`."""
    try:
        manifest = load_manifest(project_dir)
    except FileNotFoundError:
        return [sys.executable]
    if manifest.hunt_python:
        return [manifest.hunt_python]
    pkgs = list(manifest.hunt_packages)
    if pkgs:
        uv_bin = shutil.which("uv")
        if uv_bin is not None:
            cmd = [uv_bin, "run"]
            seen: set[str] = set()
            for p in (*extra_packages, *pkgs):
                if p not in seen:
                    seen.add(p)
                    cmd.extend(["--with", p])
            cmd.append("python")
            return cmd
    return [sys.executable]


def _install_wheels(packages: list[str], dest: Path, *, timeout_s: float) -> None:
    """Install `[hunt].packages` into `dest` for the sandboxed interpreter.

    The package list is agent-writable, so only wheels are accepted: installing one runs no code,
    while a source distribution would run its build script on the host. Tries uv's cache first.
    """
    uv_bin = shutil.which("uv")
    if uv_bin is None:
        raise SandboxError("`uv` is required to install `[hunt].packages`.")
    cmd = [uv_bin, "pip", "install", "--only-binary", ":all:", "--python", sys.executable, "--target", str(dest)]
    for offline in (["--offline"], []):
        # Run outside the project, whose `uv.toml` / `pyproject.toml` could redirect the index.
        proc = subprocess.run(
            [*cmd, *offline, "--", *packages],
            cwd=dest.parent, capture_output=True, text=True, timeout=timeout_s, check=False,
        )
        if proc.returncode == 0:
            return
    raise SandboxError(f"Could not install `[hunt].packages` {packages} from wheels:\n{proc.stderr.strip()}")


def _run_pytest_sandboxed(
    project_dir: Path,
    pytest_args: list[str],
    *,
    env: dict[str, str],
    sandbox: AgentSandbox,
    read_only: tuple[Path, ...],
    timeout_s: float,
) -> subprocess.CompletedProcess[str]:
    """Run pytest under the audit's sandbox, honouring `[hunt].python` / `[hunt].packages`."""
    manifest = load_manifest(project_dir)
    python = Path(sys.executable)
    if manifest.hunt_python:
        found = shutil.which(manifest.hunt_python, path=os.environ.get("PATH"))
        python = Path(found) if found is not None else project_dir / manifest.hunt_python
    with tempfile.TemporaryDirectory(prefix="verleank_site_") as tmp:
        site = Path(tmp) / "site"
        site.mkdir()
        if manifest.hunt_packages and not manifest.hunt_python:
            _install_wheels(manifest.hunt_packages, site, timeout_s=timeout_s)
        path = [*_VERLEANK_PYTHON_DIRS, project_dir, site]
        return sandbox.run_python(
            python,
            ["-m", "pytest", "-p", "no:cacheprovider", *pytest_args],
            project_dir=project_dir,
            env={**env, "PYTHONPATH": os.pathsep.join(str(p) for p in path)},
            read_only=[*path, *read_only],
            timeout_s=timeout_s,
        )


def run_python_pbt(
    project_dir: Path,
    *,
    ffi_only: bool = False,
    timeout_s: float = 180.0,
    sandbox: AgentSandbox | None = None,
    sandbox_read_only: tuple[Path, ...] = (),
) -> PBTSuiteOutcome:
    """Execute all Python Hypothesis PBT files (`pbt/test_*.py`) via pytest.

    `verleank audit` passes its `sandbox`: the tests import agent Python and the compiled FFI `.so`.
    `sandbox_read_only` lists further paths they need (the Lean toolchain a Lean `.so` links to).
    """
    pbt_dir = project_dir / "pbt"
    test_files = sorted(pbt_dir.glob("test_*.py")) if pbt_dir.is_dir() else []
    if not test_files:
        return PBTSuiteOutcome(
            kind="ffi" if ffi_only else "python",
            passed=True,
            skipped=True,
            summary=f"No Python PBT test files under {pbt_dir} (skipped).",
        )

    ffi_env = {"VERLEANK_TEST_FFI": "1" if ffi_only else "0"}
    pytest_args = ["-v", *(str(p) for p in test_files), "-k", "test_ffi_" if ffi_only else "not test_ffi_"]
    if sandbox is not None and sandbox.sandboxed:
        try:
            proc = _run_pytest_sandboxed(
                project_dir,
                pytest_args,
                env=ffi_env,
                sandbox=sandbox,
                read_only=sandbox_read_only,
                timeout_s=timeout_s,
            )
        except SandboxError as exc:
            return PBTSuiteOutcome(
                kind="ffi" if ffi_only else "python",
                passed=False,
                summary="Could not run the Python property tests inside the sandbox.",
                output=str(exc),
            )
    else:
        py_prefix = python_runner_cmd(project_dir, extra_packages=("pytest", "hypothesis"))
        proc = subprocess.run(
            [*py_prefix, "-m", "pytest", *pytest_args],
            cwd=project_dir,
            env={**_python_env(project_dir), **ffi_env},
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    out = (proc.stdout + "\n" + proc.stderr).strip()
    # pytest exit code 5 means "no tests collected" (e.g., no FFI targets)
    if proc.returncode == 5:
        return PBTSuiteOutcome(
            kind="ffi" if ffi_only else "python",
            passed=True,
            skipped=True,
            summary="No matching tests collected.",
            output=out,
        )
    ok = proc.returncode == 0
    last_line = next((ln.strip() for ln in reversed(out.splitlines()) if ln.strip()), "")
    return PBTSuiteOutcome(
        kind="ffi" if ffi_only else "python",
        passed=ok,
        summary=last_line or ("PASS" if ok else "FAIL"),
        output=out,
    )


def run_lean_pbt(
    project_dir: Path, *, timeout_s: float = 240.0, runner: LeanRunner | None = None
) -> PBTSuiteOutcome:
    """Execute Lean 4 `Plausible` tests (`lake test`) in `<project>/lean`.

    `verleank audit` passes its sandboxed `runner`: `lake test` compiles and runs agent code.
    """
    manifest = load_manifest(project_dir)
    lean_dir = project_dir / "lean"

    # Refresh autogenerated PBT.lean if Impl.lean moved from placeholder -> real implementation
    impl_file = lean_dir / "Impl.lean"
    impl_ready = (
        manifest.needs_lean_impl
        and impl_file.exists()
        and not has_scaffold_marker(impl_file.read_text(encoding="utf-8"), PLACEHOLDER_MARKER)
    )
    domain_pbt_file = lean_dir / "DomainPBT.lean"
    if not domain_pbt_file.exists():
        domain_pbt_file.write_text(_render_domain_pbt_stub(manifest), encoding="utf-8")
    has_domain_lib = (
        (lean_dir / "lakefile.toml").exists()
        and 'name = "DomainPBT"' in (lean_dir / "lakefile.toml").read_text(encoding="utf-8")
    )
    _write_if_missing_or_marker(
        lean_dir / "PBT.lean",
        _render_lean_pbt(manifest, impl_ready=impl_ready, include_domain=has_domain_lib),
        AUTOGEN_LEAN_HEADER,
    )
    _write_if_missing_or_marker(
        lean_dir / "Sandbox.lean",
        _render_lean_sandbox(manifest, impl_ready=impl_ready),
        AUTOGEN_LEAN_HEADER,
    )

    if runner is not None:
        proc = runner.run(["lake", "test"], cwd=lean_dir, timeout_s=timeout_s)
    else:
        lake_bin = shutil.which("lake")
        if lake_bin is None:
            return PBTSuiteOutcome(
                kind="lean",
                passed=False,
                summary="`lake` not found on PATH.",
            )
        proc = subprocess.run(
            [lake_bin, "test"],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    out = (proc.stdout + "\n" + proc.stderr).strip()
    ok = proc.returncode == 0
    summary_line = next(
        (ln.strip() for ln in reversed(out.splitlines()) if "PBT Summary" in ln),
        next((ln.strip() for ln in reversed(out.splitlines()) if ln.strip()), ""),
    )
    return PBTSuiteOutcome(
        kind="lean",
        passed=ok,
        summary=summary_line or ("PASS" if ok else "FAIL"),
        output=out,
    )


def rust_cargo_env() -> dict[str, str]:
    """Environment for every cargo invocation on a verified crate: `unsafe` is a hard error."""
    env = dict(os.environ)
    flags = env.get("RUSTFLAGS", "").strip()
    env["RUSTFLAGS"] = f"{flags} -F unsafe-code".strip()
    return env


def run_cargo(
    args: list[str], *, rust_dir: Path, sandbox: AgentSandbox | None, timeout_s: float
) -> subprocess.CompletedProcess[str]:
    """`cargo <args>` on a policy-checked crate, inside `sandbox` when one is given."""
    env = rust_cargo_env()
    if sandbox is not None and sandbox.sandboxed:
        return sandbox.run_cargo(args, rust_dir=rust_dir, rustflags=env["RUSTFLAGS"], timeout_s=timeout_s)
    return subprocess.run(
        ["cargo", *args, "--manifest-path", str(rust_dir / "Cargo.toml")],
        cwd=rust_dir,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )


def run_rust_pbt(
    project_dir: Path, *, timeout_s: float = 600.0, sandbox: AgentSandbox | None = None
) -> PBTSuiteOutcome:
    """Run the dependency-free Rust property tests (`cargo test`) of a Rust + Aeneas project.

    `verleank audit` passes its `sandbox`: the tests and the crate under test are agent code.
    """
    # Lazy import: only Rust projects need the Rust policy scanner.
    from verleank.scanner import RUST_BUILD_POLICY_RULES, validate_rust_crate_policy

    rust_dir = project_dir / "rust"
    if shutil.which("cargo") is None:
        return PBTSuiteOutcome(kind="rust", passed=False, summary="`cargo` not found on PATH.")
    if not (rust_dir / "Cargo.toml").exists():
        return PBTSuiteOutcome(kind="rust", passed=False, summary=f"Missing {rust_dir / 'Cargo.toml'}.")
    # Never let cargo execute a build script, proc-macro or toolchain of an unvetted crate.
    violations = [
        v
        for v in validate_rust_crate_policy(rust_dir, allow_todo=True)
        if v.rule in RUST_BUILD_POLICY_RULES
    ]
    if violations:
        return PBTSuiteOutcome(
            kind="rust",
            passed=False,
            summary="Rust crate violates the verleank build policy (refusing to run cargo).",
            output="\n".join(f"{v.file}:{v.line} [{v.rule}] {v.snippet}" for v in violations),
        )
    try:
        proc = run_cargo(["test"], rust_dir=rust_dir, sandbox=sandbox, timeout_s=timeout_s)
    except SandboxError as exc:
        return PBTSuiteOutcome(kind="rust", passed=False, summary="Could not sandbox `cargo test`.", output=str(exc))
    out = (proc.stdout + "\n" + proc.stderr).strip()
    ok = proc.returncode == 0
    results = [ln.strip() for ln in out.splitlines() if ln.strip().startswith("test result:")]
    n_passed = sum(int(m.group(1)) for ln in results if (m := re.search(r"(\d+) passed", ln)) is not None)
    n_failed = sum(int(m.group(1)) for ln in results if (m := re.search(r"(\d+) failed", ln)) is not None)
    if ok:
        summary = f"cargo test: {n_passed} passed, {n_failed} failed"
    else:
        summary = (
            f"cargo test: {n_passed} passed, {n_failed} failed"
            if results
            else "cargo test failed to build or run"
        )
    return PBTSuiteOutcome(kind="rust", passed=ok, summary=summary, output=out)


def run_pbt(
    project_dir: Path,
    *,
    python: bool = False,
    lean: bool = False,
    ffi: bool = False,
    rust: bool = False,
) -> PBTRunReport:
    """Run requested PBT suites (defaults: Python+Lean for Python-origin, Lean for Lean, cargo for Rust)."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)

    if manifest.is_rust_project:
        report = PBTRunReport()
        skipped = "Rust + Aeneas project (properties run with `cargo test`)."
        has_py_pbt = (proj_dir / "pbt").is_dir() and any((proj_dir / "pbt").glob("test_*.py"))
        if python:
            if manifest.effective_spec_source == "python" and has_py_pbt:
                report.outcomes.append(run_python_pbt(proj_dir, ffi_only=False))
            else:
                report.outcomes.append(PBTSuiteOutcome(kind="python", passed=True, skipped=True, summary=skipped))
        if lean:
            report.outcomes.append(PBTSuiteOutcome(kind="lean", passed=True, skipped=True, summary=skipped))
        if ffi:
            if has_py_pbt:
                report.outcomes.append(run_python_pbt(proj_dir, ffi_only=True))
            else:
                report.outcomes.append(PBTSuiteOutcome(kind="ffi", passed=True, skipped=True, summary=skipped))
        if rust or not (python or lean or ffi):
            report.outcomes.append(run_rust_pbt(proj_dir))
        return report
    if rust:
        raise ValueError("`--rust` PBT only applies to Rust + Aeneas projects (`--impl rust`).")

    if not python and not lean and not ffi:
        lean = True
        python = manifest.uses_python_files

    report = PBTRunReport()
    if python:
        if not manifest.uses_python_files:
            report.outcomes.append(
                PBTSuiteOutcome(
                    kind="python",
                    passed=True,
                    skipped=True,
                    summary="Pure Lean project (no Python spec PBT).",
                )
            )
        else:
            report.outcomes.append(run_python_pbt(proj_dir, ffi_only=False))
    if lean:
        report.outcomes.append(run_lean_pbt(proj_dir))
    if ffi:
        report.outcomes.append(run_python_pbt(proj_dir, ffi_only=True))
    return report
