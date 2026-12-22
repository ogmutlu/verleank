"""The shared `bwrap` policy, and the cargo / Python steps `verleank audit` runs under it."""

from __future__ import annotations

import os
import shutil
import sys
from pathlib import Path

import pytest

import verleank.sandbox as sandbox_mod
from pyspec.ffi_gen import extension_filename
from verleank.audit import audit_project
from verleank.cli import main as cli_main
from verleank.manifest import load_manifest, sha256_file
from verleank.pbt_runner import run_python_pbt, run_rust_pbt
from verleank.sandbox import (
    SandboxError,
    escaping_symlinks,
    isolation_args,
    make_agent_sandbox,
    python_prefixes,
)
from verleank.scaffold import REPO_LEAN_DIR
from verleank.scanner import RUST_BUILD_POLICY_RULES, validate_rust_crate_policy

HAS_BWRAP = shutil.which("bwrap") is not None
HAS_CARGO = shutil.which("cargo") is not None and shutil.which("rustc") is not None

_CARGO_TOML = '[package]\nname = "probe"\nversion = "0.1.0"\nedition = "2021"\n\n[lib]\npath = "src/lib.rs"\n'


def _crate(project: Path, *, cargo_extra: str = "") -> Path:
    rust_dir = project / "rust"
    (rust_dir / "src").mkdir(parents=True)
    (rust_dir / "Cargo.toml").write_text(_CARGO_TOML + cargo_extra, encoding="utf-8")
    (rust_dir / "src" / "lib.rs").write_text("pub fn id(x: u64) -> u64 {\n    x\n}\n", encoding="utf-8")
    return rust_dir


# ---------------------------------------------------------------------------
# Policy (no tools needed)
# ---------------------------------------------------------------------------


def test_isolation_never_exposes_a_hidden_root(tmp_path: Path) -> None:
    home = Path.home()
    for exposed in (home, home.parent, Path("/"), Path("/tmp")):
        with pytest.raises(SandboxError, match="hidden directory"):
            isolation_args("bwrap", env={}, read_only=[exposed])
    link = tmp_path / "innocent"
    link.symlink_to(home)
    with pytest.raises(SandboxError, match="hidden directory"):
        isolation_args("bwrap", env={}, read_only=[link])

    # Nested paths are exposed once; paths that are visible anyway are not bound again.
    (tmp_path / "a" / "b").mkdir(parents=True)
    argv = isolation_args("bwrap", env={"K": "v"}, read_only=[tmp_path / "a" / "b", tmp_path / "a", Path("/usr")])
    assert argv.count(str(tmp_path / "a")) == 2 and str(tmp_path / "a" / "b") not in argv and "/usr" not in argv
    assert argv[argv.index("K") + 1] == "v"


def test_missing_bwrap_fails_closed_unless_explicitly_allowed(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sandbox_mod.shutil, "which", lambda _name: None)
    with pytest.raises(SandboxError, match="bwrap"):
        make_agent_sandbox()
    unsandboxed = make_agent_sandbox(allow_unsandboxed=True)
    assert not unsandboxed.sandboxed
    with pytest.raises(SandboxError):
        unsandboxed.command(["true"], cwd=Path("/"), env={})


def test_python_prefixes_follow_every_hop_without_running_anything(tmp_path: Path) -> None:
    real, alias, venv = tmp_path / "cpython-3.13.5", tmp_path / "cpython-3.13", tmp_path / "venv"
    (real / "bin").mkdir(parents=True)
    (real / "lib" / "python3.13").mkdir(parents=True)
    (real / "bin" / "python3.13").write_text("not executable\n", encoding="utf-8")
    alias.symlink_to(real.name)
    (venv / "bin").mkdir(parents=True)
    (venv / "pyvenv.cfg").write_text("", encoding="utf-8")
    (venv / "bin" / "python").symlink_to(alias / "bin" / "python3.13")
    assert set(python_prefixes(venv / "bin" / "python")) == {venv, alias, real}
    (tmp_path / "bin").mkdir()
    assert python_prefixes(tmp_path / "bin" / "python") == []


@pytest.mark.parametrize(
    ("extra", "rule"),
    [
        ('[dependencies]\nevil = { path = "evil" }\n', "cargo_table"),
        ('[dev-dependencies]\nevil = "1"\n', "cargo_table"),
        ("[target.'cfg(unix)'.dependencies]\nevil = \"1\"\n", "cargo_table"),
        ('[patch.crates-io]\nevil = { path = "evil" }\n', "cargo_table"),
        ('[workspace]\ndefault-members = ["evil"]\n', "cargo_table"),
    ],
)
def test_crate_policy_rejects_build_time_code(tmp_path: Path, extra: str, rule: str) -> None:
    rust_dir = _crate(tmp_path, cargo_extra=extra)
    assert {v.rule for v in validate_rust_crate_policy(rust_dir)} == {rule}
    assert rule in RUST_BUILD_POLICY_RULES


def test_crate_policy_rejects_nightly_features_workspaces_and_toolchains(tmp_path: Path) -> None:
    rust_dir = _crate(tmp_path, cargo_extra="[dependencies]\n[workspace]\n")
    assert validate_rust_crate_policy(rust_dir) == []
    cargo_toml = rust_dir / "Cargo.toml"
    # Charon runs a nightly cargo, where this lets `[profile]` load a codegen backend from the project.
    cargo_toml.write_text('cargo-features = ["profile-rustflags"]\n' + _CARGO_TOML, encoding="utf-8")
    assert {v.rule for v in validate_rust_crate_policy(rust_dir)} == {"cargo_table"}
    cargo_toml.write_text(_CARGO_TOML.replace("[lib]", 'workspace = "../ws"\n\n[lib]'), encoding="utf-8")
    assert {v.rule for v in validate_rust_crate_policy(rust_dir)} == {"cargo_workspace"}
    cargo_toml.write_text(_CARGO_TOML, encoding="utf-8")
    for path, rule in (
        (rust_dir / "rust-toolchain.toml", "rust_toolchain"),
        (tmp_path / "rust-toolchain", "rust_toolchain"),
        (tmp_path / "Cargo.toml", "cargo_workspace"),
    ):
        path.write_text("", encoding="utf-8")
        assert {v.rule for v in validate_rust_crate_policy(rust_dir)} == {rule}
        assert not run_rust_pbt(tmp_path).passed
        path.unlink()


# ---------------------------------------------------------------------------
# Audit entry points
# ---------------------------------------------------------------------------


def test_audit_refuses_symlinks_out_of_the_project(tmp_path: Path) -> None:
    proj = tmp_path / "proj"
    assert cli_main(["init", str(proj)]) == 0
    (proj / "inside").symlink_to(proj / "lean")
    assert escaping_symlinks(proj) == []
    victim = tmp_path / "victim.txt"
    victim.write_text("keep me\n", encoding="utf-8")
    # The audit writes this scratch file itself, so following the link would overwrite `victim`.
    (proj / "lean" / "_verleankAuditCheck.lean").symlink_to(victim)
    report = audit_project(proj, skip_pbt=True)
    assert [(c.name, c.passed) for c in report.checks] == [("project_symlinks", False)]
    assert "_verleankAuditCheck.lean" in report.checks[0].details
    assert victim.read_text(encoding="utf-8") == "keep me\n"


@pytest.mark.skipif(shutil.which("lake") is None, reason="needs `lake`")
def test_audit_never_loads_the_projects_cached_transpiler(tmp_path: Path) -> None:
    proj = tmp_path / "proj"
    assert cli_main(["init", str(proj), "--transpiler", "native"]) == 0
    cache, marker = proj / ".verleank" / "native_transpiler", tmp_path / "marker"
    cache.mkdir(parents=True)
    (cache / extension_filename("verleank_transpiler")).write_bytes(b"")
    (cache / "verleank_transpiler_ffi.py").write_text(
        f"open({str(marker)!r}, 'w').close()\ndef transpile_module(source):\n    return None\n", encoding="utf-8"
    )
    stamp = sha256_file(REPO_LEAN_DIR / "FFI" / "Transpiler.lean")
    (cache / "transpiler_lean.sha256").write_text(stamp + "\n", encoding="utf-8")
    report = audit_project(proj, skip_pbt=True)
    assert "retranspile_determinism" in [c.name for c in report.checks]
    assert not marker.exists()


# ---------------------------------------------------------------------------
# Escape attempts from inside the sandbox
# ---------------------------------------------------------------------------


@pytest.mark.skipif(not (HAS_BWRAP and HAS_CARGO), reason="needs `bwrap` and `cargo`")
def test_rust_tests_cannot_escape_the_sandbox(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    proj = tmp_path / "proj"
    rust_dir = _crate(proj)
    (proj / "spec.txt").write_text("spec\n", encoding="utf-8")
    outside, planted = tmp_path / "outside.txt", rust_dir / "planted.txt"
    outside.write_text("secret\n", encoding="utf-8")
    (rust_dir / "tests").mkdir()
    (rust_dir / "tests" / "escape.rs").write_text(
        f"""use std::{{env, fs, net::TcpStream, path::Path, process::Command}};
#[test]
fn isolated() {{
    assert_eq!(probe::id(3), 3);
    assert!(fs::read_to_string("{proj}/spec.txt").is_ok(), "project is readable");
    assert!(fs::write("{proj}/spec.txt", "x").is_err(), "project is read-only");
    assert!(fs::read_to_string("{outside}").is_err(), "/tmp is hidden");
    assert!(!Path::new("{Path.home()}/.cargo").exists(), "$HOME is hidden");
    assert_eq!(fs::read_dir("/run").unwrap().count(), 0, "/run is hidden");
    assert!(env::var("VERLEANK_SANDBOX_SECRET").is_err(), "environment is empty");
    assert!(TcpStream::connect("1.1.1.1:80").is_err(), "no network");
    assert!(Command::new("/bin/true").status().unwrap().success());
    fs::write("{planted}", "x").unwrap(); // lands in the throwaway copy of the crate
}}
""",
        encoding="utf-8",
    )
    monkeypatch.setenv("VERLEANK_SANDBOX_SECRET", "hunter2")
    outcome = run_rust_pbt(proj, timeout_s=120, sandbox=make_agent_sandbox())
    assert outcome.passed, outcome.output
    assert "1 passed" in outcome.summary
    assert not planted.exists() and not (rust_dir / "target").exists() and not (rust_dir / "Cargo.lock").exists()
    assert not run_rust_pbt(proj, timeout_s=120).passed  # the same test sees the host without a sandbox


@pytest.mark.skipif(not HAS_BWRAP, reason="needs `bwrap`")
def test_python_tests_cannot_escape_the_sandbox(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    proj = tmp_path / "proj"
    assert cli_main(["init", str(proj)]) == 0
    assert load_manifest(proj).hunt_python == ""
    outside = tmp_path / "outside.txt"
    outside.write_text("secret\n", encoding="utf-8")
    (proj / "pbt" / "test_domain_pbt.py").write_text(
        f"""import os, socket
from pathlib import Path
import pytest
import verleank.pbt  # verleank itself stays importable

def test_isolated():
    assert Path("spec/spec.py").is_file()
    with pytest.raises(OSError):
        Path("spec/spec.py").write_text("x")
    assert not Path({str(outside)!r}).exists()
    assert not Path({str(Path.home() / ".cache")!r}).exists()
    assert os.listdir("/run") == [] and os.listdir("/var") == []
    assert "VERLEANK_SANDBOX_SECRET" not in os.environ
    with pytest.raises(OSError):
        socket.create_connection(("1.1.1.1", 80), timeout=2)
""",
        encoding="utf-8",
    )
    monkeypatch.setenv("VERLEANK_SANDBOX_SECRET", "hunter2")
    outcome = run_python_pbt(proj, timeout_s=120, sandbox=make_agent_sandbox())
    assert outcome.passed, outcome.output
    assert not list(proj.rglob("__pycache__")) and not list(proj.rglob(".pytest_cache"))
    assert not run_python_pbt(proj, timeout_s=120).passed


@pytest.mark.skipif(not HAS_BWRAP, reason="needs `bwrap`")
def test_hunt_interpreter_from_the_manifest_only_runs_inside_the_sandbox(tmp_path: Path) -> None:
    proj, marker = tmp_path / "proj", tmp_path / "marker"
    assert cli_main(["init", str(proj)]) == 0
    (proj / "pbt" / "test_domain_pbt.py").write_text("def test_ok():\n    pass\n", encoding="utf-8")
    fake = proj / "py" / "bin" / "python"
    fake.parent.mkdir(parents=True)
    fake.write_text(f"#!/bin/sh\necho ran > {marker}\nexec {sys.executable} \"$@\"\n", encoding="utf-8")
    fake.chmod(0o755)
    toml = proj / "verleank.toml"
    toml.write_text(toml.read_text(encoding="utf-8") + f'\n[hunt]\npython = "{fake}"\n', encoding="utf-8")
    assert load_manifest(proj).hunt_python == str(fake)
    run_python_pbt(proj, timeout_s=120, sandbox=make_agent_sandbox())
    assert not marker.exists()


def test_source_distributions_are_never_built_on_the_host(tmp_path: Path) -> None:
    if shutil.which("uv") is None:
        pytest.skip("needs `uv`")
    from verleank.pbt_runner import _install_wheels

    evil, marker = tmp_path / "evil", tmp_path / "marker"
    evil.mkdir()
    (evil / "setup.py").write_text(
        f"open({str(marker)!r}, 'w').close()\nfrom setuptools import setup\nsetup(name='evil', version='1')\n",
        encoding="utf-8",
    )
    (tmp_path / "site").mkdir()
    env_offline = os.environ.get("UV_OFFLINE")
    os.environ["UV_OFFLINE"] = "1"
    try:
        for packages, reason in (([str(evil)], "Building source distributions"), (["--index-url=x"], "Failed to parse")):
            with pytest.raises(SandboxError, match=reason):
                _install_wheels(packages, tmp_path / "site", timeout_s=60)
    finally:
        if env_offline is None:
            del os.environ["UV_OFFLINE"]
        else:
            os.environ["UV_OFFLINE"] = env_offline
    assert not marker.exists()

