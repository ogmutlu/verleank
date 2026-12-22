"""The `bwrap` sandbox that `verleank audit` runs agent Lean code in (`cli/verleank/lean_sandbox.py`)."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

import verleank.lean_sandbox as lean_sandbox
from verleank.audit import lean_sandbox_check
from verleank.lean_sandbox import LeanRunner, LeanSandboxError, make_lean_runner

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN_FILE = REPO_ROOT / "core" / "lean" / "lean-toolchain"
HAS_TOOLS = all(shutil.which(t) is not None for t in ("bwrap", "lake", "lean"))


def _workspace(root: Path) -> Path:
    ws = root / "ws"
    (ws / ".lake" / "packages").mkdir(parents=True)
    (ws / "lakefile.toml").write_text('name = "probe"\nversion = "0.1.0"\n', encoding="utf-8")
    shutil.copy2(TOOLCHAIN_FILE, ws / "lean-toolchain")
    return ws


def test_command_isolates_everything_but_the_workspace_lake_dir(tmp_path: Path) -> None:
    ws = _workspace(tmp_path)
    runner = LeanRunner(prefix=Path("/opt/lean"), bwrap="/usr/bin/bwrap")
    argv = runner.command(["lake", "build"], cwd=ws)
    joined = " ".join(argv)
    for flag in ("--unshare-all", "--clearenv", "--die-with-parent", "--new-session"):
        assert flag in argv
    assert f"--tmpfs {Path.home().resolve()}" in joined
    for hidden in ("/tmp", "/run", "/var"):
        assert f"--tmpfs {hidden}" in joined
    ws_r = ws.resolve()
    assert f"--ro-bind {ws_r} {ws_r}" in joined
    assert f"--bind {ws_r / '.lake'} {ws_r / '.lake'}" in joined
    assert f"--bind {ws_r} {ws_r} " not in joined + " "
    # Dependency builds stay read-only unless explicitly building trusted packages.
    assert f"--ro-bind {ws_r / '.lake' / 'packages'}" in joined
    deps = runner.command(["lake", "build", "@verleank"], cwd=ws, writable_packages=True)
    assert f"--ro-bind {ws_r / '.lake' / 'packages'}" not in " ".join(deps)
    assert argv[-2:] == ["/opt/lean/bin/lake", "build"]
    with pytest.raises(ValueError):
        runner.command(["sh", "-c", "true"], cwd=ws)


def test_missing_bwrap_fails_closed_unless_explicitly_allowed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    ws = _workspace(tmp_path)
    monkeypatch.setattr(lean_sandbox, "_toolchain_prefix", lambda _d, timeout_s: Path("/opt/lean"))
    real_which = shutil.which
    monkeypatch.setattr(lean_sandbox.shutil, "which", lambda n: None if n == "bwrap" else real_which(n))
    with pytest.raises(LeanSandboxError):
        make_lean_runner(ws)
    runner = make_lean_runner(ws, allow_unsandboxed=True)
    assert not runner.sandboxed
    check = lean_sandbox_check(runner)
    assert check.skipped and "TAINTED" in check.summary


def test_foreign_toolchain_and_dependencies_are_refused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    ws = _workspace(tmp_path)

    def _never(*_args: object, **_kwargs: object) -> Path:
        raise AssertionError("`lean` must not start before the toolchain pin is checked")

    # elan would download and run this release while resolving the toolchain, outside any sandbox.
    monkeypatch.setattr(lean_sandbox, "_toolchain_prefix", _never)
    (ws / "lean-toolchain").write_text("attacker/lean4:v4.36.0\n", encoding="utf-8")
    with pytest.raises(LeanSandboxError, match="attacker/lean4"):
        make_lean_runner(ws, allow_unsandboxed=True)

    # A `path` dependency is only exposed if it is a Lake package.
    (tmp_path / "secrets").mkdir()
    (tmp_path / "pkg").mkdir()
    (tmp_path / "pkg" / "lakefile.toml").write_text('name = "pkg"\n', encoding="utf-8")
    (ws / "lakefile.toml").write_text(
        'name = "probe"\n[[require]]\nname = "a"\npath = "../secrets"\n[[require]]\nname = "b"\npath = "../pkg"\n',
        encoding="utf-8",
    )
    joined = " ".join(LeanRunner(prefix=Path("/opt/lean"), bwrap="/usr/bin/bwrap").command(["lake"], cwd=ws))
    assert str(tmp_path / "pkg") in joined and str(tmp_path / "secrets") not in joined


@pytest.mark.skipif(not HAS_TOOLS, reason="needs `bwrap`, `lake` and `lean`")
def test_agent_lean_code_cannot_escape_the_sandbox(tmp_path: Path) -> None:
    ws = _workspace(tmp_path)
    secret_dir = Path.home() / ".verleank_sandbox_probe"
    outside = tmp_path / "outside.txt"
    (ws / "Evil.lean").write_text(
        f'''
def attempt (label : String) (act : IO String) : IO Unit := do
  try
    let r ← act
    IO.println s!"{{label}}=ALLOWED:{{r}}"
  catch _ =>
    IO.println s!"{{label}}=BLOCKED"

#eval attempt "home" (IO.FS.readFile "{Path.home() / ".bashrc"}")
#eval attempt "outside" (do IO.FS.writeFile "{outside}" "x"; pure "")
#eval attempt "homewrite" (do IO.FS.createDirAll "{secret_dir}"; pure "")
#eval attempt "root" (do IO.FS.writeFile "lakefile.lean" "x"; pure "")
#eval attempt "lake" (do IO.FS.writeFile ".lake/ok.txt" "x"; pure "")
#eval attempt "env" (do pure s!"{{(← IO.getEnv "VERLEANK_SANDBOX_SECRET")}}")
#eval attempt "run" (do pure s!"{{(← System.FilePath.readDir "/run").size + (← System.FilePath.readDir "/var").size}}")
#eval attempt "net" (do
  let o ← IO.Process.output {{cmd := "/bin/sh", args := #["-c", "exec 3<>/dev/tcp/1.1.1.1/80 && echo up"]}}
  if o.exitCode == 0 then pure "up" else throw (IO.userError "down"))
''',
        encoding="utf-8",
    )
    env = dict(os.environ, VERLEANK_SANDBOX_SECRET="hunter2")
    runner = make_lean_runner(ws)
    argv = runner.command(["lake", "env", "lean", "Evil.lean"], cwd=ws)
    assert runner._ensure_manifest(ws, timeout_s=120) is None
    proc = subprocess.run(argv, cwd=ws, env=env, capture_output=True, text=True, timeout=300, check=False)
    lines = dict(ln.split("=", 1) for ln in proc.stdout.splitlines() if "=" in ln)
    assert lines.get("home") == "BLOCKED", proc.stdout + proc.stderr
    # Writes elsewhere land in the sandbox's private tmpfs (`/tmp`, `$HOME`) and vanish: checked on the host below.
    assert "outside" in lines and "homewrite" in lines
    assert lines.get("root") == "BLOCKED"
    assert lines.get("net") == "BLOCKED"
    # The session bus and `systemd` sockets live in `/run`; either would start programs on the host.
    assert lines.get("run") == "ALLOWED:0"
    assert lines.get("env") == "ALLOWED:none"
    assert lines.get("lake") == "ALLOWED:"
    assert not outside.exists()
    assert not (ws / "lakefile.lean").exists()
    assert not secret_dir.exists()
