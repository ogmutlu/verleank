"""Run `lake` / `lean` on agent-written Lean code inside a `bwrap` sandbox.

Elaborating `Proof.lean` / `Impl.lean` executes code the agent wrote (macros, `#eval`, `run_cmd`,
initializers of imported modules), and `lake test` executes the compiled implementation. The
source-escape scanner bans the obvious commands, but it is a text scan. `verleank audit` therefore
runs every such step under the shared policy of `sandbox.py`, with the Lean toolchain, the workspace
and its `path` dependencies re-exposed read-only. Only `<workspace>/.lake` is writable, and
`<workspace>/.lake/packages` is re-mounted read-only so shared (possibly hard-linked) dependency
builds cannot be modified.

`lake comparator` sandboxes its own build and export steps and is not wrapped again.
"""

from __future__ import annotations

import json
import shutil
import subprocess
import tomllib
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path

from verleank.sandbox import SandboxError, isolation_args

CORE_LEAN_TOOLCHAIN = Path(__file__).resolve().parents[2] / "core" / "lean" / "lean-toolchain"


class LeanSandboxError(SandboxError):
    """The sandbox cannot be set up on this machine (no `bwrap`, no user namespaces, no toolchain)."""


def _check_toolchain_pin(lean_dir: Path) -> None:
    """Require the workspace to name verleank's own Lean toolchain.

    `lean` / `lake` on PATH are usually elan shims, which download and run whatever release (of any
    GitHub repository) the workspace's `lean-toolchain` names, before any sandbox exists.
    """
    expected = CORE_LEAN_TOOLCHAIN.read_text(encoding="utf-8").strip()
    pin = lean_dir / "lean-toolchain"
    actual = pin.read_text(encoding="utf-8").strip() if pin.is_file() else "(missing)"
    if actual != expected:
        raise LeanSandboxError(f"{pin} names `{actual}`, but verleank only runs `{expected}`.")


def _toolchain_prefix(lean_dir: Path, *, timeout_s: float) -> Path:
    lean = shutil.which("lean")
    if lean is None:
        raise LeanSandboxError("`lean` executable not found on PATH.")
    proc = subprocess.run(
        [lean, "--print-prefix"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    prefix = Path(proc.stdout.strip()) if proc.returncode == 0 else None
    if prefix is None or not (prefix / "bin" / "lake").exists():
        raise LeanSandboxError(
            f"Could not resolve the Lean toolchain for {lean_dir}: {(proc.stdout + proc.stderr).strip()}"
        )
    return prefix.resolve()


def is_lake_package(path: Path) -> bool:
    return any((path / name).is_file() for name in ("lakefile.toml", "lakefile.lean"))


def _path_dependencies(workspace: Path) -> list[Path]:
    """Directories of `path` dependencies named by the workspace's lakefile and Lake manifest.

    Both files are agent-writable, so only directories that really are Lake packages count.
    """
    found: list[Path] = []
    lakefile = workspace / "lakefile.toml"
    if lakefile.exists():
        cfg = tomllib.loads(lakefile.read_text(encoding="utf-8"))
        for req in cfg.get("require", []):
            if isinstance(req, dict) and isinstance(req.get("path"), str):
                found.append(workspace / req["path"])
    manifest = workspace / "lake-manifest.json"
    if manifest.exists():
        data = json.loads(manifest.read_text(encoding="utf-8"))
        for pkg in data.get("packages", []):
            if isinstance(pkg, dict) and pkg.get("type") == "path" and isinstance(pkg.get("dir"), str):
                found.append(workspace / pkg["dir"])
    out: list[Path] = []
    for p in found:
        rp = p.resolve()
        if is_lake_package(rp) and rp not in out:
            out.append(rp)
    return out


@dataclass(frozen=True)
class LeanRunner:
    """Runs `lake` / `lean` commands for the audit, sandboxed unless explicitly allowed otherwise."""

    prefix: Path
    bwrap: str | None
    extra_read_only: tuple[Path, ...] = field(default=())

    @property
    def sandboxed(self) -> bool:
        return self.bwrap is not None

    def command(
        self,
        args: Sequence[str],
        *,
        cwd: Path,
        writable_root: bool = False,
        writable_packages: bool = False,
    ) -> list[str]:
        """The argv for `args` (`["lake", ...]` or `["lean", ...]`) run in workspace `cwd`.

        `writable_root` is only used by `_ensure_manifest`, and `writable_packages` only by
        `build_dependencies`; neither elaborates project (agent) Lean code.
        """
        tool, *rest = args
        if tool not in {"lake", "lean"}:
            raise ValueError(f"LeanRunner only runs `lake` / `lean`, not {tool!r}.")
        exe = str(self.prefix / "bin" / tool)
        if self.bwrap is None:
            return [exe, *rest]
        ws = cwd.resolve()
        argv = isolation_args(
            self.bwrap,
            env={"PATH": f"{self.prefix / 'bin'}:/usr/bin:/bin"},
            read_only=[self.prefix, ws, *_path_dependencies(ws), *self.extra_read_only],
        )
        lake_dir = ws / ".lake"
        lake_dir.mkdir(parents=True, exist_ok=True)
        writable = ws if writable_root else lake_dir
        argv += ["--bind", str(writable), str(writable)]
        packages = lake_dir / "packages"
        # A symlink here was planted by an earlier step: mounting it would expose its host target.
        if packages.is_dir() and not packages.is_symlink() and not writable_packages:
            argv += ["--ro-bind", str(packages), str(packages)]
        argv += ["--chdir", str(ws), "--", exe, *rest]
        return argv

    def _ensure_manifest(self, cwd: Path, *, timeout_s: float) -> subprocess.CompletedProcess[str] | None:
        """Create a missing `lake-manifest.json` in a step that elaborates no project Lean code.

        Loading the workspace is the only thing Lake needs the workspace root writable for. With a
        TOML lakefile that step runs no project code, so it is done separately (still sandboxed) and
        every later step sees a read-only root. A `lakefile.lean` is agent-controllable code, so a
        workspace that has one must already ship its manifest.
        """
        if self.bwrap is None or (cwd / "lake-manifest.json").exists():
            return None
        if (cwd / "lakefile.lean").exists():
            return subprocess.CompletedProcess(
                args=[], returncode=1, stdout="",
                stderr=f"{cwd}: `lakefile.lean` without `lake-manifest.json`; refusing to resolve it in the sandbox.",
            )
        proc = subprocess.run(
            self.command(["lake", "env", "true"], cwd=cwd, writable_root=True),
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        return None if (cwd / "lake-manifest.json").exists() else proc

    def build_dependencies(
        self, packages: Sequence[str], *, cwd: Path, timeout_s: float
    ) -> subprocess.CompletedProcess[str]:
        """Build trusted dependency packages (`lake build @pkg ...`) with `.lake/packages` writable.

        Only for private copies of trusted packages (e.g. the audit stage's `verleank`): the agent's
        modules are not targets, so none of its code is elaborated in this step.
        """
        failed = self._ensure_manifest(cwd, timeout_s=timeout_s)
        if failed is not None:
            return failed
        return subprocess.run(
            self.command(["lake", "build", *(f"@{p}" for p in packages)], cwd=cwd, writable_packages=True),
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )

    def run(
        self, args: Sequence[str], *, cwd: Path, timeout_s: float
    ) -> subprocess.CompletedProcess[str]:
        if args and args[0] == "lake":
            failed = self._ensure_manifest(cwd, timeout_s=timeout_s)
            if failed is not None:
                return failed
        return subprocess.run(
            self.command(args, cwd=cwd),
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )


def make_lean_runner(
    lean_dir: Path,
    *,
    allow_unsandboxed: bool = False,
    extra_read_only: Sequence[Path] = (),
    timeout_s: float = 60.0,
) -> LeanRunner:
    """A runner for `lean_dir`'s toolchain, verified to work inside `bwrap`.

    Raises `LeanSandboxError` when the sandbox is unavailable, unless `allow_unsandboxed`, in which
    case an unsandboxed runner is returned (callers must report the result as tainted).
    """
    _check_toolchain_pin(lean_dir)
    prefix = _toolchain_prefix(lean_dir, timeout_s=timeout_s)
    extra = tuple(p.resolve() for p in extra_read_only)
    bwrap = shutil.which("bwrap")
    if bwrap is None:
        if allow_unsandboxed:
            return LeanRunner(prefix=prefix, bwrap=None, extra_read_only=extra)
        raise LeanSandboxError("`bwrap` (bubblewrap) not found on PATH.")
    runner = LeanRunner(prefix=prefix, bwrap=bwrap, extra_read_only=extra)
    probe = runner.run(["lean", "--version"], cwd=lean_dir, timeout_s=timeout_s)
    if probe.returncode != 0:
        if allow_unsandboxed:
            return LeanRunner(prefix=prefix, bwrap=None, extra_read_only=extra)
        raise LeanSandboxError(
            "`bwrap` cannot start a sandbox on this machine (user namespaces disabled?):\n"
            + (probe.stdout + probe.stderr).strip()
        )
    return runner
