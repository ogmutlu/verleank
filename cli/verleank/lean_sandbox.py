"""Run `lake` / `lean` on agent-written Lean code inside a `bwrap` sandbox.

Elaborating `Proof.lean` / `Impl.lean` executes code the agent wrote (macros, `#eval`, `run_cmd`,
initializers of imported modules), and `lake test` executes the compiled implementation. The
source-escape scanner bans the obvious commands, but it is a text scan. `verleank audit` therefore
runs every such step in a sandbox that:

* has no network and fresh IPC / PID / UTS / cgroup namespaces (`--unshare-all`);
* sees the host filesystem read-only, with `$HOME` and `/tmp` replaced by empty tmpfs mounts, so
  credentials and other projects are invisible and nothing outside the workspace can be modified;
* re-exposes, read-only, only the Lean toolchain, the workspace sources and its `path` dependencies;
* can write **only** `<workspace>/.lake`, with `<workspace>/.lake/packages` re-mounted read-only so
  shared (possibly hard-linked) dependency builds cannot be modified;
* starts from an empty environment (`--clearenv`), so tokens in environment variables never leak in.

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


class LeanSandboxError(RuntimeError):
    """The sandbox cannot be set up on this machine (no `bwrap`, no user namespaces, no toolchain)."""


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


def _path_dependencies(workspace: Path) -> list[Path]:
    """Directories of `path` dependencies named by the workspace's lakefile and Lake manifest."""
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
        if rp.is_dir() and rp not in out:
            out.append(rp)
    return out


def _is_within(path: Path, root: Path) -> bool:
    return path == root or root in path.parents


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
        home = Path.home().resolve()
        argv = [
            self.bwrap,
            "--die-with-parent",
            "--new-session",
            "--unshare-all",
            "--clearenv",
            "--setenv", "PATH", f"{self.prefix / 'bin'}:/usr/bin:/bin",
            "--setenv", "HOME", "/tmp/home",
            "--setenv", "LANG", "C.UTF-8",
            "--ro-bind", "/", "/",
            "--dev", "/dev",
            "--proc", "/proc",
        ]
        # Hide the user's home and the shared /tmp; everything needed is re-exposed below.
        if home != Path("/") and home.is_dir():
            argv += ["--tmpfs", str(home)]
        argv += ["--tmpfs", "/tmp", "--dir", "/tmp/home"]
        read_only: list[Path] = [self.prefix, ws, *_path_dependencies(ws), *self.extra_read_only]
        seen: list[Path] = []
        for p in sorted({p.resolve() for p in read_only}, key=lambda q: len(q.parts)):
            if not p.exists() or any(_is_within(p, s) for s in seen):
                continue
            seen.append(p)
            argv += ["--ro-bind", str(p), str(p)]
        lake_dir = ws / ".lake"
        lake_dir.mkdir(parents=True, exist_ok=True)
        writable = ws if writable_root else lake_dir
        argv += ["--bind", str(writable), str(writable)]
        packages = lake_dir / "packages"
        if packages.is_dir() and not writable_packages:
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
