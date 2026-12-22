"""The `bwrap` policy `verleank audit` runs agent-written code under (Lean, Rust and Python).

Everything the audit elaborates, compiles or executes from a project is untrusted. Each such step
runs in a sandbox that:

* has no network and fresh IPC / PID / UTS / cgroup namespaces (`--unshare-all`);
* sees the host filesystem read-only, with `$HOME`, `/tmp`, `/run` and `/var` replaced by empty tmpfs
  mounts, so credentials, other projects and the sockets of host services (the session bus and the
  user's `systemd`, either of which starts programs *outside* the sandbox) are out of reach;
* re-exposes, read-only, only the toolchain and the project files that step needs;
* starts from an empty environment (`--clearenv`), so tokens in environment variables never leak in.

`LeanRunner` (`lean_sandbox.py`) applies the policy to `lake` / `lean`; `AgentSandbox` applies it to
`cargo`, Charon and the Python property tests.
"""

from __future__ import annotations

import contextlib
import os
import shutil
import subprocess
import tempfile
from collections.abc import Generator, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

SANDBOX_HOME = "/tmp/home"
_SYSTEM_PATH = "/usr/bin:/bin"


class SandboxError(RuntimeError):
    """The sandbox cannot be set up, or the project asks it to expose something it must not."""


def is_within(path: Path, root: Path) -> bool:
    return path == root or root in path.parents


def _hidden_roots() -> list[Path]:
    """Host directories replaced by an empty tmpfs."""
    home = Path.home().resolve()
    roots = [home] if home != Path("/") and home.is_dir() else []
    return [*roots, *(p for p in (Path("/tmp"), Path("/run"), Path("/var")) if p.is_dir())]


def isolation_args(bwrap: str, *, env: Mapping[str, str], read_only: Sequence[Path]) -> list[str]:
    """The `bwrap` options shared by every sandboxed step.

    `read_only` paths are re-exposed on top of the hidden directories, at the path given. Callers
    append their own writable `--bind`s, `--chdir` and the command.
    """
    argv = [bwrap, "--die-with-parent", "--new-session", "--unshare-all", "--clearenv"]
    for key, value in {"HOME": SANDBOX_HOME, "LANG": "C.UTF-8", **env}.items():
        argv += ["--setenv", key, value]
    argv += ["--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc"]
    hidden = _hidden_roots()
    for root in hidden:
        argv += ["--tmpfs", str(root)]
    argv += ["--dir", SANDBOX_HOME]
    seen: list[Path] = []
    for p in sorted({Path(os.path.abspath(q)) for q in read_only}, key=lambda q: (len(q.parts), str(q))):
        if not p.exists() or any(is_within(p, s) for s in seen):
            continue
        real = p.resolve()
        if any(is_within(root, real) or is_within(root, p) for root in hidden):
            raise SandboxError(f"Refusing to expose `{p}` inside the sandbox: it contains a hidden directory.")
        for shown in (p, real):
            if any(is_within(shown, root) for root in hidden):
                seen.append(shown)
                argv += ["--ro-bind", str(shown), str(shown)]
                break
    return argv


def escaping_symlinks(project_dir: Path) -> list[str]:
    """Symlinks in the project that lead outside it.

    The audit itself reads, writes and bind-mounts project paths on the host, so such a link would
    redirect it to files the agent was never given. A project-local `.venv` is skipped: the audit
    never touches it on the host.
    """
    root = project_dir.resolve()
    found: list[str] = []
    for dirpath, dirnames, filenames in os.walk(root):
        for name in [*dirnames, *filenames]:
            p = Path(dirpath) / name
            if p.is_symlink() and not is_within(Path(os.path.realpath(p)), root):
                found.append(f"{p.relative_to(root).as_posix()} -> {os.readlink(p)}")
        dirnames[:] = [d for d in dirnames if d != ".venv"]
    return sorted(found)


def python_prefixes(python: Path) -> list[Path]:
    """Installation prefixes behind an interpreter path, found without running the interpreter.

    Follows the symlink chain one hop at a time (a virtual environment, then possibly a
    version-alias directory, then the real installation).
    """
    out: list[Path] = []
    hop = Path(os.path.abspath(python))
    for _ in range(16):
        prefix = hop.parent.parent
        if (prefix / "pyvenv.cfg").exists() or any((prefix / "lib").glob("python3*")):
            out.append(prefix)
        if not hop.is_symlink():
            break
        hop = Path(os.path.abspath(hop.parent / os.readlink(hop)))
    return [*out, *(p.resolve() for p in out)]


@contextlib.contextmanager
def _private_crate(rust_dir: Path) -> Generator[Path, None, None]:
    """A throwaway copy of `rust/` without `target/`, so no cached build output is ever trusted."""
    with tempfile.TemporaryDirectory(prefix="verleank_crate_") as tmp:
        copy = Path(tmp) / "rust"
        shutil.copytree(
            rust_dir,
            copy,
            symlinks=True,
            ignore=lambda d, _names: {"target"} if Path(d) == rust_dir else set(),
        )
        yield copy


@dataclass(frozen=True)
class AgentSandbox:
    """Runs cargo, Charon and Python on agent code. `bwrap is None` means `--allow-unsandboxed`."""

    bwrap: str | None

    @property
    def sandboxed(self) -> bool:
        return self.bwrap is not None

    def command(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        env: Mapping[str, str],
        read_only: Sequence[Path] = (),
        writable: Sequence[tuple[Path, Path]] = (),
    ) -> list[str]:
        """`argv` under the shared policy; `writable` lists `(host path, path inside)` binds."""
        if self.bwrap is None:
            raise SandboxError("No sandbox available (`--allow-unsandboxed`).")
        out = isolation_args(self.bwrap, env=env, read_only=read_only)
        for src, dst in writable:
            out += ["--bind", str(src), str(dst)]
        return [*out, "--chdir", str(cwd), "--", *argv]

    def run(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        env: Mapping[str, str],
        read_only: Sequence[Path] = (),
        writable: Sequence[tuple[Path, Path]] = (),
        timeout_s: float,
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            self.command(argv, cwd=cwd, env=env, read_only=read_only, writable=writable),
            capture_output=True,
            text=True,
            errors="replace",
            timeout=timeout_s,
            check=False,
        )

    def run_cargo(
        self, args: Sequence[str], *, rust_dir: Path, rustflags: str, timeout_s: float
    ) -> subprocess.CompletedProcess[str]:
        """`cargo <args>` on a private copy of the crate, mounted at the crate's own path.

        The caller must have applied `validate_rust_crate_policy`: it rejects the toolchain files
        `rustc --print sysroot` would otherwise follow.
        """
        rustc = shutil.which("rustc")
        if rustc is None:
            raise SandboxError("`rustc` not found on PATH.")
        # Run the toolchain's own `cargo`: the rustup shim on PATH needs files hidden in the sandbox.
        proc = subprocess.run(
            [rustc, "--print", "sysroot"], cwd=rust_dir, capture_output=True, text=True, timeout=60, check=False
        )
        sysroot = Path(proc.stdout.strip() or "/nonexistent")
        cargo = sysroot / "bin" / "cargo"
        if proc.returncode != 0 or not cargo.exists():
            raise SandboxError(f"No `cargo` in the Rust toolchain at `{sysroot}`: {proc.stderr.strip()}")
        with _private_crate(rust_dir) as crate:
            return self.run(
                [str(cargo), *args, "--manifest-path", str(rust_dir / "Cargo.toml")],
                cwd=rust_dir,
                env={
                    "PATH": f"{sysroot / 'bin'}:{_SYSTEM_PATH}",
                    "CARGO_HOME": "/tmp/cargo",
                    "CARGO_NET_OFFLINE": "true",
                    "RUSTFLAGS": rustflags,
                },
                read_only=[sysroot, rust_dir.parent],
                writable=[(crate, rust_dir)],
                timeout_s=timeout_s,
            )

    def run_charon(
        self, charon_bin: Path, args: Sequence[str], *, rust_dir: Path, out_dir: Path, timeout_s: float
    ) -> subprocess.CompletedProcess[str]:
        """Charon on a private copy of the crate; only `out_dir` is written on the host."""
        host_home = Path.home()
        rustup = shutil.which("rustup")
        rustup_home = Path(os.environ.get("RUSTUP_HOME") or host_home / ".rustup")
        cache = Path(os.environ.get("CHARON_CACHE_DIR") or host_home / ".cache" / "charon")
        env = {
            "PATH": f"{Path(rustup).parent}:{_SYSTEM_PATH}" if rustup is not None else os.environ.get("PATH", _SYSTEM_PATH),
            "CARGO_HOME": "/tmp/cargo",
            "CARGO_NET_OFFLINE": "true",
            "RUSTUP_HOME": str(rustup_home),
            "CHARON_CACHE_DIR": str(cache) if cache.is_dir() else "/tmp/charon",
        }
        read_only = [charon_bin.parent, rustup_home, cache, rust_dir.parent]
        if rustup is not None:
            read_only.append(Path(rustup).parent)
        for var in ("CHARON_MIRI_SYSROOTS", "CHARON_TOOLCHAIN_IS_IN_PATH"):
            if var in os.environ:
                env[var] = os.environ[var]
        if "CHARON_MIRI_SYSROOTS" in env:
            read_only.append(Path(env["CHARON_MIRI_SYSROOTS"]))
        with _private_crate(rust_dir) as crate:
            return self.run(
                [str(charon_bin), *args],
                cwd=rust_dir,
                env=env,
                read_only=read_only,
                writable=[(crate, rust_dir), (out_dir, out_dir)],
                timeout_s=timeout_s,
            )

    def run_python(
        self,
        python: Path,
        args: Sequence[str],
        *,
        project_dir: Path,
        env: Mapping[str, str],
        read_only: Sequence[Path],
        timeout_s: float,
    ) -> subprocess.CompletedProcess[str]:
        """Python with the project, the interpreter's installation and `read_only` visible, all read-only."""
        return self.run(
            [str(python), *args],
            cwd=project_dir,
            env={
                "PATH": _SYSTEM_PATH,
                "PYTHONDONTWRITEBYTECODE": "1",
                "HYPOTHESIS_STORAGE_DIRECTORY": "/tmp/hypothesis",
                **env,
            },
            read_only=[*python_prefixes(python), project_dir, *read_only],
            timeout_s=timeout_s,
        )


def make_agent_sandbox(*, allow_unsandboxed: bool = False, timeout_s: float = 60.0) -> AgentSandbox:
    """An `AgentSandbox` whose `bwrap` has been verified to start.

    Raises `SandboxError` when it cannot, unless `allow_unsandboxed`, in which case callers run the
    code directly and must report the result as tainted.
    """
    bwrap = shutil.which("bwrap")
    problem = "`bwrap` (bubblewrap) not found on PATH."
    if bwrap is not None:
        sandbox = AgentSandbox(bwrap)
        probe = sandbox.run(["true"], cwd=Path("/"), env={"PATH": _SYSTEM_PATH}, timeout_s=timeout_s)
        if probe.returncode == 0:
            return sandbox
        problem = (
            "`bwrap` cannot start a sandbox on this machine (user namespaces disabled?):\n"
            + (probe.stdout + probe.stderr).strip()
        )
    if allow_unsandboxed:
        return AgentSandbox(None)
    raise SandboxError(problem)
