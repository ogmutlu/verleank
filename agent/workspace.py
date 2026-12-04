"""Isolated offline Lean 4.36.0 Lake workspace manager for untrusted agent synthesis.

Copies `SpecCore`, `PyCompat`, `lean-toolchain`, and the local `Plausible` package into a
self-contained workspace directory so that:
1. Main repository files under `lean/` are never modified or dirtied.
2. `lake build`, `task_pbt`, `task_bench`, and `bwrap`-sandboxed `lake comparator` all work
   100% offline with zero network fetches.
3. `TaskSpec.lean` (and `TaskChallenge.lean`) are locked read-only (`0o444`) and SHA-256 audited
   before and after every candidate verification.
"""

from __future__ import annotations

import json
import os
import shutil
import stat
import tempfile
from pathlib import Path

from agent.task import LEAN_DIR, OptimizationTask, sha256_text

_WORKSPACE_LAKEFILE = """name = "agent_ws"
version = "0.1.0"

[[require]]
name = "plausible"
path = "vendor/plausible"

[[lean_lib]]
name = "SpecCore"

[[lean_lib]]
name = "PyCompat"

[[lean_lib]]
name = "TaskSpec"

[[lean_lib]]
name = "TaskChallenge"

[[lean_lib]]
name = "TaskImpl"

[[lean_lib]]
name = "TaskProof"

[[lean_exe]]
name = "task_pbt"
root = "TaskPBT"

[[lean_exe]]
name = "task_bench"
root = "TaskBench"
"""


def _set_readonly(path: Path) -> None:
    path.chmod(stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)


def _set_writable(path: Path) -> None:
    if path.exists():
        path.chmod(stat.S_IRUSR | stat.S_IWUSR | stat.S_IRGRP | stat.S_IROTH)


def _force_remove_tree(root: Path) -> None:
    if not root.exists():
        return
    for dirpath, _dirnames, filenames in os.walk(root):
        dp = Path(dirpath)
        try:
            dp.chmod(stat.S_IRWXU)
        except OSError:
            pass
        for fname in filenames:
            fp = dp / fname
            try:
                fp.chmod(stat.S_IRUSR | stat.S_IWUSR)
            except OSError:
                pass
    shutil.rmtree(root, ignore_errors=True)


class TaskWorkspace:
    """Manages an isolated Lake project for verifying candidate `Impl.lean` / `Proof.lean`."""

    def __init__(
        self,
        root: Path,
        task: OptimizationTask,
        *,
        owns_root: bool = True,
        lean_root: Path = LEAN_DIR,
    ) -> None:
        self.root = root
        self.lean_root = lean_root
        self._owns_root = owns_root
        self.task = task
        self.spec_path = self.root / f"{task.spec_module}.lean"
        self.impl_path = self.root / f"{task.impl_module}.lean"
        self.proof_path = self.root / f"{task.proof_module}.lean"
        self.challenge_path = self.root / "TaskChallenge.lean"
        self.pbt_path = self.root / "TaskPBT.lean"
        self.bench_path = self.root / "TaskBench.lean"
        self.comparator_config_path = self.root / "comparator.json"
        self._locked_spec_sha256: str = task.spec_sha256
        self._locked_challenge_sha256: str | None = (
            sha256_text(task.challenge.challenge_lean) if task.challenge is not None else None
        )

    @classmethod
    def create(
        cls,
        task: OptimizationTask,
        *,
        work_dir: Path | None = None,
        lean_root: Path = LEAN_DIR,
    ) -> TaskWorkspace:
        """Create and populate a fresh isolated offline Lake workspace."""
        owns_root = work_dir is None
        root = (
            Path(tempfile.mkdtemp(prefix=f"antigravity_agent_{task.name}_"))
            if work_dir is None
            else work_dir
        )
        root.mkdir(parents=True, exist_ok=True)
        ws = cls(root, task, owns_root=owns_root, lean_root=lean_root)
        ws._populate_base_files()
        ws.stage_task(task)
        return ws

    def _populate_base_files(self) -> None:
        """Copy pinned toolchain, `SpecCore`, `PyCompat`, and offline `vendor/plausible`."""
        shutil.copy2(self.lean_root / "lean-toolchain", self.root / "lean-toolchain")
        shutil.copy2(self.lean_root / "SpecCore.lean", self.root / "SpecCore.lean")
        shutil.copy2(self.lean_root / "PyCompat.lean", self.root / "PyCompat.lean")

        for sub in ("SpecCore", "PyCompat"):
            dst = self.root / sub
            if dst.exists():
                shutil.rmtree(dst)
            shutil.copytree(self.lean_root / sub, dst)

        plausible_src = self.lean_root / ".lake" / "packages" / "plausible"
        plausible_dst = self.root / "vendor" / "plausible"
        if plausible_src.exists() and not plausible_dst.exists():
            plausible_dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(
                plausible_src,
                plausible_dst,
                ignore=shutil.ignore_patterns(".git", ".lake"),
            )

        (self.root / "lakefile.toml").write_text(_WORKSPACE_LAKEFILE, encoding="utf-8")

    def stage_task(self, task: OptimizationTask) -> None:
        """Stage a task's read-only `Spec.lean`, `Challenge.lean`, `PBT`, and `Bench` files.

        Supports reusing a warmed workspace across multiple tasks so `SpecCore`/`PyCompat`
        and `Plausible` `.olean` artifacts are built only once.
        """
        self.task = task
        self.spec_path = self.root / f"{task.spec_module}.lean"
        self.impl_path = self.root / f"{task.impl_module}.lean"
        self.proof_path = self.root / f"{task.proof_module}.lean"
        self._locked_spec_sha256 = task.spec_sha256

        _set_writable(self.spec_path)
        self.spec_path.write_text(task.spec_lean, encoding="utf-8")
        _set_readonly(self.spec_path)

        _set_writable(self.challenge_path)
        if task.challenge is not None:
            self.challenge_path.write_text(task.challenge.challenge_lean, encoding="utf-8")
            _set_readonly(self.challenge_path)
            self._locked_challenge_sha256 = sha256_text(task.challenge.challenge_lean)
            cfg = {
                "challenge_module": "TaskChallenge",
                "solution_module": task.proof_module,
                "theorem_names": list(task.challenge.theorem_names),
                "definition_names": list(task.challenge.definition_names),
                "permitted_axioms": list(task.challenge.permitted_axioms),
            }
            _set_writable(self.comparator_config_path)
            self.comparator_config_path.write_text(
                json.dumps(cfg, indent=2) + "\n", encoding="utf-8"
            )
            _set_readonly(self.comparator_config_path)
        else:
            self.challenge_path.write_text("-- unused challenge placeholder\n", encoding="utf-8")
            self._locked_challenge_sha256 = None
            if self.comparator_config_path.exists():
                _set_writable(self.comparator_config_path)
                self.comparator_config_path.unlink()

        if task.pbt is not None:
            self.pbt_path.write_text(
                task.pbt.render_lean(task.spec_module, task.impl_module),
                encoding="utf-8",
            )
        else:
            self.pbt_path.write_text("def main : IO Unit := pure ()\n", encoding="utf-8")

        if task.benchmark is not None:
            self.bench_path.write_text(task.benchmark.lean_source, encoding="utf-8")
        else:
            self.bench_path.write_text("def main : IO Unit := pure ()\n", encoding="utf-8")

        # Initialize empty placeholders for candidate files
        self.impl_path.write_text(f"import {task.spec_module}\n", encoding="utf-8")
        self.proof_path.write_text(
            f"import {task.spec_module}\nimport {task.impl_module}\n", encoding="utf-8"
        )

    def write_candidate(self, impl_lean: str, proof_lean: str) -> None:
        """Write untrusted candidate `Impl.lean` and `Proof.lean` without touching `Spec.lean`."""
        self.impl_path.write_text(impl_lean, encoding="utf-8")
        self.proof_path.write_text(proof_lean, encoding="utf-8")

    def verify_spec_integrity(self) -> tuple[bool, str]:
        """Verify SHA-256 hashes of read-only `Spec.lean` and `Challenge.lean`."""
        if not self.spec_path.exists():
            return False, f"Read-only spec file missing: {self.spec_path}"
        actual_spec = sha256_text(self.spec_path.read_text(encoding="utf-8"))
        if actual_spec != self._locked_spec_sha256:
            return (
                False,
                f"Read-only `{self.spec_path.name}` was tampered with "
                f"(expected SHA-256 {self._locked_spec_sha256[:16]}..., got {actual_spec[:16]}...).",
            )

        if self._locked_challenge_sha256 is not None:
            if not self.challenge_path.exists():
                return False, f"Read-only challenge file missing: {self.challenge_path}"
            actual_chal = sha256_text(self.challenge_path.read_text(encoding="utf-8"))
            if actual_chal != self._locked_challenge_sha256:
                return (
                    False,
                    f"Read-only `{self.challenge_path.name}` was tampered with "
                    f"(expected SHA-256 {self._locked_challenge_sha256[:16]}..., got {actual_chal[:16]}...).",
                )
        return True, actual_spec

    def cleanup(self) -> None:
        if self._owns_root:
            _force_remove_tree(self.root)

    def __enter__(self) -> TaskWorkspace:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.cleanup()
