"""Bug-hunting runner (`verleank hunt`) against untrusted external libraries (e.g. NumPy).

Role separation:
- `spec/spec.py` stays 100% pure `pyspec` ground truth (zero external library imports).
- `pbt/sut.py` holds untrusted external library adapters (`sut_<target>`), optional joint
  Hypothesis strategies (`strategy_<target>`), and optional custom checks (`check_<target>`).
- `verleank hunt` fuzzes `pbt/sut.py` against `spec/spec.py` inside a warm isolated worker
  subprocess with per-call `SIGKILL` watchdog timeouts (catching C-level hangs and segfaults),
  saves shrunk counterexamples to `pbt/counterexamples.json`, and supports `--repro` replay.
- `verleank audit` NEVER runs `pbt/sut.py` (which is expected to fail on bugs); instead it
  replays `pbt/counterexamples.json` against the verified replacement `.so`.
"""

from __future__ import annotations

import argparse
import copy
import dis
import importlib.metadata
import importlib.util
import inspect
import json
import linecache
import os
import pickle
import select
import shutil
import struct
import subprocess
import sys
import sysconfig
import tempfile
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import CodeType, ModuleType
from typing import Any, Literal

from hypothesis import HealthCheck, assume, given, settings
from hypothesis.database import DirectoryBasedExampleDatabase
from hypothesis.strategies import SearchStrategy

from pyspec.decorators import SpecMetadata, get_metadata
from pyspec.logic import Prop, PropLike
from verleank.manifest import load_manifest
from verleank.pbt import (
    Counterexample,
    counterexamples_path,
    load_counterexamples,
    save_counterexamples,
    strategies_for_function,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent

HuntFailureKind = Literal["postcondition", "oracle_mismatch", "exception", "timeout", "crash"]


class _HuntFailure(AssertionError):
    """Structured failure raised inside a Hypothesis property so shrinking preserves exact metadata."""

    def __init__(self, ce: Counterexample) -> None:
        self.ce = ce
        super().__init__(
            f"[{ce.kind}] {ce.target}({ce.args!r}): {ce.sut_outcome}"
            + (f" (violated: {ce.violated})" if ce.violated else "")
        )


class _StopHuntShrinking(BaseException):
    """Aborts Hypothesis shrinking immediately once timeout-kill budget is reached."""

    def __init__(self, ce: Counterexample) -> None:
        self.ce = ce
        super().__init__("timeout shrink budget reached")


BranchMissingKind = Literal["true", "false", "both", "one_arm"]


@dataclass(frozen=True)
class BranchGap:
    """An unexercised or partially-exercised Python branch in a covered function."""

    lineno: int
    missing: BranchMissingKind
    source: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "lineno": self.lineno,
            "missing": self.missing,
            "source": self.source,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> BranchGap:
        raw_missing = str(data.get("missing", "one_arm"))
        missing: BranchMissingKind
        if raw_missing == "true":
            missing = "true"
        elif raw_missing == "false":
            missing = "false"
        elif raw_missing == "both":
            missing = "both"
        else:
            missing = "one_arm"
        return cls(
            lineno=int(data.get("lineno", 0)),
            missing=missing,
            source=str(data.get("source", "")),
        )


@dataclass
class FunctionCoverage:
    """Line & branch coverage summary for one Python function executed during SUT calls."""

    filename: str
    qualname: str
    firstlineno: int
    covered_lines: int
    total_lines: int
    covered_branches: int
    total_branches: int
    missed_lines: list[int] = field(default_factory=list)
    partial_branches: list[BranchGap] = field(default_factory=list)
    missed_snippets: list[tuple[int, str]] = field(default_factory=list)

    @property
    def line_pct(self) -> float:
        return 100.0 * self.covered_lines / self.total_lines if self.total_lines > 0 else 100.0

    @property
    def branch_pct(self) -> float:
        return 100.0 * self.covered_branches / self.total_branches if self.total_branches > 0 else 100.0

    @property
    def gap_count(self) -> int:
        return len(self.missed_lines) + len(self.partial_branches)

    def to_dict(self) -> dict[str, Any]:
        return {
            "filename": self.filename,
            "qualname": self.qualname,
            "firstlineno": self.firstlineno,
            "covered_lines": self.covered_lines,
            "total_lines": self.total_lines,
            "covered_branches": self.covered_branches,
            "total_branches": self.total_branches,
            "missed_lines": list(self.missed_lines),
            "partial_branches": [b.to_dict() for b in self.partial_branches],
            "missed_snippets": [[ln, src] for ln, src in self.missed_snippets],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FunctionCoverage:
        raw_branches = data.get("partial_branches", [])
        branches = [BranchGap.from_dict(b) for b in raw_branches if isinstance(b, dict)]
        raw_snips = data.get("missed_snippets", [])
        snips: list[tuple[int, str]] = []
        for item in raw_snips:
            if isinstance(item, (list, tuple)) and len(item) == 2:
                snips.append((int(item[0]), str(item[1])))
        return cls(
            filename=str(data.get("filename", "")),
            qualname=str(data.get("qualname", "")),
            firstlineno=int(data.get("firstlineno", 0)),
            covered_lines=int(data.get("covered_lines", 0)),
            total_lines=int(data.get("total_lines", 0)),
            covered_branches=int(data.get("covered_branches", 0)),
            total_branches=int(data.get("total_branches", 0)),
            missed_lines=[int(x) for x in data.get("missed_lines", [])],
            partial_branches=branches,
            missed_snippets=snips,
        )


@dataclass
class TargetCoverage:
    """Aggregated Python line & branch coverage collected for one hunt target."""

    functions: list[FunctionCoverage] = field(default_factory=list)
    covered_lines: int = 0
    total_lines: int = 0
    covered_branches: int = 0
    total_branches: int = 0
    note: str = ""

    @property
    def line_pct(self) -> float:
        return 100.0 * self.covered_lines / self.total_lines if self.total_lines > 0 else 100.0

    @property
    def branch_pct(self) -> float:
        return 100.0 * self.covered_branches / self.total_branches if self.total_branches > 0 else 100.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "covered_lines": self.covered_lines,
            "total_lines": self.total_lines,
            "covered_branches": self.covered_branches,
            "total_branches": self.total_branches,
            "note": self.note,
            "functions": [f.to_dict() for f in self.functions],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> TargetCoverage:
        raw_fns = data.get("functions", [])
        fns = [FunctionCoverage.from_dict(f) for f in raw_fns if isinstance(f, dict)]
        return cls(
            functions=fns,
            covered_lines=int(data.get("covered_lines", 0)),
            total_lines=int(data.get("total_lines", 0)),
            covered_branches=int(data.get("covered_branches", 0)),
            total_branches=int(data.get("total_branches", 0)),
            note=str(data.get("note", "")),
        )


def _format_line_ranges(lines: Sequence[int]) -> str:
    if not lines:
        return ""
    ordered = sorted(set(lines))
    ranges: list[str] = []
    start = ordered[0]
    prev = ordered[0]
    for ln in ordered[1:]:
        if ln == prev + 1:
            prev = ln
        else:
            ranges.append(f"{start}-{prev}" if prev > start else str(start))
            start = ln
            prev = ln
    ranges.append(f"{start}-{prev}" if prev > start else str(start))
    return ", ".join(ranges)


@dataclass
class TargetHuntResult:
    """Outcome of hunting (or reproducing) bugs on a single target."""

    target: str
    mode: Literal["hunt", "repro"]
    examples_tested: int = 0
    counterexamples: list[Counterexample] = field(default_factory=list)
    reproduced_count: int = 0
    total_repro_cases: int = 0
    skipped: bool = False
    note: str = ""
    coverage: TargetCoverage | None = None

    @property
    def found_bugs(self) -> bool:
        return bool(self.counterexamples)

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "target": self.target,
            "mode": self.mode,
            "examples_tested": self.examples_tested,
            "found_bugs": self.found_bugs,
            "reproduced_count": self.reproduced_count,
            "total_repro_cases": self.total_repro_cases,
            "skipped": self.skipped,
            "note": self.note,
            "counterexamples": [ce.to_dict() for ce in self.counterexamples],
        }
        if self.coverage is not None:
            out["coverage"] = self.coverage.to_dict()
        return out

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> TargetHuntResult:
        mode_raw = str(data.get("mode", "hunt"))
        mode: Literal["hunt", "repro"] = "repro" if mode_raw == "repro" else "hunt"
        raw_ces = data.get("counterexamples", [])
        ces = [Counterexample.from_dict(c) for c in raw_ces if isinstance(c, dict)]
        raw_cov = data.get("coverage")
        cov = TargetCoverage.from_dict(raw_cov) if isinstance(raw_cov, dict) else None
        return cls(
            target=str(data.get("target", "")),
            mode=mode,
            examples_tested=int(data.get("examples_tested", 0)),
            counterexamples=ces,
            reproduced_count=int(data.get("reproduced_count", 0)),
            total_repro_cases=int(data.get("total_repro_cases", 0)),
            skipped=bool(data.get("skipped", False)),
            note=str(data.get("note", "")),
            coverage=cov,
        )


@dataclass
class HuntReport:
    """Aggregated report across all targets executed by `verleank hunt`."""

    project_name: str
    mode: Literal["hunt", "repro"]
    library: str = ""
    results: list[TargetHuntResult] = field(default_factory=list)
    saved_path: str | None = None

    @property
    def all_counterexamples(self) -> list[Counterexample]:
        out: list[Counterexample] = []
        for r in self.results:
            out.extend(r.counterexamples)
        return out

    @property
    def all_reproduced(self) -> bool:
        if self.mode != "repro":
            return False
        checked = [r for r in self.results if not r.skipped]
        return bool(checked) and all(
            r.total_repro_cases > 0 and r.reproduced_count == r.total_repro_cases for r in checked
        )

    def format_text(self) -> str:
        header = f"verleank hunt ({self.mode}): {self.project_name}"
        if self.library:
            header += f" [{self.library}]"
        lines: list[str] = [header, "=" * len(header)]
        for r in self.results:
            if r.skipped:
                lines.append(f"  [SKIP] {r.target}: {r.note}")
            elif self.mode == "repro":
                ok = r.total_repro_cases > 0 and r.reproduced_count == r.total_repro_cases
                tag = "REPRO" if ok else "FIXED/MISS"
                lines.append(
                    f"  [{tag}] {r.target}: {r.reproduced_count}/{r.total_repro_cases} saved bug(s) reproduced"
                )
                for ce in r.counterexamples:
                    lines.append(f"         -> [{ce.kind}] args={ce.args!r} | {ce.sut_outcome}")
            elif r.counterexamples:
                lines.append(
                    f"  [BUG]  {r.target}: {len(r.counterexamples)} distinct failure(s) "
                    f"({r.examples_tested} examples)"
                )
                for ce in r.counterexamples:
                    viol = f" | violated: {ce.violated}" if ce.violated else ""
                    lines.append(f"         -> [{ce.kind}] args={ce.args!r} | {ce.sut_outcome}{viol}")
            else:
                lines.append(f"  [OK]   {r.target}: no bug found ({r.examples_tested} examples)")
            if r.coverage is not None:
                cov = r.coverage
                if cov.total_lines == 0:
                    lines.append(
                        "         Coverage: no Python lines recorded (calls timed out/crashed or filtered out)"
                    )
                else:
                    br_part = (
                        f", {cov.covered_branches}/{cov.total_branches} branches ({cov.branch_pct:.1f}%)"
                        if cov.total_branches > 0
                        else ""
                    )
                    lines.append(
                        f"         Coverage: {cov.covered_lines}/{cov.total_lines} lines ({cov.line_pct:.1f}%){br_part}"
                    )
                if cov.note:
                    lines.append(f"           note: {cov.note}")
                max_shown = 12
                for fn in cov.functions[:max_shown]:
                    fn_br = (
                        f", {fn.covered_branches}/{fn.total_branches} branches ({fn.branch_pct:.1f}%)"
                        if fn.total_branches > 0
                        else ""
                    )
                    lines.append(
                        f"           {fn.filename}::{fn.qualname}  "
                        f"{fn.covered_lines}/{fn.total_lines} lines ({fn.line_pct:.1f}%){fn_br}"
                    )
                    if fn.missed_lines:
                        lines.append(f"             missed lines: {_format_line_ranges(fn.missed_lines)}")
                    if fn.partial_branches:
                        lines.append("             partial branches:")
                        for gap in fn.partial_branches[:6]:
                            src_tail = f": {gap.source}" if gap.source else ""
                            lines.append(f"               L{gap.lineno} (missing {gap.missing}){src_tail}")
                    if fn.missed_snippets:
                        lines.append("             missed snippets:")
                        for ln, src in fn.missed_snippets[:6]:
                            lines.append(f"               L{ln}: {src}")
                if len(cov.functions) > max_shown:
                    lines.append(f"           ... and {len(cov.functions) - max_shown} more function(s)")
        if self.saved_path is not None and self.saved_path != "":
            lines.append(f"Saved counterexamples to {self.saved_path}")
        return "\n".join(lines)

    def to_json(self) -> str:
        payload = {
            "project_name": self.project_name,
            "mode": self.mode,
            "library": self.library,
            "saved_path": self.saved_path,
            "results": [r.to_dict() for r in self.results],
        }
        return json.dumps(payload, indent=2) + "\n"

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> HuntReport:
        mode_raw = str(data.get("mode", "hunt"))
        mode: Literal["hunt", "repro"] = "repro" if mode_raw == "repro" else "hunt"
        raw_res = data.get("results", [])
        results = [TargetHuntResult.from_dict(r) for r in raw_res if isinstance(r, dict)]
        saved = data.get("saved_path")
        return cls(
            project_name=str(data.get("project_name", "")),
            mode=mode,
            library=str(data.get("library", "")),
            results=results,
            saved_path=str(saved) if saved is not None else None,
        )


# ---------------------------------------------------------------------------
# Module loading & binary framing for the warm isolated SUT worker
# ---------------------------------------------------------------------------


def _load_py_module(path: Path, mod_name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(mod_name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load Python module: {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def _detect_library_version(sut_mod: ModuleType) -> str:
    lib = getattr(sut_mod, "SUT_LIBRARY", "")
    if not isinstance(lib, str) or not lib.strip():
        return ""
    name = lib.strip()
    try:
        ver = importlib.metadata.version(name)
        return f"{name}=={ver}"
    except importlib.metadata.PackageNotFoundError:
        return name


def _read_exact(fd: int, n: int, deadline: float | None) -> bytes | None:
    """Read exactly `n` bytes from POSIX `fd` before `deadline` (returns None on EOF, raises TimeoutError)."""
    chunks: list[bytes] = []
    remaining = n
    while remaining > 0:
        if deadline is not None:
            wait = deadline - time.monotonic()
            if wait <= 0:
                raise TimeoutError("SUT worker timed out")
            ready, _, _ = select.select([fd], [], [], wait)
            if not ready:
                raise TimeoutError("SUT worker timed out")
        data = os.read(fd, remaining)
        if not data:
            return None
        chunks.append(data)
        remaining -= len(data)
    return b"".join(chunks)


def _write_frame(stream: Any, payload: object) -> None:
    raw = pickle.dumps(payload, protocol=pickle.HIGHEST_PROTOCOL)
    stream.write(struct.pack("<I", len(raw)))
    stream.write(raw)
    stream.flush()


def _read_frame_fd(fd: int, timeout_s: float) -> tuple[bool, Any]:
    """Read one length-prefixed pickled frame from `fd`. Returns `(True, obj)` or `(False, None)` on EOF."""
    deadline = time.monotonic() + timeout_s
    hdr = _read_exact(fd, 4, deadline)
    if hdr is None:
        return False, None
    (size,) = struct.unpack("<I", hdr)
    body = _read_exact(fd, size, deadline)
    if body is None:
        return False, None
    return True, pickle.loads(body)


# ---------------------------------------------------------------------------
# PEP 669 (`sys.monitoring`) line & branch coverage tracker (Python 3.12+)
# ---------------------------------------------------------------------------

_CodeKey = tuple[str, str, int]  # (abs_filename, qualname, firstlineno)
_BranchSpec = tuple[int, int, str, int, int]  # (src_off, lineno, opname, next_off, jump_off)
_CodeStaticMeta = tuple[list[int], list[_BranchSpec]]  # (sorted_exec_lines, branch_specs)
_CoverageDelta = tuple[
    dict[_CodeKey, _CodeStaticMeta],
    dict[_CodeKey, list[int]],
    dict[_CodeKey, list[tuple[int, int]]],
]

_EXCLUDED_SITE_PACKAGES: tuple[str, ...] = (
    "/hypothesis/",
    "/pytest/",
    "/_pytest/",
    "/pluggy/",
    "/iniconfig/",
    "/packaging/",
    "/attrs/",
    "/sortedcontainers/",
)

_BRANCH_OPNAMES: frozenset[str] = frozenset(
    {
        "POP_JUMP_IF_FALSE",
        "POP_JUMP_IF_TRUE",
        "POP_JUMP_IF_NONE",
        "POP_JUMP_IF_NOT_NONE",
        "FOR_ITER",
    }
)

_SKIP_LINE_OPNAMES: frozenset[str] = frozenset(
    {
        "RESUME",
        "COPY_FREE_VARS",
        "MAKE_CELL",
        "RETURN_GENERATOR",
    }
)


def _format_cov_filename(abs_path: str, project_dir: Path) -> str:
    try:
        rel = Path(abs_path).resolve().relative_to(project_dir.resolve())
        return rel.as_posix()
    except ValueError:
        pass
    norm = abs_path.replace("\\", "/")
    for marker in ("/site-packages/", "/dist-packages/"):
        idx = norm.find(marker)
        if idx != -1:
            return norm[idx + len(marker) :]
    return norm


def _inspect_code_static(code: CodeType) -> _CodeStaticMeta:
    instrs = list(dis.get_instructions(code))
    exec_lines: set[int] = set()
    branch_specs: list[_BranchSpec] = []
    for i, ins in enumerate(instrs):
        pos = ins.positions
        ln = pos.lineno if (pos is not None and pos.lineno is not None) else None
        if ln is not None and ln > 0 and ins.opname not in _SKIP_LINE_OPNAMES:
            exec_lines.add(ln)
        if ins.opname in _BRANCH_OPNAMES and isinstance(ins.argval, int):
            next_off = instrs[i + 1].offset if i + 1 < len(instrs) else -1
            br_ln = ln if (ln is not None and ln > 0) else code.co_firstlineno
            branch_specs.append((ins.offset, br_ln, ins.opname, next_off, ins.argval))
    if not exec_lines:
        for _, _, ln in code.co_lines():
            if ln is not None and ln > 0:
                exec_lines.add(ln)
    return sorted(exec_lines), branch_specs


class _CoverageTracker:
    """Near-zero-overhead Python line & branch coverage via PEP 669 `sys.monitoring`."""

    def __init__(self, project_dir: Path, coverage_modules: Sequence[str] = ()) -> None:
        self._project_dir = project_dir.resolve()
        self._filters = [m.strip() for m in coverage_modules if m.strip()]
        self._verleank_dir = str((REPO_ROOT / "cli" / "verleank").resolve())
        self._pyspec_dir = str((REPO_ROOT / "core" / "python" / "pyspec").resolve())
        stdlib_paths: list[str] = []
        for key in ("stdlib", "platstdlib"):
            p = sysconfig.get_path(key)
            if p:
                stdlib_paths.append(os.path.abspath(p))
        self._stdlib_dirs = tuple(dict.fromkeys(stdlib_paths))
        self._file_allow_cache: dict[str, bool] = {}

        self._known_meta: set[_CodeKey] = set()
        self._seen_lines: dict[_CodeKey, set[int]] = {}
        self._seen_branches: dict[_CodeKey, dict[int, set[int]]] = {}

        self._delta_meta: dict[_CodeKey, _CodeStaticMeta] = {}
        self._delta_lines: dict[_CodeKey, set[int]] = {}
        self._delta_branches: dict[_CodeKey, list[tuple[int, int]]] = {}

        self._mon: Any = getattr(sys, "monitoring", None)
        if self._mon is None:
            raise RuntimeError("`verleank hunt --coverage` requires Python 3.12+ (`sys.monitoring`).")

        self._tool_id: int | None = None
        for candidate in (4, 5, 3, 2, 1):
            try:
                self._mon.use_tool_id(candidate, "verleank_hunt_coverage")
                self._tool_id = candidate
                break
            except ValueError:
                continue
        if self._tool_id is None:
            raise RuntimeError("No free `sys.monitoring` tool ID available for `--coverage`.")

        self._mon.register_callback(self._tool_id, self._mon.events.LINE, self._on_line)
        self._mon.register_callback(self._tool_id, self._mon.events.BRANCH, self._on_branch)

    def _should_track_file(self, filename: str) -> bool:
        cached = self._file_allow_cache.get(filename)
        if cached is not None:
            return cached
        ok = self._compute_should_track_file(filename)
        self._file_allow_cache[filename] = ok
        return ok

    def _compute_should_track_file(self, filename: str) -> bool:
        if not filename or filename.startswith("<"):
            return False
        abs_p = os.path.abspath(filename)
        norm = abs_p.replace("\\", "/")
        if abs_p.startswith(self._verleank_dir) or abs_p.startswith(self._pyspec_dir):
            return False
        in_site = "/site-packages/" in norm or "/dist-packages/" in norm
        if in_site:
            for bad in _EXCLUDED_SITE_PACKAGES:
                if bad in norm:
                    return False
        else:
            for std_dir in self._stdlib_dirs:
                if abs_p.startswith(std_dir):
                    return False
        if self._filters:
            dotted = norm.removesuffix(".py").replace("/", ".")
            return any(flt in norm or flt in dotted for flt in self._filters)
        return True

    def _ensure_code_meta(self, code: CodeType) -> _CodeKey:
        key: _CodeKey = (os.path.abspath(code.co_filename), code.co_qualname, code.co_firstlineno)
        if key not in self._known_meta:
            self._known_meta.add(key)
            self._delta_meta[key] = _inspect_code_static(code)
        return key

    def _on_line(self, code: CodeType, lineno: int) -> Any:
        if not self._should_track_file(code.co_filename):
            return self._mon.DISABLE
        key = self._ensure_code_meta(code)
        seen = self._seen_lines.setdefault(key, set())
        if lineno not in seen:
            seen.add(lineno)
            self._delta_lines.setdefault(key, set()).add(lineno)
        return self._mon.DISABLE

    def _on_branch(self, code: CodeType, instruction_offset: int, destination_offset: int) -> Any:
        if not self._should_track_file(code.co_filename):
            return self._mon.DISABLE
        key = self._ensure_code_meta(code)
        by_src = self._seen_branches.setdefault(key, {})
        dsts = by_src.setdefault(instruction_offset, set())
        if destination_offset not in dsts:
            dsts.add(destination_offset)
            self._delta_branches.setdefault(key, []).append((instruction_offset, destination_offset))
        if len(dsts) >= 2:
            return self._mon.DISABLE
        return None

    def start_call(self) -> None:
        self._delta_meta.clear()
        self._delta_lines.clear()
        self._delta_branches.clear()
        if self._tool_id is not None:
            self._mon.set_events(self._tool_id, self._mon.events.LINE | self._mon.events.BRANCH)

    def end_call(self) -> _CoverageDelta:
        if self._tool_id is not None:
            self._mon.set_events(self._tool_id, 0)
        delta_meta = dict(self._delta_meta)
        delta_lines = {k: sorted(v) for k, v in self._delta_lines.items()}
        delta_branches = {k: list(v) for k, v in self._delta_branches.items()}
        self._delta_meta.clear()
        self._delta_lines.clear()
        self._delta_branches.clear()
        return delta_meta, delta_lines, delta_branches

    def reset(self) -> None:
        self._known_meta.clear()
        self._seen_lines.clear()
        self._seen_branches.clear()
        self._delta_meta.clear()
        self._delta_lines.clear()
        self._delta_branches.clear()
        if self._tool_id is not None:
            self._mon.restart_events()

    def close(self) -> None:
        if self._tool_id is not None:
            try:
                self._mon.set_events(self._tool_id, 0)
                self._mon.register_callback(self._tool_id, self._mon.events.LINE, None)
                self._mon.register_callback(self._tool_id, self._mon.events.BRANCH, None)
                self._mon.free_tool_id(self._tool_id)
            except ValueError:
                pass
            self._tool_id = None


class _CoverageAccumulator:
    """Merges per-call coverage deltas (surviving worker SIGKILL/crashes) into `TargetCoverage`."""

    def __init__(self) -> None:
        self._meta: dict[_CodeKey, _CodeStaticMeta] = {}
        self._lines: dict[_CodeKey, set[int]] = {}
        self._branches: dict[_CodeKey, dict[int, set[int]]] = {}

    def merge(self, delta: _CoverageDelta | None) -> None:
        if delta is None:
            return
        d_meta, d_lines, d_branches = delta
        for key, meta in d_meta.items():
            if key not in self._meta:
                self._meta[key] = meta
        for key, lns in d_lines.items():
            self._lines.setdefault(key, set()).update(lns)
        for key, edges in d_branches.items():
            by_src = self._branches.setdefault(key, {})
            for src_off, dst_off in edges:
                by_src.setdefault(src_off, set()).add(dst_off)

    def build_report(self, project_dir: Path, sut_path: Path) -> TargetCoverage:
        sut_abs = os.path.abspath(str(sut_path))
        funcs: list[FunctionCoverage] = []
        tot_lines = 0
        cov_lines = 0
        tot_branches = 0
        cov_branches = 0
        saw_non_sut = False

        for key, (exec_lines_list, branch_specs) in self._meta.items():
            abs_file, qualname, firstlineno = key
            if abs_file != sut_abs:
                saw_non_sut = True
            exec_set = set(exec_lines_list)
            hit_set = self._lines.get(key, set()) & exec_set
            missed = sorted(exec_set - hit_set)

            by_src = self._branches.get(key, {})
            fn_tot_br = 0
            fn_cov_br = 0
            gaps: list[BranchGap] = []
            seen_gap_keys: set[tuple[int, str]] = set()
            for src_off, br_ln, opname, next_off, jump_off in branch_specs:
                fn_tot_br += 2
                dsts = by_src.get(src_off, set())
                missing_kind: BranchMissingKind | None = None
                if opname == "POP_JUMP_IF_FALSE":
                    hit_true = next_off in dsts
                    hit_false = jump_off in dsts
                    fn_cov_br += int(hit_true) + int(hit_false)
                    if hit_true and not hit_false:
                        missing_kind = "false"
                    elif hit_false and not hit_true:
                        missing_kind = "true"
                    elif not hit_true and not hit_false and br_ln in hit_set:
                        missing_kind = "both"
                elif opname == "POP_JUMP_IF_TRUE":
                    src_peek = linecache.getline(abs_file, br_ln).strip()
                    if src_peek.startswith(("if not ", "elif not ")):
                        # Python compiles `if not X:` to `POP_JUMP_IF_TRUE`, so fallthrough enters the `if` body.
                        hit_true = next_off in dsts
                        hit_false = jump_off in dsts
                    else:
                        hit_false = next_off in dsts
                        hit_true = jump_off in dsts
                    fn_cov_br += int(hit_true) + int(hit_false)
                    if hit_true and not hit_false:
                        missing_kind = "false"
                    elif hit_false and not hit_true:
                        missing_kind = "true"
                    elif not hit_true and not hit_false and br_ln in hit_set:
                        missing_kind = "both"
                else:
                    arms = min(2, len(dsts))
                    fn_cov_br += arms
                    if arms == 1:
                        missing_kind = "one_arm"
                if missing_kind is not None and (br_ln, missing_kind) not in seen_gap_keys:
                    seen_gap_keys.add((br_ln, missing_kind))
                    src_line = linecache.getline(abs_file, br_ln).strip()
                    gaps.append(BranchGap(lineno=br_ln, missing=missing_kind, source=src_line))

            snippets: list[tuple[int, str]] = []
            for ln in missed[:10]:
                src_line = linecache.getline(abs_file, ln).strip()
                if src_line:
                    snippets.append((ln, src_line))

            disp_file = _format_cov_filename(abs_file, project_dir)
            funcs.append(
                FunctionCoverage(
                    filename=disp_file,
                    qualname=qualname,
                    firstlineno=firstlineno,
                    covered_lines=len(hit_set),
                    total_lines=len(exec_set),
                    covered_branches=fn_cov_br,
                    total_branches=fn_tot_br,
                    missed_lines=missed,
                    partial_branches=gaps,
                    missed_snippets=snippets,
                )
            )
            tot_lines += len(exec_set)
            cov_lines += len(hit_set)
            tot_branches += fn_tot_br
            cov_branches += fn_cov_br

        funcs.sort(key=lambda f: (-f.gap_count, f.filename, f.firstlineno, f.qualname))
        note = ""
        if funcs and not saw_non_sut:
            note = (
                "only `pbt/sut.py` Python bytecode executed (compiled C/Rust extensions have no "
                "Python bytecode coverage)"
            )
        return TargetCoverage(
            functions=funcs,
            covered_lines=cov_lines,
            total_lines=tot_lines,
            covered_branches=cov_branches,
            total_branches=tot_branches,
            note=note,
        )


def _worker_main(
    sut_path: Path,
    project_dir: Path,
    *,
    coverage: bool = False,
    coverage_modules: Sequence[str] = (),
) -> int:
    """Persistent warm worker: imports `pbt/sut.py` once and serves framed SUT calls.

    Duplicates fd 1 for the binary protocol and redirects stdout -> stderr before importing
    the SUT so stray print/C output never corrupts frames.
    """
    proto_fd = os.dup(1)
    os.dup2(2, 1)
    proto_out = os.fdopen(proto_fd, "wb", buffering=0)
    in_fd = 0

    if str(project_dir) not in sys.path:
        sys.path.insert(0, str(project_dir))
    sut_mod = _load_py_module(sut_path, "_verleank_hunt_sut_worker")
    tracker = _CoverageTracker(project_dir, coverage_modules) if coverage else None
    # Signal readiness AFTER heavy imports (e.g. numpy) finish so cold startup never counts against per-call timeout.
    _write_frame(proto_out, ("ready",))

    try:
        while True:
            hdr = _read_exact(in_fd, 4, None)
            if hdr is None:
                break
            (size,) = struct.unpack("<I", hdr)
            body = _read_exact(in_fd, size, None)
            if body is None:
                break
            req = pickle.loads(body)
            fn_name = req[0]
            if fn_name == "__reset_coverage__":
                if tracker is not None:
                    tracker.reset()
                _write_frame(proto_out, ("reset_ok",))
                continue
            args = req[1]
            fn = getattr(sut_mod, fn_name)
            if tracker is not None:
                tracker.start_call()
            try:
                res = fn(*args)
                delta = tracker.end_call() if tracker is not None else None
                _write_frame(proto_out, ("ok", res, delta))
            except BaseException as exc:  # noqa: BLE001
                delta = tracker.end_call() if tracker is not None else None
                _write_frame(proto_out, ("exc", type(exc).__name__, str(exc), delta))
    finally:
        if tracker is not None:
            tracker.close()
    return 0


class _IsolatedSUTClient:
    """Manages a warm persistent worker subprocess with `SIGKILL` timeout and crash recovery."""

    def __init__(
        self,
        sut_path: Path,
        project_dir: Path,
        env: dict[str, str],
        *,
        coverage: bool = False,
        coverage_modules: Sequence[str] = (),
    ) -> None:
        self._sut_path = sut_path
        self._project_dir = project_dir
        self._env = env
        self._coverage = coverage
        self._coverage_modules = list(coverage_modules)
        self._proc: subprocess.Popen[bytes] | None = None

    def _ensure_started(self, *, startup_timeout_s: float = 30.0) -> subprocess.Popen[bytes]:
        if self._proc is None or self._proc.poll() is not None:
            cmd = [
                sys.executable,
                "-m",
                "verleank.hunt",
                "--_worker",
                str(self._sut_path),
                "--_project-dir",
                str(self._project_dir),
            ]
            if self._coverage:
                cmd.append("--_coverage")
                for mod in self._coverage_modules:
                    cmd.extend(["--_coverage-module", mod])
            proc = subprocess.Popen(
                cmd,
                cwd=self._project_dir,
                env=self._env,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            self._proc = proc
            assert proc.stdout is not None
            try:
                ok, msg = _read_frame_fd(proc.stdout.fileno(), startup_timeout_s)
            except TimeoutError as exc:
                self.close()
                raise RuntimeError(
                    f"SUT worker failed to import `{self._sut_path}` within {startup_timeout_s:.1f}s"
                ) from exc
            if not ok or msg != ("ready",):
                rc = proc.wait(timeout=2.0)
                stderr_txt = (
                    proc.stderr.read().decode("utf-8", errors="replace").strip()
                    if proc.stderr is not None
                    else ""
                )
                self._proc = None
                raise RuntimeError(
                    f"SUT worker failed during startup (exit {rc}):\n{stderr_txt}"
                )
        return self._proc

    def reset_coverage(self) -> None:
        if not self._coverage or self._proc is None or self._proc.poll() is not None:
            return
        assert self._proc.stdin is not None and self._proc.stdout is not None
        try:
            _write_frame(self._proc.stdin, ("__reset_coverage__",))
            ok, msg = _read_frame_fd(self._proc.stdout.fileno(), 5.0)
            if not ok or msg != ("reset_ok",):
                self.close()
        except (BrokenPipeError, TimeoutError, OSError):
            self.close()

    def close(self) -> None:
        if self._proc is not None:
            try:
                if self._proc.stdin is not None:
                    self._proc.stdin.close()
            except OSError:
                pass
            try:
                self._proc.kill()
                self._proc.wait(timeout=2.0)
            except (OSError, subprocess.TimeoutExpired):
                pass
            self._proc = None

    def call(
        self,
        fn_name: str,
        args: Sequence[Any],
        *,
        timeout_s: float,
        cov_acc: _CoverageAccumulator | None = None,
    ) -> tuple[Literal["ok", "exc", "timeout", "crash"], Any]:
        proc = self._ensure_started()
        assert proc.stdin is not None and proc.stdout is not None
        try:
            _write_frame(proc.stdin, (fn_name, list(args)))
        except BrokenPipeError:
            self.close()
            proc = self._ensure_started()
            assert proc.stdin is not None and proc.stdout is not None
            _write_frame(proc.stdin, (fn_name, list(args)))

        try:
            ok, msg = _read_frame_fd(proc.stdout.fileno(), timeout_s)
        except TimeoutError:
            self.close()
            return ("timeout", f"timeout after {timeout_s:.2f}s (worker killed via SIGKILL)")

        if not ok:
            rc = proc.wait(timeout=2.0)
            stderr_tail = ""
            if proc.stderr is not None:
                try:
                    stderr_tail = proc.stderr.read().decode("utf-8", errors="replace").strip()
                except OSError:
                    stderr_tail = ""
            self._proc = None
            detail = f"worker exited unexpectedly (code={rc})"
            if stderr_tail:
                detail += f": {stderr_tail.splitlines()[-1]}"
            return ("crash", detail)

        tag = msg[0]
        if tag == "ok":
            if cov_acc is not None and len(msg) >= 3:
                cov_acc.merge(msg[2])
            return ("ok", msg[1])
        if cov_acc is not None and len(msg) >= 4:
            cov_acc.merge(msg[3])
        return ("exc", f"{msg[1]}: {msg[2]}" if msg[2] else str(msg[1]))


# ---------------------------------------------------------------------------
# Core hunt / repro evaluation logic (executed inside the target Python env)
# ---------------------------------------------------------------------------


def _json_safe(val: Any) -> Any:
    """Convert Python/NumPy scalar/container values into JSON-serializable plain Python objects."""
    if val is None or isinstance(val, (bool, int, float, str)):
        return val
    if isinstance(val, (list, tuple)):
        return [_json_safe(x) for x in val]
    if isinstance(val, dict):
        return {str(k): _json_safe(v) for k, v in val.items()}
    tolist = getattr(val, "tolist", None)
    if callable(tolist):
        return _json_safe(tolist())
    return repr(val)


def _unwrap_hunt_failures(exc: BaseException) -> list[Counterexample]:
    if isinstance(exc, _HuntFailure):
        return [exc.ce]
    if isinstance(exc, BaseExceptionGroup):
        out: list[Counterexample] = []
        for sub in exc.exceptions:
            out.extend(_unwrap_hunt_failures(sub))
        return out
    return []


def _check_sut_once(
    target_name: str,
    spec_fn: Callable[..., Any],
    meta: SpecMetadata,
    oracle_fn: Callable[..., Any] | None,
    sut_fn: Callable[..., Any],
    custom_check: Callable[..., Any] | None,
    args: Sequence[Any],
    *,
    library: str,
    worker: _IsolatedSUTClient | None,
    timeout_s: float,
    cov_tracker: _CoverageTracker | None = None,
    cov_acc: _CoverageAccumulator | None = None,
) -> Counterexample | None:
    """Execute one candidate input against the SUT and check all executable contracts/oracles."""
    arg_list = list(args)
    if worker is not None:
        status, payload = worker.call(
            f"sut_{target_name}", arg_list, timeout_s=timeout_s, cov_acc=cov_acc
        )
        if status == "timeout":
            return Counterexample(
                target=target_name,
                kind="timeout",
                library=library,
                args=_json_safe(arg_list),
                sut_outcome=str(payload),
                violated="termination",
            )
        if status == "crash":
            return Counterexample(
                target=target_name,
                kind="crash",
                library=library,
                args=_json_safe(arg_list),
                sut_outcome=str(payload),
                violated="memory/process safety",
            )
        if status == "exc":
            return Counterexample(
                target=target_name,
                kind="exception",
                library=library,
                args=_json_safe(arg_list),
                sut_outcome=f"raised {payload}",
                violated="totality (unexpected exception)",
            )
        res = payload
    else:
        if cov_tracker is not None:
            cov_tracker.start_call()
        try:
            res = sut_fn(*copy.deepcopy(arg_list))
        except BaseException as exc:  # noqa: BLE001
            if cov_tracker is not None and cov_acc is not None:
                cov_acc.merge(cov_tracker.end_call())
            return Counterexample(
                target=target_name,
                kind="exception",
                library=library,
                args=_json_safe(arg_list),
                sut_outcome=f"raised {type(exc).__name__}: {exc}",
                violated="totality (unexpected exception)",
            )
        if cov_tracker is not None and cov_acc is not None:
            cov_acc.merge(cov_tracker.end_call())

    for idx, clause in enumerate(meta.ensures):
        verdict: PropLike = clause.predicate(*copy.deepcopy(arg_list), res)
        if isinstance(verdict, Prop):
            continue
        if not bool(verdict):
            lbl = clause.label or f"ensures[{idx}]"
            return Counterexample(
                target=target_name,
                kind="postcondition",
                library=library,
                args=_json_safe(arg_list),
                sut_outcome=f"returned {_json_safe(res)!r}",
                violated=lbl,
            )

    if custom_check is not None:
        ok = custom_check(*copy.deepcopy(arg_list), res)
        if ok is False:
            return Counterexample(
                target=target_name,
                kind="postcondition",
                library=library,
                args=_json_safe(arg_list),
                sut_outcome=f"returned {_json_safe(res)!r}",
                violated=f"check_{target_name}",
            )

    if oracle_fn is not None:
        expected = oracle_fn(*copy.deepcopy(arg_list))
        if res != expected:
            return Counterexample(
                target=target_name,
                kind="oracle_mismatch",
                library=library,
                args=_json_safe(arg_list),
                sut_outcome=f"returned {_json_safe(res)!r}",
                violated=f"oracle `{getattr(oracle_fn, '__name__', 'oracle')}`",
                expected=_json_safe(expected),
            )

    _ = spec_fn
    return None


def _run_hunt_in_current_env(
    project_dir: Path,
    *,
    targets: Sequence[str] | None,
    max_examples: int,
    timeout_s: float,
    seed: int | None,
    repro: bool,
    isolate: bool,
    coverage: bool = False,
    coverage_modules: Sequence[str] = (),
) -> HuntReport:
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)
    spec_path = proj_dir / "spec" / "spec.py"
    sut_path = proj_dir / "pbt" / "sut.py"
    if not spec_path.exists():
        raise FileNotFoundError(f"Missing Python specification: {spec_path}")
    if not sut_path.exists():
        raise FileNotFoundError(
            f"Missing SUT module: {sut_path}. Create `pbt/sut.py` with `sut_<target>(...)` functions."
        )

    if str(proj_dir) not in sys.path:
        sys.path.insert(0, str(proj_dir))
    spec_mod = _load_py_module(spec_path, f"_verleank_hunt_spec_{manifest.safe_pkg_name}")
    sut_mod = _load_py_module(sut_path, f"_verleank_hunt_sut_{manifest.safe_pkg_name}")
    library = _detect_library_version(sut_mod)

    selected_names: list[str]
    if targets is not None and len(targets) > 0:
        selected_names = list(targets)
    elif manifest.targets:
        selected_names = [t.name for t in manifest.targets]
    else:
        # Allow hunting directly after writing `spec/spec.py` even before `verleank sync`.
        selected_names = [
            name
            for name, obj in inspect.getmembers(spec_mod, inspect.isfunction)
            if get_metadata(obj).is_target
        ]

    # Map target_name -> oracle callable (if defined in spec.py or executable target body).
    target_meta_map = {t.name: t for t in manifest.targets}
    env = _hunt_python_env(proj_dir)
    eff_cov = coverage or bool(coverage_modules)
    worker = (
        _IsolatedSUTClient(
            sut_path,
            proj_dir,
            env,
            coverage=eff_cov,
            coverage_modules=coverage_modules,
        )
        if isolate
        else None
    )
    inproc_tracker = _CoverageTracker(proj_dir, coverage_modules) if (eff_cov and not isolate) else None

    report = HuntReport(
        project_name=manifest.name,
        mode="repro" if repro else "hunt",
        library=library,
    )
    db_dir = proj_dir / ".verleank" / "hypothesis_db"
    db_dir.mkdir(parents=True, exist_ok=True)

    try:
        for tname in selected_names:
            spec_fn = getattr(spec_mod, tname, None)
            sut_fn = getattr(sut_mod, f"sut_{tname}", None)
            if not callable(spec_fn):
                report.results.append(
                    TargetHuntResult(
                        target=tname,
                        mode=report.mode,
                        skipped=True,
                        note=f"`{tname}` not found in `spec/spec.py`.",
                    )
                )
                continue
            if not callable(sut_fn):
                report.results.append(
                    TargetHuntResult(
                        target=tname,
                        mode=report.mode,
                        skipped=True,
                        note=f"No `sut_{tname}` defined in `pbt/sut.py`.",
                    )
                )
                continue

            meta = get_metadata(spec_fn)
            oracle_fn: Callable[..., Any] | None = None
            t_manifest = target_meta_map.get(tname)
            if t_manifest is not None and t_manifest.effective_oracle is not None:
                cand = getattr(spec_mod, t_manifest.effective_oracle, None)
                if callable(cand):
                    oracle_fn = cand
            else:
                for _, obj in inspect.getmembers(spec_mod, inspect.isfunction):
                    if get_metadata(obj).oracle_for == tname:
                        oracle_fn = obj
                        break

            custom_check = getattr(sut_mod, f"check_{tname}", None)
            if not callable(custom_check):
                custom_check = None

            cov_acc = _CoverageAccumulator() if eff_cov else None
            if eff_cov:
                if worker is not None:
                    worker.reset_coverage()
                if inproc_tracker is not None:
                    inproc_tracker.reset()

            if repro:
                saved = load_counterexamples(proj_dir, target=tname)
                if not saved:
                    report.results.append(
                        TargetHuntResult(
                            target=tname,
                            mode="repro",
                            skipped=True,
                            note="No saved counterexamples in `pbt/counterexamples.json`.",
                        )
                    )
                    continue
                repro_hits: list[Counterexample] = []
                for ce in saved:
                    hit = _check_sut_once(
                        tname,
                        spec_fn,
                        meta,
                        oracle_fn,
                        sut_fn,
                        custom_check,
                        ce.args,
                        library=library,
                        worker=worker,
                        timeout_s=timeout_s,
                        cov_tracker=inproc_tracker,
                        cov_acc=cov_acc,
                    )
                    if hit is not None:
                        repro_hits.append(hit)
                report.results.append(
                    TargetHuntResult(
                        target=tname,
                        mode="repro",
                        examples_tested=len(saved),
                        counterexamples=repro_hits,
                        reproduced_count=len(repro_hits),
                        total_repro_cases=len(saved),
                        coverage=cov_acc.build_report(proj_dir, sut_path) if cov_acc is not None else None,
                    )
                )
                continue

            # Hunt mode: Hypothesis with boundary-biased strategies or composite `strategy_<target>`.
            sig = inspect.signature(spec_fn)
            param_names = list(sig.parameters.keys())
            joint_factory = getattr(sut_mod, f"strategy_{tname}", None)
            joint_strat: SearchStrategy[Any] | None = None
            if callable(joint_factory):
                built = joint_factory()
                if not isinstance(built, SearchStrategy):
                    raise TypeError(f"`strategy_{tname}()` in `pbt/sut.py` must return a SearchStrategy.")
                joint_strat = built

            examples_tested = 0
            timeout_kills = 0
            max_timeout_kills = 8
            best_timeout_ce: Counterexample | None = None

            def _eval_args(arg_list: list[Any]) -> None:
                nonlocal examples_tested, timeout_kills, best_timeout_ce
                for clause in meta.requires:
                    verdict: PropLike = clause.predicate(*copy.deepcopy(arg_list))
                    if isinstance(verdict, Prop):
                        continue
                    assume(bool(verdict))

                # Cap shrinking wall-clock time on genuine C infinite loops without misattributing
                # a timeout to non-hanging inputs.
                if timeout_kills >= max_timeout_kills and best_timeout_ce is not None:
                    raise _StopHuntShrinking(best_timeout_ce)

                eff_timeout = min(timeout_s, 0.15) if timeout_kills > 0 else timeout_s
                examples_tested += 1
                ce = _check_sut_once(
                    tname,
                    spec_fn,
                    meta,
                    oracle_fn,
                    sut_fn,
                    custom_check,
                    arg_list,
                    library=library,
                    worker=worker,
                    timeout_s=eff_timeout,
                    cov_tracker=inproc_tracker,
                    cov_acc=cov_acc,
                )
                if ce is not None:
                    if ce.kind == "timeout":
                        timeout_kills += 1
                        if best_timeout_ce is None or len(repr(ce.args)) < len(repr(best_timeout_ce.args)):
                            best_timeout_ce = ce
                    raise _HuntFailure(ce)

            hyp_settings = settings(
                max_examples=max_examples,
                derandomize=seed is not None,
                database=DirectoryBasedExampleDatabase(db_dir) if seed is None else None,
                deadline=None,
                suppress_health_check=[
                    HealthCheck.filter_too_much,
                    HealthCheck.too_slow,
                    HealthCheck.function_scoped_fixture,
                ],
            )

            if joint_strat is not None:

                @hyp_settings
                @given(joint_strat)
                def _prop_joint(tup: Any) -> None:
                    arg_list = list(tup) if isinstance(tup, tuple) else [tup]
                    _eval_args(arg_list)

                runner_fn: Callable[[], None] = _prop_joint
            else:
                pstrats = strategies_for_function(spec_fn, profile="hunt")

                @hyp_settings
                @given(**pstrats)
                def _prop_kw(**kwargs: Any) -> None:
                    arg_list = [kwargs[p] for p in param_names]
                    _eval_args(arg_list)

                runner_fn = _prop_kw

            found: list[Counterexample] = []
            try:
                if seed is not None:
                    from hypothesis import seed as hyp_seed

                    hyp_seed(seed)(runner_fn)()
                else:
                    runner_fn()
            except _StopHuntShrinking as stop:
                found.append(stop.ce)
            except BaseException as exc:  # noqa: BLE001
                extracted = _unwrap_hunt_failures(exc)
                if extracted:
                    found.extend(extracted)
                elif best_timeout_ce is not None:
                    found.append(best_timeout_ce)
                else:
                    raise

            report.results.append(
                TargetHuntResult(
                    target=tname,
                    mode="hunt",
                    examples_tested=examples_tested,
                    counterexamples=found,
                    coverage=cov_acc.build_report(proj_dir, sut_path) if cov_acc is not None else None,
                )
            )
    finally:
        if worker is not None:
            worker.close()
        if inproc_tracker is not None:
            inproc_tracker.close()

    return report


def _hunt_python_env(project_dir: Path) -> dict[str, str]:
    env = dict(os.environ)
    py_paths = [
        str(REPO_ROOT / "core" / "python"),
        str(REPO_ROOT / "cli"),
        str(REPO_ROOT),
        str(project_dir),
    ]
    existing = env.get("PYTHONPATH", "")
    if existing:
        py_paths.append(existing)
    env["PYTHONPATH"] = os.pathsep.join(py_paths)
    return env


def _build_external_driver_cmd(
    python_bin: str,
    packages: Sequence[str],
    config_path: Path,
    out_path: Path,
    *,
    offline: bool = False,
) -> list[str]:
    driver_args = [
        "-m",
        "verleank.hunt",
        "--_driver",
        str(config_path),
        "--_out",
        str(out_path),
    ]
    if python_bin:
        return [python_bin, *driver_args]
    uv_bin = shutil.which("uv")
    if uv_bin is None:
        raise RuntimeError(
            "`uv` is required when `[hunt].packages` / `--with` is set without `--python-bin`."
        )
    uv_flags: list[str] = ["run"]
    if offline:
        uv_flags.append("--offline")
    uv_flags.extend(["--with", "hypothesis"])
    for pkg in packages:
        uv_flags.extend(["--with", pkg])
    return [uv_bin, *uv_flags, "python", *driver_args]


def _env_forces_offline() -> bool:
    return os.environ.get("UV_OFFLINE", "").strip().lower() in ("1", "true", "yes")


def hunt_project(
    project_dir: Path,
    *,
    targets: Sequence[str] | None = None,
    max_examples: int | None = None,
    timeout_s: float | None = None,
    seed: int | None = None,
    python_bin: str | None = None,
    packages: Sequence[str] = (),
    save: bool = False,
    repro: bool = False,
    isolate: bool = True,
    coverage: bool = False,
    coverage_modules: Sequence[str] = (),
    offline: bool = False,
) -> HuntReport:
    """Run Hypothesis bug-hunting (or `--repro` replay) against `<project>/pbt/sut.py`."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)

    eff_max = max_examples if max_examples is not None else manifest.hunt_max_examples
    eff_timeout = timeout_s if timeout_s is not None else manifest.hunt_timeout_s
    eff_py = python_bin if python_bin is not None else manifest.hunt_python
    eff_pkgs = list(packages) if packages else list(manifest.hunt_packages)
    eff_cov = coverage or bool(coverage_modules)

    if eff_py or eff_pkgs:
        with tempfile.TemporaryDirectory(prefix="verleank_hunt_") as tmp:
            tmp_dir = Path(tmp)
            cfg_path = tmp_dir / "config.json"
            out_path = tmp_dir / "report.json"
            started_path = tmp_dir / "started.flag"
            cfg_path.write_text(
                json.dumps(
                    {
                        "project_dir": str(proj_dir),
                        "targets": list(targets) if (targets is not None and len(targets) > 0) else None,
                        "max_examples": eff_max,
                        "timeout_s": eff_timeout,
                        "seed": seed,
                        "repro": repro,
                        "isolate": isolate,
                        "coverage": eff_cov,
                        "coverage_modules": list(coverage_modules),
                        "started_path": str(started_path),
                    }
                ),
                encoding="utf-8",
            )
            env = _hunt_python_env(proj_dir)
            if eff_py:
                cmd = _build_external_driver_cmd(eff_py, eff_pkgs, cfg_path, out_path)
                proc = subprocess.run(
                    cmd,
                    cwd=proj_dir,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
            else:
                # Offline-first uv resolution: succeeds instantly when packages are cached locally
                # (including inside air-gapped sandboxes), falling back online only if uv could not
                # resolve from cache before launching Python.
                cmd_offline = _build_external_driver_cmd(
                    "", eff_pkgs, cfg_path, out_path, offline=True
                )
                proc = subprocess.run(
                    cmd_offline,
                    cwd=proj_dir,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if (
                    (proc.returncode != 0 or not out_path.exists())
                    and not started_path.exists()
                    and not offline
                    and not _env_forces_offline()
                ):
                    cmd_online = _build_external_driver_cmd(
                        "", eff_pkgs, cfg_path, out_path, offline=False
                    )
                    proc = subprocess.run(
                        cmd_online,
                        cwd=proj_dir,
                        env=env,
                        capture_output=True,
                        text=True,
                        check=False,
                    )
            if proc.returncode != 0 or not out_path.exists():
                details = (proc.stdout + "\n" + proc.stderr).strip()
                raise RuntimeError(f"External hunt driver failed (exit {proc.returncode}):\n{details}")
            report = HuntReport.from_dict(json.loads(out_path.read_text(encoding="utf-8")))
    else:
        report = _run_hunt_in_current_env(
            proj_dir,
            targets=targets,
            max_examples=eff_max,
            timeout_s=eff_timeout,
            seed=seed,
            repro=repro,
            isolate=isolate,
            coverage=eff_cov,
            coverage_modules=coverage_modules,
        )

    if save and not repro and report.all_counterexamples:
        saved = save_counterexamples(proj_dir, report.all_counterexamples, merge=True)
        report.saved_path = str(saved.relative_to(proj_dir))
    return report


def _main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--_worker", default=None)
    parser.add_argument("--_project-dir", default=None)
    parser.add_argument("--_coverage", action="store_true")
    parser.add_argument("--_coverage-module", dest="coverage_modules", action="append", default=[])
    parser.add_argument("--_driver", default=None)
    parser.add_argument("--_out", default=None)
    ns = parser.parse_args(argv)

    if ns._worker is not None:
        pdir = Path(ns._project_dir) if ns._project_dir else Path.cwd()
        return _worker_main(
            Path(ns._worker),
            pdir,
            coverage=bool(ns._coverage),
            coverage_modules=ns.coverage_modules,
        )

    if ns._driver is not None:
        cfg = json.loads(Path(ns._driver).read_text(encoding="utf-8"))
        started_raw = cfg.get("started_path")
        if isinstance(started_raw, str) and started_raw:
            Path(started_raw).write_text("1", encoding="utf-8")
        rep = _run_hunt_in_current_env(
            Path(cfg["project_dir"]),
            targets=cfg.get("targets"),
            max_examples=int(cfg.get("max_examples", 300)),
            timeout_s=float(cfg.get("timeout_s", 1.0)),
            seed=cfg.get("seed"),
            repro=bool(cfg.get("repro", False)),
            isolate=bool(cfg.get("isolate", True)),
            coverage=bool(cfg.get("coverage", False)),
            coverage_modules=list(cfg.get("coverage_modules", [])),
        )
        assert ns._out is not None
        Path(ns._out).write_text(rep.to_json(), encoding="utf-8")
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(_main())
