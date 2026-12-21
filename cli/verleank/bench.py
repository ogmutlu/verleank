"""Verified performance benchmarking and optimization loop (`verleank bench`).

Benchmarks compiled verified implementations (`dist/<pkg>_ffi.py` + raw `_NATIVE` kernel)
against untrusted SUTs (`pbt/bench.py`, `pbt/sut.py`) or Python `@oracle`s with:
- Multi-scenario workloads (`bench_cases_<target>()` or `bench_args_<target>()`)
- Per-case `SIGKILL` timeout isolation (so SUT hangs report `TIMEOUT` -> `∞x` speedup)
- Pre-timing output equivalence checks (never times a broken draft silently)
- Adaptive warmup + batching + `gc.disable()` with median (p50), p95, min, IQR stats
- Separate wrapper vs raw-native timing to distinguish kernel cost from Python glue
- Verified-only baseline persistence (`.verleank/bench_baseline.json`) and `--check` gates
- Optional `--asm` inspection of release Rust assembly (div/SIMD instruction summary)
"""

from __future__ import annotations

import argparse
import gc
import importlib.util
import json
import math
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Sequence
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from types import ModuleType
from typing import Any

from verleank.manifest import (
    ProjectManifest,
    TargetSpec,
    ffi_source_hash,
    load_locks,
    load_manifest,
    rust_ffi_source_hash,
    verify_ffi_artifact_locks,
    verify_locks,
)
from verleank.pbt_runner import _python_env, python_runner_cmd
from verleank.rust_ffi import _pyo3_build_env
from verleank.scaffold import PLACEHOLDER_MARKER, has_scaffold_marker
from verleank.scanner import scan_banned_constructs, validate_rust_crate_policy


class BenchError(RuntimeError):
    """Raised when `verleank bench` cannot run due to missing artifacts or unverified state."""


@dataclass(frozen=True)
class TimingStats:
    """Statistical timing summary (milliseconds per single call)."""

    median_ms: float
    min_ms: float
    p95_ms: float
    iqr_ms: float
    samples: int
    batch_size: int
    timed_out: bool = False
    error: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "median_ms": self.median_ms,
            "min_ms": self.min_ms,
            "p95_ms": self.p95_ms,
            "iqr_ms": self.iqr_ms,
            "samples": self.samples,
            "batch_size": self.batch_size,
            "timed_out": self.timed_out,
            "error": self.error,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> TimingStats:
        return cls(
            median_ms=float(d.get("median_ms", 0.0)),
            min_ms=float(d.get("min_ms", 0.0)),
            p95_ms=float(d.get("p95_ms", 0.0)),
            iqr_ms=float(d.get("iqr_ms", 0.0)),
            samples=int(d.get("samples", 0)),
            batch_size=int(d.get("batch_size", 1)),
            timed_out=bool(d.get("timed_out", False)),
            error=str(d.get("error", "")),
        )


@dataclass
class ScenarioBenchResult:
    """Benchmark comparison for a single `(target, scenario)` workload."""

    target: str
    scenario: str
    verified_wrapper: TimingStats
    verified_raw: TimingStats | None = None
    sut: TimingStats | None = None
    sut_label: str = ""
    output_matched: bool | None = None
    mismatch_detail: str = ""
    baseline_wrapper_ms: float | None = None
    baseline_raw_ms: float | None = None

    @property
    def speedup_vs_sut(self) -> float | None:
        if self.sut is None or self.verified_wrapper.timed_out or self.verified_wrapper.error:
            return None
        if self.sut.timed_out:
            return math.inf
        if self.sut.error or self.verified_wrapper.median_ms <= 0.0:
            return None
        return self.sut.median_ms / self.verified_wrapper.median_ms

    @property
    def raw_speedup_vs_sut(self) -> float | None:
        if self.sut is None or self.verified_raw is None:
            return None
        if self.verified_raw.timed_out or self.verified_raw.error:
            return None
        if self.sut.timed_out:
            return math.inf
        if self.sut.error or self.verified_raw.median_ms <= 0.0:
            return None
        return self.sut.median_ms / self.verified_raw.median_ms

    @property
    def wrapper_overhead_ms(self) -> float | None:
        if self.verified_raw is None:
            return None
        if self.verified_wrapper.timed_out or self.verified_raw.timed_out:
            return None
        return max(0.0, self.verified_wrapper.median_ms - self.verified_raw.median_ms)

    @property
    def speedup_vs_baseline(self) -> float | None:
        if self.baseline_wrapper_ms is None or self.verified_wrapper.median_ms <= 0.0:
            return None
        return self.baseline_wrapper_ms / self.verified_wrapper.median_ms

    def to_dict(self) -> dict[str, Any]:
        sv = self.speedup_vs_sut
        rsv = self.raw_speedup_vs_sut
        return {
            "target": self.target,
            "scenario": self.scenario,
            "verified_wrapper": self.verified_wrapper.to_dict(),
            "verified_raw": self.verified_raw.to_dict() if self.verified_raw is not None else None,
            "sut": self.sut.to_dict() if self.sut is not None else None,
            "sut_label": self.sut_label,
            "output_matched": self.output_matched,
            "mismatch_detail": self.mismatch_detail,
            "speedup_vs_sut": "inf" if (sv is not None and math.isinf(sv)) else sv,
            "raw_speedup_vs_sut": "inf" if (rsv is not None and math.isinf(rsv)) else rsv,
            "wrapper_overhead_ms": self.wrapper_overhead_ms,
            "baseline_wrapper_ms": self.baseline_wrapper_ms,
            "baseline_raw_ms": self.baseline_raw_ms,
            "speedup_vs_baseline": self.speedup_vs_baseline,
        }


@dataclass
class TargetBenchSummary:
    """Aggregate benchmark summary for a single target across all its scenarios."""

    target: str
    geomean_vs_sut: float | None = None
    geomean_raw_vs_sut: float | None = None
    geomean_vs_baseline: float | None = None
    min_speedup_goal: float | None = None
    goal_passed: bool | None = None
    timeout_wins: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "target": self.target,
            "geomean_vs_sut": self.geomean_vs_sut,
            "geomean_raw_vs_sut": self.geomean_raw_vs_sut,
            "geomean_vs_baseline": self.geomean_vs_baseline,
            "min_speedup_goal": self.min_speedup_goal,
            "goal_passed": self.goal_passed,
            "timeout_wins": self.timeout_wins,
        }


@dataclass(frozen=True)
class AsmReport:
    """Release assembly inspection summary for a single Rust target."""

    target: str
    symbol: str
    instruction_count: int
    has_div: bool
    has_simd: bool
    asm_snippet: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "target": self.target,
            "symbol": self.symbol,
            "instruction_count": self.instruction_count,
            "has_div": self.has_div,
            "has_simd": self.has_simd,
            "asm_snippet": self.asm_snippet,
        }


@dataclass
class BenchReport:
    """Full `verleank bench` execution report."""

    project_name: str
    origin: str
    verified: bool
    verify_reason: str
    results: list[ScenarioBenchResult] = field(default_factory=list)
    summaries: list[TargetBenchSummary] = field(default_factory=list)
    asm_reports: list[AsmReport] = field(default_factory=list)
    baseline_saved: bool = False
    baseline_path: str = ""

    @property
    def check_passed(self) -> bool:
        if not self.verified:
            return False
        if not self.results:
            return False
        for r in self.results:
            if r.verified_wrapper.timed_out or r.verified_wrapper.error:
                return False
            if r.output_matched is False:
                return False
        for s in self.summaries:
            if s.goal_passed is False:
                return False
        return True

    def to_dict(self) -> dict[str, Any]:
        return {
            "project": self.project_name,
            "origin": self.origin,
            "verified": self.verified,
            "verify_reason": self.verify_reason,
            "check_passed": self.check_passed,
            "baseline_saved": self.baseline_saved,
            "baseline_path": self.baseline_path,
            "results": [r.to_dict() for r in self.results],
            "summaries": [s.to_dict() for s in self.summaries],
            "asm": [a.to_dict() for a in self.asm_reports],
        }

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), indent=2) + "\n"

    def format_text(self) -> str:
        badge = "[VERIFIED]" if self.verified else "[UNVERIFIED]"
        header = f"verleank bench {badge}: {self.project_name} ({self.origin})"
        lines = [header, "=" * len(header), f"Status: {self.verify_reason}"]
        if not self.results:
            lines.append("  (no benchmark scenarios ran)")
        for r in self.results:
            lines.append("")
            lines.append(f"  {r.target} / {r.scenario}")
            if r.output_matched is False:
                lines.append(f"    [MISMATCH] {r.mismatch_detail}")
            if r.sut is not None:
                lbl = r.sut_label or "SUT"
                if r.sut.timed_out:
                    lines.append(f"    {lbl:<18} TIMEOUT (killed via SIGKILL)")
                elif r.sut.error:
                    lines.append(f"    {lbl:<18} ERROR ({r.sut.error})")
                else:
                    lines.append(
                        f"    {lbl:<18} {r.sut.median_ms:.4f} ms  "
                        f"(min {r.sut.min_ms:.4f}, p95 {r.sut.p95_ms:.4f}, batch={r.sut.batch_size})"
                    )
            vw = r.verified_wrapper
            if vw.timed_out:
                lines.append("    verified (wrap)    TIMEOUT")
            elif vw.error:
                lines.append(f"    verified (wrap)    ERROR ({vw.error})")
            else:
                tags: list[str] = []
                sv = r.speedup_vs_sut
                if sv is not None:
                    tags.append("∞x vs SUT" if math.isinf(sv) else f"{sv:.2f}x vs SUT")
                sb = r.speedup_vs_baseline
                if sb is not None:
                    pct = (1.0 - (1.0 / sb)) * 100.0
                    sign = "-" if pct >= 0 else "+"
                    tags.append(f"{sign}{abs(pct):.1f}% ({sb:.2f}x vs baseline)")
                tag_str = f"  [{', '.join(tags)}]" if tags else ""
                lines.append(
                    f"    {'verified (wrap)':<18} {vw.median_ms:.4f} ms  "
                    f"(min {vw.min_ms:.4f}, p95 {vw.p95_ms:.4f}, batch={vw.batch_size}){tag_str}"
                )
            vr = r.verified_raw
            if vr is not None and not vr.timed_out and not vr.error:
                ov = r.wrapper_overhead_ms
                ov_str = f", +{ov:.4f} ms wrap" if ov is not None else ""
                rsv = r.raw_speedup_vs_sut
                rsv_str = (
                    f", {'∞x' if math.isinf(rsv) else f'{rsv:.2f}x'} raw vs SUT"
                    if rsv is not None
                    else ""
                )
                lines.append(
                    f"    {'verified (raw)':<18} {vr.median_ms:.4f} ms  "
                    f"(min {vr.min_ms:.4f}, p95 {vr.p95_ms:.4f}{ov_str}{rsv_str})"
                )

        if self.summaries:
            lines.append("")
            lines.append("Summary (geometric mean across finite SUT scenarios):")
            for s in self.summaries:
                parts: list[str] = []
                if s.geomean_vs_sut is not None:
                    parts.append(f"wrap={s.geomean_vs_sut:.2f}x vs SUT")
                if s.geomean_raw_vs_sut is not None:
                    parts.append(f"raw={s.geomean_raw_vs_sut:.2f}x vs SUT")
                if s.timeout_wins > 0:
                    parts.append(f"+{s.timeout_wins} SUT timeout win(s)")
                if s.geomean_vs_baseline is not None:
                    parts.append(f"{s.geomean_vs_baseline:.2f}x vs baseline")
                if s.min_speedup_goal is not None:
                    verdict = "PASS" if s.goal_passed is True else "FAIL"
                    parts.append(f"goal >= {s.min_speedup_goal:.2f}x [{verdict}]")
                lines.append(f"  - {s.target}: {', '.join(parts) if parts else 'timed (no SUT)'}")

        if self.asm_reports:
            lines.append("")
            lines.append("Release Assembly Summary:")
            for a in self.asm_reports:
                flags = []
                flags.append("DIV/REM present" if a.has_div else "no DIV/REM")
                flags.append("SIMD vector ops" if a.has_simd else "scalar only")
                lines.append(
                    f"  - {a.target} ({a.symbol}): {a.instruction_count} insns ({', '.join(flags)})"
                )
                for ln in a.asm_snippet.splitlines()[:45]:
                    lines.append(f"      {ln}")

        if self.baseline_saved and self.baseline_path:
            lines.append("")
            lines.append(f"Saved verified baseline to {self.baseline_path}")
        return "\n".join(lines)


def baseline_path(project_dir: Path) -> Path:
    return project_dir / ".verleank" / "bench_baseline.json"


def load_baseline(project_dir: Path) -> dict[str, dict[str, float | None]]:
    bp = baseline_path(project_dir)
    if not bp.exists():
        return {}
    raw = json.loads(bp.read_text(encoding="utf-8"))
    results = raw.get("results", {})
    return results if isinstance(results, dict) else {}


def save_baseline(project_dir: Path, results: Sequence[ScenarioBenchResult]) -> Path:
    bp = baseline_path(project_dir)
    bp.parent.mkdir(parents=True, exist_ok=True)
    existing = load_baseline(project_dir)
    for r in results:
        if r.verified_wrapper.timed_out or r.verified_wrapper.error:
            continue
        key = f"{r.target}/{r.scenario}"
        existing[key] = {
            "wrapper_ms": r.verified_wrapper.median_ms,
            "raw_ms": (
                r.verified_raw.median_ms
                if (r.verified_raw is not None and not r.verified_raw.timed_out and not r.verified_raw.error)
                else None
            ),
            "sut_ms": (
                r.sut.median_ms
                if (r.sut is not None and not r.sut.timed_out and not r.sut.error)
                else None
            ),
        }
    payload = {
        "version": 1,
        "saved_at": datetime.now(timezone.utc).isoformat(),
        "results": dict(sorted(existing.items())),
    }
    bp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return bp


def check_verified_ffi_state(proj_dir: Path, manifest: ProjectManifest) -> tuple[bool, str]:
    """Check whether `dist/` corresponds to the current verified implementation and locked specs."""
    wrapper = proj_dir / "dist" / f"{manifest.safe_pkg_name}_ffi.py"
    if not wrapper.exists():
        return False, f"Missing FFI drop-in `{wrapper.relative_to(proj_dir)}` (run `verleank ffi`)."

    try:
        locks = load_locks(proj_dir)
    except FileNotFoundError:
        return False, "Missing `.verleank/locks.json` (run `verleank sync` + `verleank ffi`)."

    lock_errs = verify_locks(proj_dir, locks)
    if lock_errs:
        return False, f"Locked spec/bench file modified: {lock_errs[0]}"

    if not locks.ffi_artifacts or locks.ffi_impl_sha256 is None or locks.ffi_impl_sha256 == "":
        return False, "FFI artifacts are not locked in `.verleank/locks.json` (run `verleank ffi`)."

    art_errs = verify_ffi_artifact_locks(proj_dir, locks)
    if art_errs:
        return False, f"FFI artifact mismatch: {art_errs[0]}"

    if manifest.is_rust_project:
        rust_dir = proj_dir / "rust"
        if rust_ffi_source_hash(rust_dir) != locks.ffi_impl_sha256:
            return False, "`rust/src/` changed since `verleank ffi` (stale binary)."
        rust_viol = validate_rust_crate_policy(rust_dir, allow_todo=False)
        if rust_viol:
            return False, f"Safe-Rust policy violation ({rust_viol[0].rule})."
    else:
        lean_dir = proj_dir / "lean"
        if ffi_source_hash(manifest, lean_dir) != locks.ffi_impl_sha256:
            return False, "Lean implementation changed since `verleank ffi` (stale binary)."

    proof_path = proj_dir / "lean" / "Proof.lean"
    if not proof_path.exists():
        return False, "Missing `lean/Proof.lean`."
    proof_src = proof_path.read_text(encoding="utf-8")
    if has_scaffold_marker(proof_src, PLACEHOLDER_MARKER):
        return False, "`lean/Proof.lean` still contains unfinished placeholder stub."
    proof_viol = scan_banned_constructs(proof_src, "lean/Proof.lean")
    if proof_viol:
        return False, f"Banned construct in `lean/Proof.lean` (L{proof_viol[0].line}:{proof_viol[0].rule})."

    return True, "FFI artifacts match verified sources, locked specs, and clean Proof.lean."


def _geomean(values: Sequence[float]) -> float | None:
    finite = [v for v in values if v > 0.0 and math.isfinite(v)]
    if not finite:
        return None
    return math.exp(sum(math.log(v) for v in finite) / len(finite))


# ---------------------------------------------------------------------------
# Release assembly inspection (`--asm`) for Rust crates
# ---------------------------------------------------------------------------

_DIV_INSN_RE = re.compile(r"^\s+(?:i?div[bwlq]?|udiv|sdiv)\b", re.MULTILINE)
_SIMD_INSN_RE = re.compile(
    r"^\s+(?:v?(?:padd|psub|pmul|movdqu|movdqa|movaps|movups|pshuf|pack|punpck|gather)[a-z0-9]*)\b|\b(?:xmm|ymm|zmm)\d+\b",
    re.MULTILINE,
)


def inspect_rust_asm(
    proj_dir: Path,
    manifest: ProjectManifest,
    target_names: Sequence[str],
    *,
    native_cpu: bool = False,
    timeout_s: float = 180.0,
) -> list[AsmReport]:
    """Compile the Rust crate with `--emit=asm` and extract per-target instruction summaries."""
    if not manifest.is_rust_project:
        return []
    cargo_bin = shutil.which("cargo")
    if cargo_bin is None:
        raise BenchError("`cargo` executable not found on PATH for `--asm`.")

    rust_dir = proj_dir / "rust"
    crate = manifest.rust_crate_name
    env = _pyo3_build_env(native_cpu=native_cpu or manifest.bench_native_cpu)
    flags = env.get("RUSTFLAGS", "").strip()
    env["RUSTFLAGS"] = f"{flags} -C opt-level=3 -C codegen-units=1".strip()

    with tempfile.TemporaryDirectory(prefix="verleank_asm_") as tmp:
        target_dir = Path(tmp) / "target"
        cmd = [
            cargo_bin,
            "rustc",
            "--release",
            "--lib",
            "--manifest-path",
            str(rust_dir / "Cargo.toml"),
            "--target-dir",
            str(target_dir),
            "--",
            "--emit=asm",
        ]
        proc = subprocess.run(
            cmd,
            cwd=rust_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            raise BenchError(f"`cargo rustc --emit=asm` failed:\n{proc.stdout}\n{proc.stderr}")

        s_files = sorted((target_dir / "release").rglob("*.s"))
        if not s_files:
            return []
        asm_text = "\n".join(p.read_text(encoding="utf-8", errors="replace") for p in s_files)

    reports: list[AsmReport] = []
    # Split assembly into symbol blocks delimited by non-local `<sym>:` labels.
    sym_re = re.compile(r"^([A-Za-z0-9_.$]+):\s*$", re.MULTILINE)
    matches = list(sym_re.finditer(asm_text))
    blocks: list[tuple[str, str]] = []
    for idx, m in enumerate(matches):
        sym = m.group(1)
        if sym.startswith(".L"):
            continue
        start = m.start()
        end = len(asm_text)
        for nxt in matches[idx + 1 :]:
            if not nxt.group(1).startswith(".L"):
                end = nxt.start()
                break
        blocks.append((sym, asm_text[start:end]))

    for tname in target_names:
        # Match mangled Rust symbol containing `<crate>` and `<tname>` (prefer shortest exact match)
        cands = [
            (sym, body)
            for sym, body in blocks
            if crate in sym and f"{len(tname)}{tname}" in sym
        ]
        if not cands:
            cands = [(sym, body) for sym, body in blocks if tname in sym]
        if not cands:
            continue
        cands.sort(key=lambda pair: len(pair[0]))
        sym, body = cands[0]
        # Strip assembler metadata directives (`.cfi_*`, `.loc`, `# ...`) for clean reading
        clean_lines: list[str] = []
        insn_count = 0
        for ln in body.splitlines():
            s = ln.strip()
            if not s or s.startswith(".cfi_") or s.startswith(".loc") or s.startswith("#"):
                continue
            if s.startswith(".size") or s.startswith(".p2align") or s.startswith(".section"):
                continue
            clean_lines.append(ln)
            if not s.endswith(":") and not s.startswith("."):
                insn_count += 1
        cleaned = "\n".join(clean_lines)
        reports.append(
            AsmReport(
                target=tname,
                symbol=sym,
                instruction_count=insn_count,
                has_div=bool(_DIV_INSN_RE.search(cleaned)),
                has_simd=bool(_SIMD_INSN_RE.search(cleaned)),
                asm_snippet="\n".join(clean_lines[:80]),
            )
        )
    return reports


# ---------------------------------------------------------------------------
# Isolated worker process (runs inside project's Python / `[hunt].packages` env)
# ---------------------------------------------------------------------------


def _load_py_mod(path: Path, name: str) -> ModuleType:
    sp = importlib.util.spec_from_file_location(name, path)
    if sp is None or sp.loader is None:
        raise ImportError(f"Cannot import {path}")
    mod = importlib.util.module_from_spec(sp)
    sys.modules[name] = mod
    sp.loader.exec_module(mod)
    return mod


def _normalize_output(val: Any) -> Any:
    if hasattr(val, "tolist"):
        return val.tolist()
    if isinstance(val, tuple):
        return tuple(_normalize_output(x) for x in val)
    if isinstance(val, list):
        return [_normalize_output(x) for x in val]
    return val


def _fallback_args_for_target(t: TargetSpec) -> tuple[Any, ...] | None:
    args: list[Any] = []
    for _, ty in t.params:
        c = ty.strip()
        if c in ("int", "Int", "nat", "Nat", "i64", "u64", "usize", "isize", "i32", "u32"):
            args.append(10_000)
        elif c in ("bool", "Bool"):
            args.append(True)
        elif c in ("str", "String"):
            args.append("verleank_benchmark_string")
        elif c in (
            "list[int]",
            "Array Int",
            "Array (Int)",
            "list[nat]",
            "Array Nat",
            "Array (Nat)",
            "&[i64]",
            "&[u64]",
            "Vec<i64>",
            "Vec<u64>",
        ):
            args.append([(i * 17 - 400) for i in range(400)])
        else:
            return None
    return tuple(args)


def _discover_cases(
    proj_dir: Path,
    manifest: ProjectManifest,
    target_names: Sequence[str],
) -> tuple[dict[str, dict[str, tuple[Any, ...]]], dict[str, tuple[str, Any]]]:
    """Load `(cases_by_target, sut_by_target)` from `pbt/bench.py`, `pbt/sut.py`, and `spec/spec.py`."""
    bench_py = proj_dir / "pbt" / "bench.py"
    sut_py = proj_dir / "pbt" / "sut.py"
    spec_py = proj_dir / "spec" / "spec.py"

    bench_mod = _load_py_mod(bench_py, "_vl_bench_mod") if bench_py.exists() else None
    sut_mod = _load_py_mod(sut_py, "_vl_sut_mod") if sut_py.exists() else None
    spec_mod = _load_py_mod(spec_py, "_vl_spec_mod") if spec_py.exists() else None

    target_by_name = {t.name: t for t in manifest.targets}
    cases_by_target: dict[str, dict[str, tuple[Any, ...]]] = {}
    sut_by_target: dict[str, tuple[str, Any]] = {}

    for tname in target_names:
        cases: dict[str, tuple[Any, ...]] = {}
        for mod in (bench_mod, sut_mod):
            if mod is None:
                continue
            cases_fn = getattr(mod, f"bench_cases_{tname}", None)
            if callable(cases_fn):
                raw_cases = cases_fn()
                if isinstance(raw_cases, dict):
                    cases = {str(k): tuple(v) for k, v in raw_cases.items()}
                    break
            args_fn = getattr(mod, f"bench_args_{tname}", None)
            if callable(args_fn):
                cases = {"default": tuple(args_fn())}
                break
        if not cases and tname in target_by_name:
            fb = _fallback_args_for_target(target_by_name[tname])
            if fb is not None:
                cases = {"default": fb}
        if cases:
            cases_by_target[tname] = cases

        ref_entry: tuple[str, Any] | None = None
        for mod, tag in ((bench_mod, "bench_sut"), (sut_mod, "SUT")):
            if mod is None:
                continue
            fn = getattr(mod, f"bench_sut_{tname}", None) or getattr(mod, f"sut_{tname}", None)
            if callable(fn):
                ref_entry = (tag, fn)
                break
        if ref_entry is None and spec_mod is not None and tname in target_by_name:
            ora = target_by_name[tname].effective_oracle
            if ora is not None and callable(getattr(spec_mod, ora, None)):
                ref_entry = (f"oracle ({ora})", getattr(spec_mod, ora))
        if ref_entry is not None:
            sut_by_target[tname] = ref_entry

    return cases_by_target, sut_by_target


def _time_callable(
    fn: Any,
    args: tuple[Any, ...],
    *,
    warmup_ms: float,
    sample_ms: float,
    samples: int,
) -> TimingStats:
    """Measure `fn(*args)` with adaptive warmup, adaptive batching, and GC disabled."""
    # Warmup (at least 3 calls and at least warmup_ms)
    t_warm_start = time.perf_counter()
    warm_calls = 0
    while warm_calls < 3 or (time.perf_counter() - t_warm_start) * 1000.0 < warmup_ms:
        fn(*args)
        warm_calls += 1
        if warm_calls >= 5000:
            break

    # Calibrate batch_size so each sample spans ~target_per_sample_ms (min 2ms, max 25ms)
    target_per_sample_ms = max(2.0, min(25.0, sample_ms / max(1, samples)))
    t0 = time.perf_counter_ns()
    fn(*args)
    single_ns = max(1, time.perf_counter_ns() - t0)
    batch_size = max(1, min(10_000, int((target_per_sample_ms * 1e6) / single_ns)))

    per_call_ms: list[float] = []
    was_enabled = gc.isenabled()
    try:
        for _ in range(max(3, samples)):
            gc.disable()
            try:
                start_ns = time.perf_counter_ns()
                for _ in range(batch_size):
                    fn(*args)
                elapsed_ns = time.perf_counter_ns() - start_ns
            finally:
                if was_enabled:
                    gc.enable()
            per_call_ms.append((elapsed_ns / 1e6) / batch_size)
    finally:
        if was_enabled:
            gc.enable()

    per_call_ms.sort()
    n = len(per_call_ms)
    median_ms = statistics.median(per_call_ms)
    min_ms = per_call_ms[0]
    p95_idx = min(n - 1, max(0, math.ceil(0.95 * n) - 1))
    p95_ms = per_call_ms[p95_idx]
    q1_idx = min(n - 1, max(0, n // 4))
    q3_idx = min(n - 1, max(0, (3 * n) // 4))
    iqr_ms = per_call_ms[q3_idx] - per_call_ms[q1_idx]
    return TimingStats(
        median_ms=median_ms,
        min_ms=min_ms,
        p95_ms=p95_ms,
        iqr_ms=iqr_ms,
        samples=n,
        batch_size=batch_size,
    )


def _worker_list_cases(proj_dir: Path, target_names: Sequence[str]) -> dict[str, Any]:
    manifest = load_manifest(proj_dir)
    cases_by_target, sut_by_target = _discover_cases(proj_dir, manifest, target_names)
    return {
        "cases": {t: list(cs.keys()) for t, cs in cases_by_target.items()},
        "suts": {t: lbl for t, (lbl, _) in sut_by_target.items()},
    }


def _worker_run_one(
    proj_dir: Path,
    target_name: str,
    scenario: str,
    mode: str,  # "wrapper" | "raw" | "sut" | "check_eq"
    warmup_ms: float,
    sample_ms: float,
    samples: int,
) -> dict[str, Any]:
    manifest = load_manifest(proj_dir)
    cases_by_target, sut_by_target = _discover_cases(proj_dir, manifest, [target_name])
    if target_name not in cases_by_target or scenario not in cases_by_target[target_name]:
        return {"error": f"Unknown benchmark scenario {target_name}/{scenario}"}
    args = cases_by_target[target_name][scenario]

    wrapper_path = proj_dir / "dist" / f"{manifest.safe_pkg_name}_ffi.py"
    spec_py = proj_dir / "spec" / "spec.py"

    def _load_wrapper() -> ModuleType:
        w = _load_py_mod(wrapper_path, f"_vl_bench_w_{manifest.safe_pkg_name}")
        if hasattr(w, "use_types") and spec_py.exists():
            w.use_types(_load_py_mod(spec_py, "_vl_bench_spec_types"))
        return w

    if mode == "sut":
        if target_name not in sut_by_target:
            return {"error": "No SUT configured"}
        _, sut_fn = sut_by_target[target_name]
        stats = _time_callable(sut_fn, args, warmup_ms=warmup_ms, sample_ms=sample_ms, samples=samples)
        return {"stats": stats.to_dict()}

    if mode == "wrapper":
        w = _load_wrapper()
        nat_fn = getattr(w, target_name)
        stats = _time_callable(nat_fn, args, warmup_ms=warmup_ms, sample_ms=sample_ms, samples=samples)
        return {"stats": stats.to_dict()}

    if mode == "raw":
        w = _load_wrapper()
        native_mod = getattr(w, "_NATIVE", None)
        if native_mod is None or not hasattr(native_mod, target_name):
            return {"unavailable": True}
        raw_fn = getattr(native_mod, target_name)
        try:
            raw_fn(*args)
        except Exception:  # noqa: BLE001
            return {"unavailable": True}
        stats = _time_callable(raw_fn, args, warmup_ms=warmup_ms, sample_ms=sample_ms, samples=samples)
        return {"stats": stats.to_dict()}

    if mode == "check_eq":
        w = _load_wrapper()
        nat_fn = getattr(w, target_name)
        got = _normalize_output(nat_fn(*args))
        if target_name not in sut_by_target:
            return {"matched": None}
        _, sut_fn = sut_by_target[target_name]
        expected = _normalize_output(sut_fn(*args))
        if got == expected:
            return {"matched": True}
        return {
            "matched": False,
            "detail": f"verified != SUT on {target_name}/{scenario} (got={repr(got)[:120]}, sut={repr(expected)[:120]})",
        }

    return {"error": f"Unknown worker mode: {mode}"}


def _invoke_worker(
    proj_dir: Path,
    payload: dict[str, Any],
    *,
    timeout_s: float,
) -> tuple[dict[str, Any] | None, bool, str]:
    """Run one isolated benchmark worker invocation with hard `SIGKILL` timeout."""
    cmd = [
        *python_runner_cmd(proj_dir),
        "-m",
        "verleank.bench",
        "--_worker",
        json.dumps(payload),
    ]
    env = _python_env(proj_dir)
    try:
        proc = subprocess.run(
            cmd,
            cwd=proj_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return None, True, f"timeout after {timeout_s:.2f}s (SIGKILL)"

    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout).strip()
        last = next((ln.strip() for ln in reversed(err.splitlines()) if ln.strip()), f"exit {proc.returncode}")
        return None, False, last

    marker = "VERLEANK_BENCH_WORKER:"
    line = next(
        (ln[len(marker) :].strip() for ln in proc.stdout.splitlines() if ln.startswith(marker)),
        None,
    )
    if line is None:
        return None, False, "worker produced no JSON payload"
    return json.loads(line), False, ""


def bench_project(
    project_dir: Path,
    *,
    targets: Sequence[str] | None = None,
    samples: int | None = None,
    warmup_ms: float | None = None,
    sample_ms: float | None = None,
    timeout_s: float | None = None,
    compare: bool = False,
    save_as_baseline: bool = False,
    allow_unverified: bool = False,
    show_asm: bool = False,
    native_cpu: bool = False,
) -> BenchReport:
    """Benchmark compiled FFI targets against SUTs/oracles with strict verification gating."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)

    verified, verify_reason = check_verified_ffi_state(proj_dir, manifest)
    if not verified and not allow_unverified:
        raise BenchError(
            f"Refusing to benchmark unverified/stale FFI build ({verify_reason}). "
            "Complete proofs and run `verleank ffi`, or pass `--allow-unverified` for exploratory timing."
        )
    if save_as_baseline and not verified:
        raise BenchError(
            f"Refusing to `--save-baseline` from an [UNVERIFIED] build ({verify_reason})."
        )

    eff_samples = samples if samples is not None else manifest.bench_samples
    eff_warmup = warmup_ms if warmup_ms is not None else manifest.bench_warmup_ms
    eff_sample_ms = sample_ms if sample_ms is not None else manifest.bench_sample_ms
    eff_timeout = timeout_s if timeout_s is not None else manifest.bench_timeout_s

    ffi_targets = [t.name for t in manifest.targets if t.ffi]
    if targets is not None and len(targets) > 0:
        wanted = [t for t in targets if t in ffi_targets]
        missing = [t for t in targets if t not in ffi_targets]
        if missing:
            raise BenchError(f"Unknown or non-FFI target(s): {', '.join(missing)}")
    else:
        wanted = ffi_targets

    if not wanted:
        raise BenchError("No FFI-enabled targets found in `verleank.toml`.")

    # Discovery step (allow generous cold-import timeout e.g. 30s for NumPy import)
    disc, timed_out, err = _invoke_worker(
        proj_dir,
        {"op": "list", "project_dir": str(proj_dir), "targets": wanted},
        timeout_s=max(30.0, eff_timeout),
    )
    if timed_out or disc is None:
        raise BenchError(f"Benchmark scenario discovery failed: {err}")

    cases_map: dict[str, list[str]] = disc.get("cases", {})
    suts_map: dict[str, str] = disc.get("suts", {})
    base_data = load_baseline(proj_dir) if (compare or baseline_path(proj_dir).exists()) else {}

    # Subprocess timeout for a full sample measurement: startup buffer + eff_timeout * samples headroom
    timing_budget_s = max(5.0, eff_timeout * 2.0 + (eff_warmup + eff_sample_ms * 3.0) / 1000.0 + 4.0)
    # Tight timeout for single-call SUT equivalence check (catches hangs fast, plus 5s Python/NumPy import budget)
    # Wait: use a dedicated inner alarm/watchdog or short budget so import doesn't eat timeout!
    eq_timeout_s = max(0.5, eff_timeout) + 2.0

    results: list[ScenarioBenchResult] = []
    for tname in wanted:
        scenarios = cases_map.get(tname, [])
        sut_label = suts_map.get(tname, "")
        for sc in scenarios:
            # 1. Measure verified wrapper
            w_res, w_to, w_err = _invoke_worker(
                proj_dir,
                {
                    "op": "run",
                    "project_dir": str(proj_dir),
                    "target": tname,
                    "scenario": sc,
                    "mode": "wrapper",
                    "warmup_ms": eff_warmup,
                    "sample_ms": eff_sample_ms,
                    "samples": eff_samples,
                },
                timeout_s=timing_budget_s,
            )
            if w_to:
                vw_stats = TimingStats(0.0, 0.0, 0.0, 0.0, 0, 1, timed_out=True, error=w_err)
            elif w_res is None or "stats" not in w_res:
                vw_stats = TimingStats(
                    0.0, 0.0, 0.0, 0.0, 0, 1, error=w_err or str((w_res or {}).get("error", "failed"))
                )
            else:
                vw_stats = TimingStats.from_dict(w_res["stats"])

            # 2. Measure raw `_NATIVE` kernel (when exposed and compatible)
            vr_stats: TimingStats | None = None
            if not vw_stats.timed_out and not vw_stats.error:
                r_res, r_to, r_err = _invoke_worker(
                    proj_dir,
                    {
                        "op": "run",
                        "project_dir": str(proj_dir),
                        "target": tname,
                        "scenario": sc,
                        "mode": "raw",
                        "warmup_ms": eff_warmup,
                        "sample_ms": eff_sample_ms,
                        "samples": eff_samples,
                    },
                    timeout_s=timing_budget_s,
                )
                if not r_to and r_res is not None and "stats" in r_res:
                    vr_stats = TimingStats.from_dict(r_res["stats"])
                elif r_to:
                    vr_stats = TimingStats(0.0, 0.0, 0.0, 0.0, 0, 1, timed_out=True, error=r_err)

            # 3. Check output equivalence + measure SUT (if configured)
            sut_stats: TimingStats | None = None
            out_matched: bool | None = None
            mismatch_detail = ""
            if sut_label:
                eq_res, eq_to, eq_err = _invoke_worker(
                    proj_dir,
                    {
                        "op": "run",
                        "project_dir": str(proj_dir),
                        "target": tname,
                        "scenario": sc,
                        "mode": "check_eq",
                        "warmup_ms": 0.0,
                        "sample_ms": 0.0,
                        "samples": 1,
                    },
                    timeout_s=eq_timeout_s,
                )
                if eq_to:
                    sut_stats = TimingStats(0.0, 0.0, 0.0, 0.0, 0, 1, timed_out=True, error=eq_err)
                elif eq_res is None:
                    sut_stats = TimingStats(0.0, 0.0, 0.0, 0.0, 0, 1, error=eq_err)
                else:
                    matched_val = eq_res.get("matched")
                    if matched_val is False:
                        out_matched = False
                        mismatch_detail = str(eq_res.get("detail", "output mismatch"))
                    elif matched_val is True:
                        out_matched = True
                    # Time the SUT
                    s_res, s_to, s_err = _invoke_worker(
                        proj_dir,
                        {
                            "op": "run",
                            "project_dir": str(proj_dir),
                            "target": tname,
                            "scenario": sc,
                            "mode": "sut",
                            "warmup_ms": eff_warmup,
                            "sample_ms": eff_sample_ms,
                            "samples": eff_samples,
                        },
                        timeout_s=timing_budget_s,
                    )
                    if s_to:
                        sut_stats = TimingStats(0.0, 0.0, 0.0, 0.0, 0, 1, timed_out=True, error=s_err)
                    elif s_res is None or "stats" not in s_res:
                        sut_stats = TimingStats(
                            0.0, 0.0, 0.0, 0.0, 0, 1, error=s_err or str((s_res or {}).get("error", "failed"))
                        )
                    else:
                        sut_stats = TimingStats.from_dict(s_res["stats"])

            base_entry = base_data.get(f"{tname}/{sc}")
            raw_bw = base_entry.get("wrapper_ms") if base_entry is not None else None
            raw_br = base_entry.get("raw_ms") if base_entry is not None else None
            base_w = float(raw_bw) if raw_bw is not None else None
            base_r = float(raw_br) if raw_br is not None else None

            results.append(
                ScenarioBenchResult(
                    target=tname,
                    scenario=sc,
                    verified_wrapper=vw_stats,
                    verified_raw=vr_stats,
                    sut=sut_stats,
                    sut_label=sut_label,
                    output_matched=out_matched,
                    mismatch_detail=mismatch_detail,
                    baseline_wrapper_ms=base_w,
                    baseline_raw_ms=base_r,
                )
            )

    summaries: list[TargetBenchSummary] = []
    for tname in wanted:
        t_res = [r for r in results if r.target == tname]
        if not t_res:
            continue
        wrap_ratios = [r.speedup_vs_sut for r in t_res if r.speedup_vs_sut is not None and math.isfinite(r.speedup_vs_sut)]
        raw_ratios = [r.raw_speedup_vs_sut for r in t_res if r.raw_speedup_vs_sut is not None and math.isfinite(r.raw_speedup_vs_sut)]
        base_ratios = [r.speedup_vs_baseline for r in t_res if r.speedup_vs_baseline is not None and math.isfinite(r.speedup_vs_baseline)]
        to_wins = sum(1 for r in t_res if r.speedup_vs_sut is not None and math.isinf(r.speedup_vs_sut))
        gm_sut = _geomean(wrap_ratios)
        gm_raw = _geomean(raw_ratios)
        gm_base = _geomean(base_ratios)
        goal = manifest.bench_min_speedup.get(tname)
        goal_ok: bool | None = None
        if goal is not None:
            goal_ok = (gm_sut is not None and gm_sut >= goal) or (gm_sut is None and to_wins > 0)
        summaries.append(
            TargetBenchSummary(
                target=tname,
                geomean_vs_sut=gm_sut,
                geomean_raw_vs_sut=gm_raw,
                geomean_vs_baseline=gm_base,
                min_speedup_goal=goal,
                goal_passed=goal_ok,
                timeout_wins=to_wins,
            )
        )

    asm_reports = (
        inspect_rust_asm(proj_dir, manifest, wanted, native_cpu=native_cpu)
        if (show_asm and manifest.is_rust_project)
        else []
    )

    bp_str = ""
    saved = False
    if save_as_baseline:
        bp = save_baseline(proj_dir, results)
        bp_str = str(bp.relative_to(proj_dir))
        saved = True

    return BenchReport(
        project_name=manifest.name,
        origin=f"{manifest.spec_lang}->{manifest.impl_lang}",
        verified=verified,
        verify_reason=verify_reason,
        results=results,
        summaries=summaries,
        asm_reports=asm_reports,
        baseline_saved=saved,
        baseline_path=bp_str,
    )


def _worker_cli() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--_worker", required=True)
    args = parser.parse_args()
    payload = json.loads(args._worker)
    op = payload.get("op")
    proj_dir = Path(payload["project_dir"])
    if op == "list":
        out = _worker_list_cases(proj_dir, payload["targets"])
    elif op == "run":
        out = _worker_run_one(
            proj_dir,
            payload["target"],
            payload["scenario"],
            payload["mode"],
            float(payload.get("warmup_ms", 50.0)),
            float(payload.get("sample_ms", 80.0)),
            int(payload.get("samples", 15)),
        )
    else:
        out = {"error": f"Unknown worker op: {op}"}
    print("VERLEANK_BENCH_WORKER:" + json.dumps(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(_worker_cli())
