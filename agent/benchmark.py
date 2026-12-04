"""Native Lean 4.36.0 microbenchmark runner comparing `Impl` vs. naive `Spec` (and CPython)."""

from __future__ import annotations

import shutil
import subprocess
import time
from dataclasses import dataclass

from agent.workspace import TaskWorkspace


@dataclass(frozen=True)
class BenchmarkResult:
    """Measured runtime comparison from a native compiled Lean `task_bench` executable."""

    ran: bool
    passed: bool
    baseline_ns: int = 0
    impl_ns: int = 0
    speedup: float = 0.0
    python_baseline_ns: int | None = None
    speedup_vs_python: float | None = None
    checksum: str = ""
    message: str = ""

    def format_summary(self) -> str:
        if not self.ran:
            return "benchmark skipped (no BenchmarkSpec configured)"
        base_ms = self.baseline_ns / 1_000_000.0
        impl_ms = self.impl_ns / 1_000_000.0
        parts = [
            f"baseline={base_ms:.3f}ms",
            f"impl={impl_ms:.3f}ms",
            f"speedup={self.speedup:.2f}x",
        ]
        if self.python_baseline_ns is not None and self.speedup_vs_python is not None:
            py_ms = self.python_baseline_ns / 1_000_000.0
            parts.append(f"cpython={py_ms:.3f}ms ({self.speedup_vs_python:.2f}x faster)")
        status = "PASS" if self.passed else "FAIL"
        return f"[{status}] " + ", ".join(parts) + (f" ({self.message})" if self.message else "")


def run_benchmark(
    workspace: TaskWorkspace,
    *,
    timeout_s: float = 120.0,
) -> BenchmarkResult:
    """Compile native `task_bench` executable and measure `Impl` vs. `Spec` (and optional CPython)."""
    spec = workspace.task.benchmark
    if spec is None:
        return BenchmarkResult(ran=False, passed=True, message="no benchmark configured")

    lake_bin = shutil.which("lake")
    if lake_bin is None:
        return BenchmarkResult(
            ran=False,
            passed=False,
            message="`lake` executable not found on PATH",
        )

    build_proc = subprocess.run(
        [lake_bin, "build", "task_bench"],
        cwd=workspace.root,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if build_proc.returncode != 0:
        err = (build_proc.stdout + "\n" + build_proc.stderr).strip()
        return BenchmarkResult(
            ran=True,
            passed=False,
            message=f"`lake build task_bench` failed:\n{err}",
        )

    bench_bin = workspace.root / ".lake" / "build" / "bin" / "task_bench"
    if not bench_bin.exists():
        return BenchmarkResult(
            ran=True,
            passed=False,
            message=f"Expected compiled benchmark binary missing: {bench_bin}",
        )

    run_proc = subprocess.run(
        [str(bench_bin)],
        cwd=workspace.root,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if run_proc.returncode != 0:
        err = (run_proc.stdout + "\n" + run_proc.stderr).strip()
        return BenchmarkResult(
            ran=True,
            passed=False,
            message=f"`task_bench` exited with code {run_proc.returncode}:\n{err}",
        )

    baseline_ns: int | None = None
    impl_ns: int | None = None
    checksum = ""
    for raw in run_proc.stdout.splitlines():
        line = raw.strip()
        if line.startswith("BASELINE_NS:"):
            baseline_ns = int(line.split(":", 1)[1].strip())
        elif line.startswith("IMPL_NS:"):
            impl_ns = int(line.split(":", 1)[1].strip())
        elif line.startswith("CHECKSUM:"):
            checksum = line.split(":", 1)[1].strip()

    if baseline_ns is None or impl_ns is None:
        return BenchmarkResult(
            ran=True,
            passed=False,
            message=f"Could not parse BASELINE_NS/IMPL_NS from benchmark output:\n{run_proc.stdout}",
        )

    speedup = baseline_ns / max(1, impl_ns)

    py_ns: int | None = None
    speedup_vs_py: float | None = None
    if spec.python_baseline is not None:
        _ = spec.python_baseline()  # warmup
        t0 = time.perf_counter_ns()
        for _ in range(max(1, spec.python_iters)):
            _ = spec.python_baseline()
        t1 = time.perf_counter_ns()
        py_ns = max(1, t1 - t0)
        speedup_vs_py = py_ns / max(1, impl_ns)

    if speedup < spec.min_speedup:
        return BenchmarkResult(
            ran=True,
            passed=False,
            baseline_ns=baseline_ns,
            impl_ns=impl_ns,
            speedup=speedup,
            python_baseline_ns=py_ns,
            speedup_vs_python=speedup_vs_py,
            checksum=checksum,
            message=(
                f"Speedup {speedup:.2f}x is below required minimum {spec.min_speedup:.2f}x "
                "(check algorithmic complexity or unintended Array copies)."
            ),
        )

    return BenchmarkResult(
        ran=True,
        passed=True,
        baseline_ns=baseline_ns,
        impl_ns=impl_ns,
        speedup=speedup,
        python_baseline_ns=py_ns,
        speedup_vs_python=speedup_vs_py,
        checksum=checksum,
        message="ok",
    )
