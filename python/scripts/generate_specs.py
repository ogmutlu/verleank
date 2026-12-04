"""Generate Lean 4 specification modules in `lean/GeneratedSpecs/` from `python/benchmarks/*.py`."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
PYTHON_DIR = REPO_ROOT / "python"
BENCH_DIR = PYTHON_DIR / "benchmarks"
OUT_DIR = REPO_ROOT / "lean" / "GeneratedSpecs"

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

from pyspec.transpiler import transpile_file, transpile_verified_file  # noqa: E402

BENCHMARK_MAP: list[tuple[Path, str, str]] = [
    (BENCH_DIR / "isqrt.py", "ISqrt.lean", "GeneratedSpecs.ISqrt"),
    (BENCH_DIR / "binary_search.py", "BinarySearch.lean", "GeneratedSpecs.BinarySearch"),
    (BENCH_DIR / "sort.py", "Sort.lean", "GeneratedSpecs.Sort"),
    (BENCH_DIR / "prefix_sums.py", "PrefixSums.lean", "GeneratedSpecs.PrefixSums"),
    (BENCH_DIR / "py_div_indexing.py", "PyDivIndexing.lean", "GeneratedSpecs.PyDivIndexing"),
    (BENCH_DIR / "graph_reachability.py", "GraphReachability.lean", "GeneratedSpecs.GraphReachability"),
    (BENCH_DIR / "sat_solver.py", "SatSolver.lean", "GeneratedSpecs.SatSolver"),
    (
        PYTHON_DIR / "pyspec" / "transpiler_core.py",
        "TranspilerCore.lean",
        "GeneratedSpecs.TranspilerCore",
    ),
]


def generate_all() -> list[Path]:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []
    for src_path, lean_name, ns in BENCHMARK_MAP:
        transpile = transpile_verified_file if lean_name == "TranspilerCore.lean" else transpile_file
        lean_code = transpile(src_path, namespace=ns, run_stage1=True)
        out_path = OUT_DIR / lean_name
        out_path.write_text(lean_code, encoding="utf-8")
        written.append(out_path)
    return written


if __name__ == "__main__":
    paths = generate_all()
    for p in paths:
        print(f"Generated {p.relative_to(REPO_ROOT)}")
