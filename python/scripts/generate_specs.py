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

from pyspec.transpiler import transpile_file  # noqa: E402

BENCHMARK_MAP: list[tuple[str, str, str]] = [
    ("isqrt.py", "ISqrt.lean", "GeneratedSpecs.ISqrt"),
    ("binary_search.py", "BinarySearch.lean", "GeneratedSpecs.BinarySearch"),
    ("sort.py", "Sort.lean", "GeneratedSpecs.Sort"),
    ("prefix_sums.py", "PrefixSums.lean", "GeneratedSpecs.PrefixSums"),
    ("py_div_indexing.py", "PyDivIndexing.lean", "GeneratedSpecs.PyDivIndexing"),
    ("graph_reachability.py", "GraphReachability.lean", "GeneratedSpecs.GraphReachability"),
]


def generate_all() -> list[Path]:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []
    for py_name, lean_name, ns in BENCHMARK_MAP:
        src_path = BENCH_DIR / py_name
        lean_code = transpile_file(src_path, namespace=ns, run_stage1=True)
        out_path = OUT_DIR / lean_name
        out_path.write_text(lean_code, encoding="utf-8")
        written.append(out_path)
    return written


if __name__ == "__main__":
    paths = generate_all()
    for p in paths:
        print(f"Generated {p.relative_to(REPO_ROOT)}")
