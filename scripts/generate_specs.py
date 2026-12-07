"""Generate Lean 4 modules from `core/python/pyspec/transpiler_core.py` and `examples/python/benchmarks/*.py`."""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
CORE_PY_DIR = REPO_ROOT / "core" / "python"
BENCH_DIR = REPO_ROOT / "examples" / "python" / "benchmarks"
CORE_LEAN_DIR = REPO_ROOT / "core" / "lean"
EXAMPLES_GEN_DIR = REPO_ROOT / "examples" / "lean" / "GeneratedSpecs"

if str(CORE_PY_DIR) not in sys.path:
    sys.path.insert(0, str(CORE_PY_DIR))

from pyspec.ffi_gen import generate_lean_exports  # noqa: E402
from pyspec.transpiler import transpile_file  # noqa: E402
from pyspec.transpiler_native import transpiler_ffi_spec  # noqa: E402

SPEC_TARGETS: list[tuple[Path, Path, str]] = [
    (
        CORE_PY_DIR / "pyspec" / "transpiler_core.py",
        CORE_LEAN_DIR / "TranspilerCore.lean",
        "TranspilerCore",
    ),
    (BENCH_DIR / "isqrt.py", EXAMPLES_GEN_DIR / "ISqrt.lean", "GeneratedSpecs.ISqrt"),
    (
        BENCH_DIR / "binary_search.py",
        EXAMPLES_GEN_DIR / "BinarySearch.lean",
        "GeneratedSpecs.BinarySearch",
    ),
    (BENCH_DIR / "sort.py", EXAMPLES_GEN_DIR / "Sort.lean", "GeneratedSpecs.Sort"),
    (
        BENCH_DIR / "prefix_sums.py",
        EXAMPLES_GEN_DIR / "PrefixSums.lean",
        "GeneratedSpecs.PrefixSums",
    ),
    (
        BENCH_DIR / "py_div_indexing.py",
        EXAMPLES_GEN_DIR / "PyDivIndexing.lean",
        "GeneratedSpecs.PyDivIndexing",
    ),
    (
        BENCH_DIR / "graph_reachability.py",
        EXAMPLES_GEN_DIR / "GraphReachability.lean",
        "GeneratedSpecs.GraphReachability",
    ),
]


def generate_all() -> list[Path]:
    written: list[Path] = []
    for src_path, out_path, ns in SPEC_TARGETS:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        lean_code = transpile_file(src_path, namespace=ns, run_stage1=True)
        out_path.write_text(lean_code, encoding="utf-8")
        written.append(out_path)
    transpiler_ffi_path = CORE_LEAN_DIR / "FFI" / "Transpiler.lean"
    transpiler_ffi_path.write_text(generate_lean_exports(transpiler_ffi_spec()), encoding="utf-8")
    written.append(transpiler_ffi_path)
    return written


if __name__ == "__main__":
    paths = generate_all()
    for p in paths:
        print(f"Generated {p.relative_to(REPO_ROOT)}")
