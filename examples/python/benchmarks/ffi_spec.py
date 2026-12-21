"""FFI export bundle for the 6 example benchmarks (`examples/lean/Benchmarks/FFIExports.lean`)."""

from __future__ import annotations

from pathlib import Path

from pyspec.ffi_gen import FFIFuncSpec, FFIModuleSpec

REPO_ROOT = Path(__file__).resolve().parent.parent.parent.parent
EXAMPLES_LEAN_DIR = REPO_ROOT / "examples" / "lean"

BENCHMARKS_FFI_SPEC = FFIModuleSpec(
    module_name="verleank_benchmarks",
    lean_module="Benchmarks.FFIExports",
    lean_imports=(
        "Benchmarks.ISqrt.Impl",
        "Benchmarks.BinarySearch.Impl",
        "Benchmarks.Sort.Impl",
        "Benchmarks.PrefixSums.Impl",
        "Benchmarks.PyDivIndexing.Spec",
        "Benchmarks.PyDivIndexing.Impl",
        "Benchmarks.PyDivIndexing.Proof",
        "Benchmarks.GraphReachability.Spec",
        "Benchmarks.GraphReachability.Impl",
    ),
    funcs=(
        FFIFuncSpec(
            py_name="isqrt",
            lean_fn="Benchmarks.ISqrt.isqrtImpl",
            params=(("n", "nat"),),
            ret_type="nat",
            c_export_name="verleank_isqrt",
            doc="Verified O(log n) floor integer square root.",
        ),
        FFIFuncSpec(
            py_name="binary_search",
            lean_fn="Benchmarks.BinarySearch.binarySearchImpl",
            params=(("a", "list[int]"), ("target", "int")),
            ret_type="Optional[nat]",
            c_export_name="verleank_binary_search",
            doc="Verified O(log n) lower-bound binary search on a sorted list (Sorted enforced in Python FFI wrapper).",
            py_pre_expr="all(a[i] <= a[i + 1] for i in range(len(a) - 1))",
        ),
        FFIFuncSpec(
            py_name="sort",
            lean_fn="Benchmarks.Sort.sortImpl",
            params=(("a", "list[int]"),),
            ret_type="list[int]",
            c_export_name="verleank_sort",
            doc="Verified in-place Perceus array sort satisfying Sorted and Perm.",
        ),
        FFIFuncSpec(
            py_name="prefix_sums",
            lean_fn="Benchmarks.PrefixSums.prefixSumsImpl",
            params=(("a", "list[int]"),),
            ret_type="list[int]",
            c_export_name="verleank_prefix_sums",
            doc="Verified O(n) running prefix sums.",
        ),
        FFIFuncSpec(
            py_name="max_window_sum",
            lean_fn="Benchmarks.PrefixSums.maxWindowSumImpl",
            params=(("a", "list[int]"), ("k", "nat")),
            ret_type="Optional[int]",
            c_export_name="verleank_max_window_sum",
            doc="Verified O(n) sliding-window maximum sum over windows of length k.",
        ),
        FFIFuncSpec(
            py_name="py_transform",
            lean_fn="Benchmarks.FFIExports.verleankPyTransform",
            params=(("xs", "list[int]"), ("d", "int")),
            ret_type="Optional[list[int]]",
            c_export_name="verleank_py_transform",
            doc="Verified UInt64-accelerated total transform_with_tail returning None on empty list or d == 0.",
        ),
        FFIFuncSpec(
            py_name="reach",
            lean_fn="Benchmarks.GraphReachability.reachImpl",
            params=(("g", "Graph"), ("src", "nat"), ("dst", "nat")),
            ret_type="bool",
            c_export_name="verleank_reach",
            doc="Verified O(V + E) DFS reachability over directed graphs.",
        ),
    ),
)
