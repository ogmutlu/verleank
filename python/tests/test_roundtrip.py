"""End-to-end Phase 2 round-trip tests across all 6 Python benchmark specifications.

Verifies for every benchmark in `python/benchmarks/*.py`:
1. Two-stage checker passes (`ty` Stage 1 + conservative AST Stage 2).
2. `py2lean` output is 100% deterministic and matches `lean/GeneratedSpecs/<Name>.lean`.
3. Strict `SpecCore` / `PyCompat` boundary: only `py_div_indexing.py` imports `PyCompat`.
4. Hypothesis PBT (`pyspec.pbt.check_function`) passes on all executable clauses and
   explicitly reports skipped proof-only (`Prop`) clauses (e.g., `@inductive reachable`).
"""

from __future__ import annotations

import math
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest
from hypothesis import strategies as st

from benchmarks import (
    binary_search,
    graph_reachability,
    isqrt,
    prefix_sums,
    py_div_indexing,
    sort,
)
from pyspec.checker import check_file
from pyspec.decorators import get_metadata
from pyspec.pbt import check_differential, check_function
from pyspec.transpiler import transpile_file

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
BENCH_DIR = REPO_ROOT / "python" / "benchmarks"
GEN_DIR = REPO_ROOT / "lean" / "GeneratedSpecs"

BENCHMARKS: list[tuple[str, str, str, bool]] = [
    ("isqrt.py", "ISqrt.lean", "GeneratedSpecs.ISqrt", False),
    ("binary_search.py", "BinarySearch.lean", "GeneratedSpecs.BinarySearch", False),
    ("sort.py", "Sort.lean", "GeneratedSpecs.Sort", False),
    ("prefix_sums.py", "PrefixSums.lean", "GeneratedSpecs.PrefixSums", False),
    ("py_div_indexing.py", "PyDivIndexing.lean", "GeneratedSpecs.PyDivIndexing", True),
    ("graph_reachability.py", "GraphReachability.lean", "GeneratedSpecs.GraphReachability", False),
    ("sat_solver.py", "SatSolver.lean", "GeneratedSpecs.SatSolver", False),
]


def _bind_contract(spec_fn: Callable[..., Any], impl_fn: Callable[..., Any]) -> Callable[..., Any]:
    """Attach the exact read-only contract metadata of `spec_fn` onto an executable candidate."""
    spec_meta = get_metadata(spec_fn)
    meta = get_metadata(impl_fn)
    meta.requires.extend(spec_meta.requires)
    meta.ensures.extend(spec_meta.ensures)
    meta.strategies.update(spec_meta.strategies)
    return impl_fn


@pytest.mark.parametrize("py_name,lean_name,namespace,expects_pycompat", BENCHMARKS)
def test_benchmark_checker_and_deterministic_transpile(
    py_name: str, lean_name: str, namespace: str, expects_pycompat: bool
) -> None:
    src_path = BENCH_DIR / py_name
    gen_path = GEN_DIR / lean_name

    # Stage 1 (`ty`) + Stage 2 AST checks must succeed cleanly
    check = check_file(src_path, run_stage1=True)
    assert check.ok, f"Checker failed for {py_name}: {[str(e) for e in check.all_errors]}"

    # Transpilation must be deterministic and match the committed Lean spec byte-for-byte
    emitted_1 = transpile_file(src_path, namespace=namespace, run_stage1=True)
    emitted_2 = transpile_file(src_path, namespace=namespace, run_stage1=False)
    assert emitted_1 == emitted_2
    assert gen_path.exists(), f"Missing generated Lean spec: {gen_path}"
    assert emitted_1 == gen_path.read_text(encoding="utf-8")

    # Strict SpecCore / PyCompat import boundary
    assert "import SpecCore" in emitted_1
    if expects_pycompat:
        assert "import PyCompat" in emitted_1
    else:
        assert "import PyCompat" not in emitted_1


def test_pbt_benchmark_1_isqrt_contract() -> None:
    def fast_isqrt(n: int) -> int:
        return math.isqrt(n)

    _bind_contract(isqrt.isqrt, fast_isqrt)
    report = check_function(
        fast_isqrt,
        max_examples=80,
        strategies={"n": st.integers(min_value=0, max_value=10_000)},
    )
    assert report.passed, report.failure_message
    assert report.examples_tested == 80
    assert report.executed_requires == 1
    assert report.executed_ensures == 1
    assert report.skipped_prop_ensures == []


def test_pbt_benchmark_2_binary_search() -> None:
    sorted_strat = st.lists(st.integers(-20, 20), max_size=12).map(sorted)
    report = check_function(
        binary_search.linear_search,
        max_examples=80,
        strategies={"a": sorted_strat, "target": st.integers(-25, 25)},
    )
    assert report.passed, report.failure_message
    assert report.examples_tested == 80
    assert report.executed_requires == 1
    assert report.executed_ensures == 1

    # Also verify O(log n) binary search matches `linear_search` differentially
    def fast_bsearch(a: list[int], target: int) -> int | None:
        lo, hi = 0, len(a)
        while lo < hi:
            mid = (lo + hi) // 2
            if a[mid] < target:
                lo = mid + 1
            else:
                hi = mid
        if lo < len(a) and a[lo] == target:
            return lo
        return None

    diff = check_differential(
        binary_search.linear_search,
        fast_bsearch,
        arg_strategies={"a": sorted_strat, "target": st.integers(-25, 25)},
        max_examples=80,
    )
    assert diff.passed, diff.failure_message


def test_pbt_benchmark_3_sort_contract() -> None:
    def ref_sort(a: list[int]) -> list[int]:
        return sorted(a)

    _bind_contract(sort.sort_array, ref_sort)
    report = check_function(
        ref_sort,
        max_examples=80,
        strategies={"a": st.lists(st.integers(-50, 50), max_size=12)},
    )
    assert report.passed, report.failure_message
    assert report.examples_tested == 80
    assert report.executed_ensures == 1


def test_pbt_benchmark_4_prefix_sums_and_window_max() -> None:
    ps_report = check_function(
        prefix_sums.prefix_sums,
        max_examples=60,
        strategies={"a": st.lists(st.integers(-30, 30), max_size=12)},
    )
    assert ps_report.passed, ps_report.failure_message
    assert ps_report.executed_ensures == 1

    def fast_max_window(a: list[int], k: int) -> int | None:
        if k <= 0 or len(a) < k:
            return None
        cur = sum(a[:k])
        best = cur
        for i in range(1, len(a) - k + 1):
            cur = cur + a[i + k - 1] - a[i - 1]
            if cur > best:
                best = cur
        return best

    diff = check_differential(
        prefix_sums.max_window_sum,
        fast_max_window,
        arg_strategies={
            "a": st.lists(st.integers(-30, 30), min_size=1, max_size=12),
            "k": st.integers(min_value=-2, max_value=14),
        },
        max_examples=80,
    )
    assert diff.passed, diff.failure_message


def test_pbt_benchmark_5_py_div_indexing() -> None:
    report = check_function(
        py_div_indexing.py_transform,
        max_examples=80,
        strategies={
            "xs": st.lists(st.integers(0, 10_000), min_size=1, max_size=12),
            "d": st.integers(min_value=1, max_value=10_000),
        },
    )
    assert report.passed, report.failure_message
    assert report.examples_tested == 80
    assert report.executed_requires == 1

    # Negative inputs also exercise Python floored division & negative indexing cleanly
    assert py_div_indexing.py_transform([-7, 5, -3], 2) == [-4 + 1, 2 + 1, -2 + 1]
    with pytest.raises(IndexError):
        py_div_indexing.py_transform([], 2)
    with pytest.raises(ZeroDivisionError):
        py_div_indexing.py_transform([1, 2], 0)


def test_pbt_benchmark_6_graph_reachability_skips_inductive_prop() -> None:
    def dfs_reach(g: graph_reachability.Graph, src: int, dst: int) -> bool:
        visited: set[int] = set()
        stack: list[int] = [src]
        while stack:
            u = stack.pop()
            if u == dst:
                return True
            if u in visited:
                continue
            visited.add(u)
            if 0 <= u < len(g.adj):
                for nxt in g.adj[u]:
                    if nxt not in visited:
                        stack.append(nxt)
        return False

    _bind_contract(graph_reachability.reach, dfs_reach)

    graph_strat = st.lists(
        st.lists(st.integers(0, 5), max_size=4), min_size=2, max_size=6
    ).map(graph_reachability.Graph)

    report = check_function(
        dfs_reach,
        max_examples=50,
        strategies={
            "g": graph_strat,
            "src": st.integers(0, 5),
            "dst": st.integers(0, 5),
        },
    )
    assert report.passed, report.failure_message
    assert report.examples_tested > 0
    assert report.executed_requires == 1
    # Non-executable `@inductive reachable` postcondition MUST be reported as skipped!
    assert report.executed_ensures == 0
    assert report.skipped_prop_ensures == ["decides_reachable"]
