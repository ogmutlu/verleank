"""Hypothesis PBT tests for `pyspec.predicates`, `pyspec.pbt`, and mixed executable/`Prop` contracts."""

from __future__ import annotations

from hypothesis import strategies as st

from pyspec.decorators import ensures, requires, strategy
from pyspec.logic import MathSet, Multiset, Prop, Seq, exists, forall, iff, implies
from pyspec.pbt import check_differential, check_function
from pyspec.predicates import (
    all_unique,
    count_p,
    eq_outside,
    exists_in_range,
    first_index_of,
    forall_in_range,
    max_range,
    min_range,
    partitioned,
    perm,
    same_elems,
    sorted_list,
    sorted_range,
    strictly_sorted,
    sum_range,
)


def test_pbt_passes_valid_naive_isqrt() -> None:
    @strategy(n=st.integers(min_value=0, max_value=500))
    @requires(lambda n: n >= 0, label="nonneg")
    @ensures(lambda n, r: r * r <= n and n < (r + 1) * (r + 1), label="floor_sqrt")
    def isqrt_naive(n: int) -> int:
        r = 0
        while (r + 1) * (r + 1) <= n:
            r += 1
        return r

    report = check_function(isqrt_naive, max_examples=80)
    assert report.passed, report.failure_message
    assert report.examples_tested > 0
    assert report.executed_requires == 1
    assert report.executed_ensures == 1
    assert report.skipped_prop_requires == []
    assert report.skipped_prop_ensures == []


def test_pbt_catches_buggy_naive_spec() -> None:
    @strategy(n=st.integers(min_value=0, max_value=100))
    @requires(lambda n: n >= 0)
    @ensures(lambda n, r: r * r <= n and n < (r + 1) * (r + 1), label="floor_sqrt")
    def buggy_isqrt(n: int) -> int:
        return n // 2  # wrong for n = 1, 2, 9, ...

    report = check_function(buggy_isqrt, max_examples=50)
    assert not report.passed
    assert report.failure_message is not None
    assert "floor_sqrt" in report.failure_message


def test_pbt_executes_bool_clauses_and_reports_skipped_prop_clauses() -> None:
    @ensures(lambda xs, res: sorted_list(res) and perm(res, xs), label="sorted_and_perm")
    @ensures(
        lambda xs, res: forall(
            int,
            lambda v: iff(
                exists(int, lambda i: 0 <= i < len(res) and res[i] == v),
                exists(int, lambda j: 0 <= j < len(xs) and xs[j] == v),
            ),
        ),
        label="unbounded_membership_prop",
    )
    def sort_naive(xs: list[int]) -> list[int]:
        out = xs.copy()
        out.sort()
        return out

    report = check_function(sort_naive, max_examples=60)
    assert report.passed, report.failure_message
    assert report.executed_ensures == 1
    assert report.skipped_prop_ensures == ["unbounded_membership_prop"]


def test_pbt_preserves_original_input_against_in_place_mutation() -> None:
    @ensures(lambda xs, res: sorted_list(res) and perm(res, xs))
    def sort_mutating_arg(xs: list[int]) -> list[int]:
        xs.sort()
        return xs

    report = check_function(sort_mutating_arg, max_examples=50)
    assert report.passed, report.failure_message


def test_pbt_differential_catches_mismatch_and_accepts_equivalent() -> None:
    def naive_search(xs: list[int], target: int) -> int | None:
        return first_index_of(xs, target)

    def fast_bsearch(xs: list[int], target: int) -> int | None:
        lo = 0
        hi = len(xs)
        while lo < hi:
            mid = lo + (hi - lo) // 2
            if xs[mid] < target:
                lo = mid + 1
            else:
                hi = mid
        if lo < len(xs) and xs[lo] == target:
            return lo
        return None

    sorted_lists = st.lists(st.integers(-20, 20), max_size=15).map(sorted)
    ok_report = check_differential(
        naive_search,
        fast_bsearch,
        arg_strategies={"xs": sorted_lists, "target": st.integers(-25, 25)},
        max_examples=80,
    )
    assert ok_report.passed, ok_report.failure_message

    def buggy_bsearch(xs: list[int], target: int) -> int | None:
        return None

    fail_report = check_differential(
        naive_search,
        buggy_bsearch,
        arg_strategies={"xs": sorted_lists, "target": st.integers(-5, 5)},
        max_examples=80,
    )
    assert not fail_report.passed


def test_predicates_and_logic_containers_sanity() -> None:
    xs = [1, 3, 3, 5]
    assert sorted_list(xs)
    assert not strictly_sorted(xs)
    assert sorted_range(xs, 1, 3)
    assert partitioned([1, 2, 5, 4], 0, 2, 4)
    assert perm([1, 2, 2], [2, 1, 2])
    assert not perm([1, 2], [1, 1])
    assert all_unique([1, 2, 3])
    assert not all_unique([1, 2, 1])
    assert same_elems([1, 2, 2], [2, 1])
    assert eq_outside([1, 99, 3], [1, 2, 3], 1, 2)
    assert sum_range([10, 20, 30], 1, 3) == 50
    assert sum_range([10, 20], 5, 2) == 0
    assert max_range([3, -1, 7, 2], 0, 4) == 7
    assert min_range([3, -1, 7, 2], 0, 4) == -1
    assert max_range([], 0, 0) is None
    assert count_p(lambda x: x > 2, [1, 3, 5, 2], 0, 4) == 2
    assert exists_in_range([1, 2, 3], 0, 3, lambda x: x == 2)
    assert forall_in_range([2, 4, 6], 0, 3, lambda x: x % 2 == 0)
    assert first_index_of([5, 2, 2, 9], 2) == 1
    assert first_index_of([5, 2], 9) is None

    assert Multiset.of([1, 2, 1]) == Multiset.of([1, 1, 2])
    assert MathSet.of([1, 2, 2]) == MathSet.of([2, 1])
    assert Seq.of([1, 2, 3])[1:3] == Seq.of([2, 3])
    assert implies(False, False) is True
    assert isinstance(implies(True, Prop("P")), Prop)
    assert iff(True, True) is True
    assert isinstance(iff(Prop("P"), True), Prop)
