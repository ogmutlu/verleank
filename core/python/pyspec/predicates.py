"""Executable 1-to-1 Python counterparts to Lean `SpecCore` predicates and aggregations.

Every function in this module matches the exact range and edge-case semantics of its
`SpecCore` counterpart in `lean/SpecCore/`:
- `SpecCore.Order`: `sorted_range`, `sorted_list`, `strictly_sorted_range`, `strictly_sorted`, `partitioned`
- `SpecCore.Bag`: `perm`, `bag_eq`, `all_unique`, `same_elems`
- `SpecCore.Frame`: `same_size`, `eq_outside`
- `SpecCore.Aggregate`: `sum_range`, `count_p`, `max_range`, `min_range`
- `SpecCore.Search`: `exists_in_range`, `forall_in_range`, `first_index_of`
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Sequence
from typing import Optional, TypeVar

T = TypeVar("T")


def _clamp_range(length: int, lo: int, hi: int) -> tuple[int, int]:
    """Clamp half-open `[lo, hi)` to valid non-negative indices within `[0, length]`."""
    start = max(0, lo)
    stop = min(hi, length)
    return start, stop


# --- SpecCore.Order ---


def sorted_range(a: Sequence[int], lo: int, hi: int) -> bool:
    """Mirror of `SpecCore.SortedRange a lo hi`."""
    start, stop = _clamp_range(len(a), lo, hi)
    for i in range(start, stop - 1):
        if a[i] > a[i + 1]:
            return False
    return True


def sorted_list(a: Sequence[int]) -> bool:
    """Mirror of `SpecCore.Sorted a`."""
    return sorted_range(a, 0, len(a))


def strictly_sorted_range(a: Sequence[int], lo: int, hi: int) -> bool:
    """Mirror of `SpecCore.StrictlySortedRange a lo hi`."""
    start, stop = _clamp_range(len(a), lo, hi)
    for i in range(start, stop - 1):
        if a[i] >= a[i + 1]:
            return False
    return True


def strictly_sorted(a: Sequence[int]) -> bool:
    """Mirror of `SpecCore.StrictlySorted a`."""
    return strictly_sorted_range(a, 0, len(a))


def partitioned(a: Sequence[int], lo: int, mid: int, hi: int) -> bool:
    """Mirror of `SpecCore.Partitioned a lo mid hi`."""
    left_lo, left_hi = _clamp_range(len(a), lo, mid)
    right_lo, right_hi = _clamp_range(len(a), mid, hi)
    if left_lo >= left_hi or right_lo >= right_hi:
        return True
    max_left = max(a[left_lo:left_hi])
    min_right = min(a[right_lo:right_hi])
    return max_left <= min_right


# --- SpecCore.Bag ---


def perm(a: Sequence[T], b: Sequence[T]) -> bool:
    """Mirror of `SpecCore.Perm a b` (multiset equality)."""
    if len(a) != len(b):
        return False
    try:
        return Counter(a) == Counter(b)
    except TypeError:
        remaining = list(b)
        for x in a:
            for idx, y in enumerate(remaining):
                if x == y:
                    remaining.pop(idx)
                    break
            else:
                return False
        return True


def bag_eq(a: Sequence[T], b: Sequence[T]) -> bool:
    """Mirror of `SpecCore.BagEq a b`."""
    return perm(a, b)


def all_unique(a: Sequence[T]) -> bool:
    """Mirror of `SpecCore.AllUnique a` (`Nodup`)."""
    try:
        return len(set(a)) == len(a)
    except TypeError:
        for i in range(len(a)):
            for j in range(i + 1, len(a)):
                if a[i] == a[j]:
                    return False
        return True


def same_elems(a: Sequence[T], b: Sequence[T]) -> bool:
    """Mirror of `SpecCore.SameElems a b`."""
    try:
        return set(a) == set(b)
    except TypeError:
        return all(any(x == y for y in b) for x in a) and all(
            any(x == y for y in a) for x in b
        )


# --- SpecCore.Frame ---


def same_size(a: Sequence[T], b: Sequence[T]) -> bool:
    """Mirror of `SpecCore.SameSize a b`."""
    return len(a) == len(b)


def eq_outside(a: Sequence[T], b: Sequence[T], lo: int, hi: int) -> bool:
    """Mirror of `SpecCore.EqOutside a b lo hi`."""
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if (i < lo or hi <= i) and a[i] != b[i]:
            return False
    return True


# --- SpecCore.Aggregate ---


def sum_range(a: Sequence[int], lo: int, hi: int) -> int:
    """Mirror of `SpecCore.SumRange a lo hi`."""
    start, stop = _clamp_range(len(a), lo, hi)
    total = 0
    for i in range(start, stop):
        total += a[i]
    return total


def count_p(p: Callable[[T], bool], a: Sequence[T], lo: int, hi: int) -> int:
    """Mirror of `SpecCore.CountP p a lo hi`."""
    start, stop = _clamp_range(len(a), lo, hi)
    count = 0
    for i in range(start, stop):
        if p(a[i]):
            count += 1
    return count


def max_range(a: Sequence[int], lo: int, hi: int) -> Optional[int]:
    """Mirror of `SpecCore.MaxRange a lo hi`."""
    start, stop = _clamp_range(len(a), lo, hi)
    if start >= stop:
        return None
    best = a[start]
    for i in range(start + 1, stop):
        if a[i] > best:
            best = a[i]
    return best


def min_range(a: Sequence[int], lo: int, hi: int) -> Optional[int]:
    """Mirror of `SpecCore.MinRange a lo hi`."""
    start, stop = _clamp_range(len(a), lo, hi)
    if start >= stop:
        return None
    best = a[start]
    for i in range(start + 1, stop):
        if a[i] < best:
            best = a[i]
    return best


# --- SpecCore.Search ---


def exists_in_range(a: Sequence[T], lo: int, hi: int, p: Callable[[T], bool]) -> bool:
    """Mirror of `SpecCore.ExistsInRange a lo hi p`."""
    start, stop = _clamp_range(len(a), lo, hi)
    for i in range(start, stop):
        if p(a[i]):
            return True
    return False


def forall_in_range(a: Sequence[T], lo: int, hi: int, p: Callable[[T], bool]) -> bool:
    """Mirror of `SpecCore.ForallInRange a lo hi p`."""
    start, stop = _clamp_range(len(a), lo, hi)
    for i in range(start, stop):
        if not p(a[i]):
            return False
    return True


def first_index_of(a: Sequence[T], target: T) -> Optional[int]:
    """Mirror of `SpecCore.FirstIndexOf a target`."""
    for i, val in enumerate(a):
        if val == target:
            return i
    return None


# --- Total Arithmetic & Sequence Helpers (1-to-1 with pure Lean stdlib) ---


def safe_div(a: int, b: int) -> Optional[int]:
    """Total floored integer division returning `None` when `b == 0`.

    Matches pure Lean `if b == 0 then none else some (Int.fdiv a b)`.
    """
    return None if b == 0 else a // b


def safe_mod(a: int, b: int) -> Optional[int]:
    """Total floored integer modulo returning `None` when `b == 0`.

    Matches pure Lean `if b == 0 then none else some (Int.fmod a b)`.
    """
    return None if b == 0 else a % b


def fdiv(a: int, b: int) -> int:
    """Total floored integer division returning `0` when `b == 0`.

    Matches pure Lean stdlib `Int.fdiv a b` (`Int.fdiv a 0 = 0`).
    """
    return 0 if b == 0 else a // b


def fmod(a: int, b: int) -> int:
    """Total floored integer modulo returning `a` when `b == 0`.

    Matches pure Lean stdlib `Int.fmod a b` (`Int.fmod a 0 = a`, preserving
    `a == b * fdiv(a, b) + fmod(a, b)` for all integers `a, b`).
    """
    return a if b == 0 else a % b


def get_opt(xs: Sequence[T], i: int) -> Optional[T]:
    """Total 0-based sequence lookup returning `None` when `i < 0` or `i >= len(xs)`.

    Matches pure Lean `if i < 0 then none else xs[Int.toNat i]?`.
    """
    if 0 <= i < len(xs):
        return xs[i]
    return None


def get_or(xs: Sequence[T], i: int, default: T) -> T:
    """Total 0-based sequence lookup returning `default` when out of bounds.

    Matches pure Lean `(if i < 0 then none else xs[Int.toNat i]?).getD default`.
    """
    if 0 <= i < len(xs):
        return xs[i]
    return default


def slice_list(xs: Sequence[T], lo: int, hi: int) -> list[T]:
    """Total clamped 0-based slice returning `[xs[i] for i in [max(0, lo), min(len(xs), max(0, hi))))`.

    Matches pure Lean stdlib `xs.extract (Int.toNat lo) (Int.toNat hi)`.
    """
    start = max(0, lo)
    stop = max(0, hi)
    return list(xs[start:stop])
