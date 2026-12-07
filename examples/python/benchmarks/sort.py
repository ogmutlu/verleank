"""Benchmark 3 (Python spec): Array sorting contract using `sorted_list` and `perm`."""

from pyspec.decorators import ensures
from pyspec.predicates import perm, sorted_list


@ensures(lambda a, res: sorted_list(res) and perm(res, a), label="sorted_and_perm")
def sort_array(a: list[int]) -> list[int]:
    """Sort an integer array into non-decreasing order while preserving its multiset."""
    ...
