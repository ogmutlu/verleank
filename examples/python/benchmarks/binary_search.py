"""Benchmark 2 (Python spec): Naive linear search specification for binary search refinement."""

from typing import Optional

from pyspec.decorators import ensures, requires
from pyspec.predicates import first_index_of, sorted_list


@requires(lambda a, target: sorted_list(a), label="sorted_input")
@ensures(lambda a, target, res: res == first_index_of(a, target), label="matches_first_index")
def linear_search(a: list[int], target: int) -> Optional[int]:
    """Naive reference specification returning the leftmost index of `target` in `a`."""
    return first_index_of(a, target)
