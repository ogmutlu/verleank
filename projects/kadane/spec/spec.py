from __future__ import annotations

from pyspec import ensures, requires, spec, target
from pyspec.predicates import sum_range


@spec
def try_every_slice(xs: list[int]) -> int:
    """The largest sum, found by adding up every slice."""
    best: int = sum_range(xs, 0, 1)
    for i in range(len(xs)):
        for j in range(i + 1, len(xs) + 1):
            best = max(best, sum_range(xs, i, j))
    return best


@spec
def max_subarray_time_bound(xs: list[int]) -> int:
    """The loop may run at most once per number."""
    return len(xs)


@target
@requires(lambda xs: 0 < len(xs), label="not_empty")
@ensures(lambda xs, res: res == try_every_slice(xs), label="same_as_try_every_slice")
def max_subarray(xs: list[int]) -> int:
    """Largest sum of a non-empty slice of `xs`."""
    ...
