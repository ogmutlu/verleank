"""Benchmark 4 (Python spec): Prefix sums and sliding-window maximum sum via `pyspec.predicates`."""

from typing import Optional

from pyspec.decorators import ensures, requires
from pyspec.predicates import max_range, sum_range


@ensures(
    lambda a, res: len(res) == len(a) + 1
    and all(res[i] == sum_range(a, 0, i) for i in range(len(a) + 1)),
    label="prefix_sums_def",
)
def prefix_sums(a: list[int]) -> list[int]:
    """Naive O(n^2) prefix sums recomputing `sum_range(a, 0, i)` for each prefix."""
    out: list[int] = []
    for i in range(len(a) + 1):
        out.append(sum_range(a, 0, i))
    return out


@requires(lambda a, k: 0 < k and k <= len(a), label="valid_window")
def max_window_sum(a: list[int], k: int) -> Optional[int]:
    """Naive O(n * k) sliding-window maximum sum over all length-k subarrays."""
    if k <= 0 or len(a) < k:
        return None
    windows: list[int] = []
    for i in range(len(a) - k + 1):
        windows.append(sum_range(a, i, i + k))
    return max_range(windows, 0, len(windows))
