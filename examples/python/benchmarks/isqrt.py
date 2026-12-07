"""Benchmark 1 (Python spec): Floor integer square root contract."""

from pyspec.decorators import ensures, requires


@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, r: r * r <= n and n < (r + 1) * (r + 1), label="floor_sqrt")
def isqrt(n: int) -> int:
    """Floor integer square root contract: r^2 <= n < (r + 1)^2."""
    ...
