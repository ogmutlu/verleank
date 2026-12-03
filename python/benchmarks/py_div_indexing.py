"""Benchmark 5 (Python spec): Floored division and negative indexing with UInt64 precondition."""

from pyspec.decorators import requires
from pyspec.predicates import forall_in_range

HALF_UINT64: int = 9223372036854775808


@requires(
    lambda xs, d: 0 < len(xs)
    and 0 < d
    and d < HALF_UINT64
    and forall_in_range(xs, 0, len(xs), lambda x: 0 <= x and x < HALF_UINT64),
    label="fits_half_uint64",
)
def py_transform(xs: list[int], d: int) -> list[int]:
    """Compute `(xs[i] // d) + (xs[-1] % d)` using Python floored arithmetic and negative indexing."""
    tail: int = xs[-1]
    rem: int = tail % d
    out: list[int] = []
    for i in range(len(xs)):
        out.append((xs[i] // d) + rem)
    return out
