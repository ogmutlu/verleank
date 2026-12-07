"""Benchmark 5 (Python spec): Total floored division and tail lookup with UInt64 precondition."""

from typing import Optional

from pyspec.decorators import requires
from pyspec.predicates import fdiv, forall_in_range, get_opt, safe_mod

HALF_UINT64: int = 9223372036854775808


@requires(
    lambda xs, d: 0 < len(xs)
    and 0 < d
    and d < HALF_UINT64
    and forall_in_range(xs, 0, len(xs), lambda x: 0 <= x and x < HALF_UINT64),
    label="fits_half_uint64",
)
def py_transform(xs: list[int], d: int) -> Optional[list[int]]:
    """Compute `[fdiv(x, d) + (tail % d) for x in xs]` totally (`None` if `xs` is empty or `d == 0`)."""
    tail_opt: Optional[int] = get_opt(xs, len(xs) - 1)
    match tail_opt:
        case None:
            return None
        case tail:
            rem_opt: Optional[int] = safe_mod(tail, d)
            match rem_opt:
                case None:
                    return None
                case rem:
                    return [fdiv(x, d) + rem for x in xs]
