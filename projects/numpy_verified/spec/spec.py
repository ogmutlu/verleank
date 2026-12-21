"""Pure mathematical specifications for verified NumPy `int64` drop-ins (`take_wrap`, `arange_i64`).

Zero NumPy or external imports — this file is the single source of truth for:
1. `verleank hunt` (bug-hunting real NumPy in `pbt/sut.py`)
2. `verleank sync` (transpiled to locked `lean/GeneratedSpec.lean` + `lean/RustBridge.lean` + `lean/TimeM.lean`)
3. `verleank ffi` (runtime precondition enforcement + Hypothesis binary PBT + counterexample replay)
4. `verleank audit` (zero-trust Lean kernel verification + `bwrap` `lake comparator` + complexity anti-cheat)
"""

from __future__ import annotations

from pyspec import ensures, fdiv, fmod, get_or, requires, spec, target


@spec
def take_wrap_time_bound(a: list[int], indices: list[int]) -> int:
    """Exact worst-case loop iteration bound: O(len(indices)), defeating NumPy's O(|idx|/len(a)) hang."""
    return len(indices)


@target
@requires(lambda a, indices: len(a) > 0)
@ensures(lambda a, indices, res: len(res) == len(indices))
@ensures(
    lambda a, indices, res: all(
        get_or(res, k, 0) == get_or(a, fmod(get_or(indices, k, 0), len(a)), 0)
        for k in range(len(indices))
    )
)
def take_wrap(a: list[int], indices: list[int]) -> list[int]: ...


@spec
def arange_len(start: int, stop: int, step: int) -> int:
    """Exact integer length of half-open arithmetic progression `[start, stop)` with non-zero `step`."""
    if step > 0:
        if start >= stop:
            return 0
        return 1 + fdiv(stop - start - 1, step)
    if step < 0:
        if start <= stop:
            return 0
        return 1 + fdiv(start - stop - 1, -step)
    return 0


@spec
def arange_i64_time_bound(start: int, stop: int, step: int, max_len: int) -> int:
    """Exact worst-case loop iteration bound: O(arange_len(start, stop, step))."""
    return arange_len(start, stop, step)


@target
@requires(lambda start, stop, step, max_len: step != 0 and max_len >= 0 and arange_len(start, stop, step) <= max_len)
@ensures(lambda start, stop, step, max_len, res: len(res) == arange_len(start, stop, step))
@ensures(
    lambda start, stop, step, max_len, res: all(
        get_or(res, k, 0) == start + k * step for k in range(len(res))
    )
)
def arange_i64(start: int, stop: int, step: int, max_len: int) -> list[int]: ...
