"""Untrusted external NumPy SUT adapters, boundary strategies, and apples-to-apples benchmarks.

Used by:
- `verleank hunt projects/numpy_verified --save` (discovers real NumPy bugs & hangs)
- `verleank ffi projects/numpy_verified --bench` (benchmarks verified Rust PyO3 vs real NumPy)
Never imported by `spec/spec.py` or `verleank audit` (which replays saved `counterexamples.json`
against the verified replacement `.so`).
"""

from __future__ import annotations

from typing import Any

import numpy as np
from hypothesis import strategies as st

I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1

_BOUNDARY_I64 = [
    I64_MIN,
    I64_MIN + 1,
    -(1 << 53) - 1,
    -(1 << 53),
    -2,
    -1,
    0,
    1,
    2,
    (1 << 53),
    (1 << 53) + 1,
    I64_MAX - 1,
    I64_MAX,
]

_ST_I64 = st.one_of(
    st.sampled_from(_BOUNDARY_I64),
    st.integers(min_value=-20, max_value=20),
    st.integers(min_value=I64_MIN, max_value=I64_MAX),
)


def sut_take_wrap(a: list[int], indices: list[int]) -> list[int]:
    """Real `numpy.take(..., mode='wrap')` on `int64` arrays."""
    a_arr = np.asarray(a, dtype=np.int64)
    idx_arr = np.asarray(indices, dtype=np.int64)
    return np.take(a_arr, idx_arr, mode="wrap").tolist()


def bench_sut_take_wrap(a: np.ndarray[Any, Any], indices: np.ndarray[Any, Any]) -> np.ndarray[Any, Any]:
    """Apples-to-apples `ndarray -> ndarray` NumPy `take(..., mode='wrap')` benchmark target."""
    return np.take(a, indices, mode="wrap")


def strategy_take_wrap() -> st.SearchStrategy[tuple[list[int], list[int]]]:
    return st.tuples(
        st.lists(_ST_I64, min_size=1, max_size=16),
        st.lists(_ST_I64, min_size=0, max_size=16),
    )


def bench_args_take_wrap() -> tuple[np.ndarray[Any, Any], np.ndarray[Any, Any]]:
    a = np.arange(100_000, dtype=np.int64)
    indices = np.arange(-100_000, 100_000, dtype=np.int64)
    return (a, indices)


def _exact_arange_len(start: int, stop: int, step: int) -> int:
    if step > 0:
        return 0 if start >= stop else 1 + (stop - start - 1) // step
    if step < 0:
        return 0 if start <= stop else 1 + (start - stop - 1) // (-step)
    return 0


def sut_arange_i64(start: int, stop: int, step: int, max_len: int) -> list[int]:
    """Real `numpy.arange(..., dtype=np.int64)` (`max_len` is an output-size guard only)."""
    _ = max_len
    return np.arange(np.int64(start), np.int64(stop), np.int64(step), dtype=np.int64).tolist()


def bench_sut_arange_i64(start: int, stop: int, step: int, max_len: int) -> np.ndarray[Any, Any]:
    """Apples-to-apples `ndarray` NumPy `arange` benchmark target."""
    _ = max_len
    return np.arange(np.int64(start), np.int64(stop), np.int64(step), dtype=np.int64)


@st.composite
def strategy_arange_i64(draw: st.DrawFn) -> tuple[int, int, int, int]:
    """Generate boundary-rich `int64` `(start, stop, step, max_len)` with bounded output length."""
    mode = draw(st.sampled_from(["precision_edge", "huge_step", "general"]))
    if mode == "precision_edge":
        start = draw(st.sampled_from([0, -1, 1, -(1 << 53), (1 << 53), I64_MIN]))
        step = draw(st.sampled_from([1 << 53, (1 << 53) + 1, -(1 << 53), I64_MAX, I64_MIN]))
        n_elems = draw(st.integers(min_value=0, max_value=4))
        extra = draw(st.integers(min_value=-2, max_value=2))
        stop = start + n_elems * step + extra
        stop = max(I64_MIN, min(I64_MAX, stop))
    elif mode == "huge_step":
        start = draw(st.sampled_from(_BOUNDARY_I64))
        stop = draw(st.sampled_from(_BOUNDARY_I64))
        step = draw(st.sampled_from([s for s in _BOUNDARY_I64 if s != 0]))
    else:
        start = draw(st.integers(min_value=-200, max_value=200))
        step = draw(st.integers(min_value=-30, max_value=30).filter(lambda s: s != 0))
        n_elems = draw(st.integers(min_value=0, max_value=25))
        stop = start + n_elems * step + draw(st.integers(min_value=-5, max_value=5))
        stop = max(I64_MIN, min(I64_MAX, stop))

    n = _exact_arange_len(start, stop, step)
    if n > 64:
        # Shrink range cleanly to keep output bounded without throwing away edge-case steps
        stop = start
        n = 0
    max_len = draw(st.integers(min_value=n, max_value=max(n, 64)))
    return (start, stop, step, max_len)


def bench_args_arange_i64() -> tuple[int, int, int, int]:
    return (0, 500_000, 3, 500_000)
