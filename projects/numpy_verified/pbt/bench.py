"""Locked multi-scenario benchmark suite for `projects/numpy_verified` (`verleank bench`)."""

from __future__ import annotations

from typing import Any

import numpy as np

I64_MIN = -(1 << 63)


def bench_sut_take_wrap(
    a: np.ndarray[Any, Any], indices: np.ndarray[Any, Any]
) -> np.ndarray[Any, Any]:
    return np.take(a, indices, mode="wrap")


def bench_cases_take_wrap() -> dict[str, tuple[np.ndarray[Any, Any], np.ndarray[Any, Any]]]:
    a100k = np.arange(100_000, dtype=np.int64)
    return {
        "in_bounds_200k": (a100k, np.concatenate([a100k, a100k])),
        "small_wrap_200k": (a100k, np.arange(-100_000, 100_000, dtype=np.int64)),
        "wide_wrap_200k": (a100k, np.arange(-100_000, 100_000, dtype=np.int64) * 3),
        "adversarial_i64min": (
            np.array([10, 20], dtype=np.int64),
            np.full(1_000, I64_MIN, dtype=np.int64),
        ),
    }


def bench_sut_arange_i64(start: int, stop: int, step: int, max_len: int) -> np.ndarray[Any, Any]:
    _ = max_len
    return np.arange(np.int64(start), np.int64(stop), np.int64(step), dtype=np.int64)


def bench_cases_arange_i64() -> dict[str, tuple[int, int, int, int]]:
    return {
        "step1_200k": (0, 200_000, 1, 200_000),
        "step3_500k": (0, 500_000, 3, 500_000),
        "neg_step_200k": (200_000, 0, -2, 200_000),
    }
