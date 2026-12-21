# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Auto-generated Hypothesis PBT suite for `numpy_verified` (`spec/spec.py` and FFI drop-in).

Managed by `verleank sync`. Put hand-written edge cases and domain tests in
`pbt/test_domain_pbt.py` (automatically discovered by `verleank pbt` / `audit`).
"""

from __future__ import annotations

import os
import sys
from pathlib import Path
from typing import Any

import pytest
from hypothesis import given

from pyspec.decorators import get_metadata
from verleank.pbt import (
    DEFAULT_PBT_SETTINGS,
    assume_requires,
    check_result,
    ffi_strategy,
    load_spec_module,
    replay_counterexamples,
    unpack_args,
)

PROJECT_DIR = Path(__file__).resolve().parent.parent
spec = load_spec_module(PROJECT_DIR, "numpy_verified")

_FFI_PATH = PROJECT_DIR / "dist" / "numpy_verified_ffi.py"
_USE_FFI = _FFI_PATH.exists() and os.environ.get("VERLEANK_TEST_FFI", "1") != "0"
verified: Any = None
if _USE_FFI:
    sys.path.insert(0, str(PROJECT_DIR / "dist"))
    import numpy_verified_ffi as verified

    if hasattr(verified, "use_types"):
        verified.use_types(spec)

_SKIP_FFI = pytest.mark.skipif(
    verified is None,
    reason="Native FFI library not built (`verleank ffi`) or VERLEANK_TEST_FFI=0",
)

def test_step0_arange_i64_contract_metadata() -> None:
    assert len(get_metadata(spec.arange_i64).ensures) >= 1

@_SKIP_FFI
@DEFAULT_PBT_SETTINGS
@given(ffi_strategy(PROJECT_DIR, "arange_i64", spec.arange_i64))
def test_ffi_arange_i64_binary_pbt(_raw: Any) -> None:
    start, stop, step, max_len = unpack_args(_raw, ('start', 'stop', 'step', 'max_len'))
    args = (start, stop, step, max_len)
    assume_requires(spec.arange_i64, args)
    got = verified.arange_i64(start, stop, step, max_len)
    check_result(spec.arange_i64, args, got)

@_SKIP_FFI
def test_ffi_arange_i64_counterexamples() -> None:
    replay_counterexamples(PROJECT_DIR, "arange_i64", spec.arange_i64, verified.arange_i64)

def test_step0_take_wrap_contract_metadata() -> None:
    assert len(get_metadata(spec.take_wrap).ensures) >= 1

@_SKIP_FFI
@DEFAULT_PBT_SETTINGS
@given(ffi_strategy(PROJECT_DIR, "take_wrap", spec.take_wrap))
def test_ffi_take_wrap_binary_pbt(_raw: Any) -> None:
    a, indices = unpack_args(_raw, ('a', 'indices'))
    args = (a, indices)
    assume_requires(spec.take_wrap, args)
    got = verified.take_wrap(a, indices)
    check_result(spec.take_wrap, args, got)

@_SKIP_FFI
def test_ffi_take_wrap_counterexamples() -> None:
    replay_counterexamples(PROJECT_DIR, "take_wrap", spec.take_wrap, verified.take_wrap)
