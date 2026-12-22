# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Auto-generated Hypothesis PBT suite for `yaml_verified` (`spec/spec.py` and FFI drop-in).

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
spec = load_spec_module(PROJECT_DIR, "yaml_verified")

_FFI_PATH = PROJECT_DIR / "dist" / "yaml_verified_ffi.py"
_USE_FFI = _FFI_PATH.exists() and os.environ.get("VERLEANK_TEST_FFI", "1") != "0"
verified: Any = None
if _USE_FFI:
    sys.path.insert(0, str(PROJECT_DIR / "dist"))
    import yaml_verified_ffi as verified

    if hasattr(verified, "use_types"):
        verified.use_types(spec)

_SKIP_FFI = pytest.mark.skipif(
    verified is None,
    reason="Native FFI library not built (`verleank ffi`) or VERLEANK_TEST_FFI=0",
)

def test_step0_write_quoted_contract_metadata() -> None:
    assert len(get_metadata(spec.write_quoted).ensures) >= 1

@_SKIP_FFI
@DEFAULT_PBT_SETTINGS
@given(ffi_strategy(PROJECT_DIR, "write_quoted", spec.write_quoted))
def test_ffi_write_quoted_binary_pbt(_raw: Any) -> None:
    text, column, indent, width, allow_unicode = unpack_args(_raw, ('text', 'column', 'indent', 'width', 'allow_unicode'))
    args = (text, column, indent, width, allow_unicode)
    assume_requires(spec.write_quoted, args)
    got = verified.write_quoted(text, column, indent, width, allow_unicode)
    check_result(spec.write_quoted, args, got)

@_SKIP_FFI
def test_ffi_write_quoted_counterexamples() -> None:
    replay_counterexamples(PROJECT_DIR, "write_quoted", spec.write_quoted, verified.write_quoted)
