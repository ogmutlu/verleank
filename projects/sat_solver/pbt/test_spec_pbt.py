# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Auto-generated Hypothesis PBT suite for `sat_solver` (`spec/spec.py` and FFI drop-in).

Managed by `verleank sync`. Put hand-written edge cases and domain tests in
`pbt/test_domain_pbt.py` (automatically discovered by `verleank pbt` / `audit`).
"""

from __future__ import annotations

import copy
import os
import sys
from pathlib import Path
from typing import Any

import pytest
from hypothesis import given

from verleank.pbt import (
    DEFAULT_PBT_SETTINGS,
    assume_requires,
    check_result,
    load_spec_module,
    replay_counterexamples,
    strategies_for_function,
)

PROJECT_DIR = Path(__file__).resolve().parent.parent
spec = load_spec_module(PROJECT_DIR, "sat_solver")

_FFI_PATH = PROJECT_DIR / "dist" / "sat_solver_ffi.py"
_USE_FFI = _FFI_PATH.exists() and os.environ.get("VERLEANK_TEST_FFI", "1") != "0"
verified: Any = None
if _USE_FFI:
    sys.path.insert(0, str(PROJECT_DIR / "dist"))
    import sat_solver_ffi as verified

    if hasattr(verified, "use_types"):
        verified.use_types(spec)

_SKIP_FFI = pytest.mark.skipif(
    verified is None,
    reason="Native FFI library not built (`verleank ffi`) or VERLEANK_TEST_FFI=0",
)

@DEFAULT_PBT_SETTINGS
@given(**strategies_for_function(spec.brute_force_sat, fallback_fn=spec.solve_sat))
def test_step0_solve_sat_pbt(cnf: Any) -> None:
    args = (cnf,)
    assume_requires(spec.solve_sat, args)
    got = spec.brute_force_sat(*copy.deepcopy(args))
    check_result(spec.solve_sat, args, got, allow_prop=True)

@_SKIP_FFI
@DEFAULT_PBT_SETTINGS
@given(**strategies_for_function(spec.solve_sat))
def test_ffi_solve_sat_binary_pbt(cnf: Any) -> None:
    args = (cnf,)
    assume_requires(spec.solve_sat, args)
    got = verified.solve_sat(cnf)
    check_result(spec.solve_sat, args, got, allow_prop=True, oracle=spec.brute_force_sat, relation="contract_and_status")

@_SKIP_FFI
def test_ffi_solve_sat_counterexamples() -> None:
    replay_counterexamples(PROJECT_DIR, "solve_sat", spec.solve_sat, verified.solve_sat, allow_prop=True, oracle=spec.brute_force_sat, relation="contract_and_status")

@DEFAULT_PBT_SETTINGS
@given(**strategies_for_function(spec.brute_force_dimacs, fallback_fn=spec.solve_dimacs))
def test_step0_solve_dimacs_pbt(num_vars: Any, dimacs: Any) -> None:
    args = (num_vars, dimacs)
    assume_requires(spec.solve_dimacs, args)
    got = spec.brute_force_dimacs(*copy.deepcopy(args))
    check_result(spec.solve_dimacs, args, got, allow_prop=True)

@_SKIP_FFI
@DEFAULT_PBT_SETTINGS
@given(**strategies_for_function(spec.solve_dimacs))
def test_ffi_solve_dimacs_binary_pbt(num_vars: Any, dimacs: Any) -> None:
    args = (num_vars, dimacs)
    assume_requires(spec.solve_dimacs, args)
    got = verified.solve_dimacs(num_vars, dimacs)
    check_result(spec.solve_dimacs, args, got, allow_prop=True, oracle=spec.brute_force_dimacs, relation="contract_and_status")

@_SKIP_FFI
def test_ffi_solve_dimacs_counterexamples() -> None:
    replay_counterexamples(PROJECT_DIR, "solve_dimacs", spec.solve_dimacs, verified.solve_dimacs, allow_prop=True, oracle=spec.brute_force_dimacs, relation="contract_and_status")
