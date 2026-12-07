# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Auto-generated idiomatic Hypothesis PBT suite for `spec/spec.py` and compiled FFI `.so`.

Managed by `verleank sync`. Put domain-specific PBT, edge cases, and mutant checks in a
separate file `pbt/test_domain_pbt.py` (automatically discovered by `verleank pbt` / `audit`).
"""

from __future__ import annotations

import copy
import importlib.util
import os
import sys
from collections.abc import Callable
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest
from hypothesis import HealthCheck, assume, given, settings

from pyspec.decorators import get_metadata
from pyspec.logic import Prop
from verleank.pbt import strategies_for_function

PROJECT_DIR = Path(__file__).resolve().parent.parent
SPEC_PATH = PROJECT_DIR / 'spec' / 'spec.py'
NATIVE_WRAPPER = PROJECT_DIR / 'dist' / 'sat_solver_ffi.py'
_SETTINGS = settings(
    max_examples=80,
    derandomize=True,
    database=None,
    deadline=None,
    suppress_health_check=[HealthCheck.filter_too_much, HealthCheck.too_slow],
)


def _load_module(path: Path, mod_name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(mod_name, path)
    assert spec is not None and spec.loader is not None, f'Cannot import {path}'
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


SPEC_MOD = _load_module(SPEC_PATH, '_verleank_spec_sat_solver')
_NATIVE_MOD: ModuleType | None = None


def _native_fn(name: str) -> Callable[..., Any]:
    global _NATIVE_MOD
    if _NATIVE_MOD is None:
        _NATIVE_MOD = _load_module(NATIVE_WRAPPER, '_verleank_native_sat_solver')
        if hasattr(_NATIVE_MOD, 'use_types'):
            _NATIVE_MOD.use_types(SPEC_MOD)
    return getattr(_NATIVE_MOD, name)


def _assume_requires(spec_fn: Callable[..., Any], args: tuple[Any, ...]) -> None:
    for clause in get_metadata(spec_fn).requires:
        verdict = clause.predicate(*copy.deepcopy(args))
        if isinstance(verdict, Prop):
            continue
        assume(bool(verdict))


def _assert_ensures(
    spec_fn: Callable[..., Any], args: tuple[Any, ...], res: Any, *, allow_prop: bool
) -> None:
    for idx, clause in enumerate(get_metadata(spec_fn).ensures):
        verdict = clause.predicate(*copy.deepcopy(args), res)
        if isinstance(verdict, Prop):
            assert allow_prop, f'Unexpected non-executable Prop clause #{idx} in bool contract'
            continue
        label = clause.label or f'ensures[{idx}]'
        assert bool(verdict), f'@ensures `{label}` failed for args={args!r}, result={res!r}'


def _status_tag(value: object) -> object:
    if isinstance(value, bool) or value is None:
        return value
    if isinstance(value, list):
        return (len(value) > 0, value[0] if value else None)
    return type(value)


def _ffi_disabled() -> bool:
    return (not NATIVE_WRAPPER.exists()) or os.environ.get('VERLEANK_TEST_FFI', '1') == '0'


@_SETTINGS
@given(**strategies_for_function(SPEC_MOD.brute_force_sat, fallback_fn=SPEC_MOD.solve_sat))
def test_step0_solve_sat_pbt(cnf: Any) -> None:
    args = (cnf,)
    _assume_requires(SPEC_MOD.solve_sat, args)
    res = SPEC_MOD.brute_force_sat(*copy.deepcopy(args))
    _assert_ensures(SPEC_MOD.solve_sat, args, res, allow_prop=True)

@pytest.mark.skipif(_ffi_disabled(), reason='Native FFI library not built or VERLEANK_TEST_FFI=0')
@_SETTINGS
@given(**strategies_for_function(SPEC_MOD.solve_sat))
def test_ffi_solve_sat_binary_pbt(cnf: Any) -> None:
    native_fn = _native_fn('solve_sat')
    args = (cnf,)
    _assume_requires(SPEC_MOD.solve_sat, args)
    got = native_fn(*copy.deepcopy(args))
    _assert_ensures(SPEC_MOD.solve_sat, args, got, allow_prop=True)
    expected = SPEC_MOD.brute_force_sat(*copy.deepcopy(args))
    assert _status_tag(got) == _status_tag(expected), f'status mismatch for args={args!r}: native={got!r}, oracle={expected!r}'

@_SETTINGS
@given(**strategies_for_function(SPEC_MOD.brute_force_dimacs, fallback_fn=SPEC_MOD.solve_dimacs))
def test_step0_solve_dimacs_pbt(num_vars: Any, dimacs: Any) -> None:
    args = (num_vars, dimacs)
    _assume_requires(SPEC_MOD.solve_dimacs, args)
    res = SPEC_MOD.brute_force_dimacs(*copy.deepcopy(args))
    _assert_ensures(SPEC_MOD.solve_dimacs, args, res, allow_prop=True)

@pytest.mark.skipif(_ffi_disabled(), reason='Native FFI library not built or VERLEANK_TEST_FFI=0')
@_SETTINGS
@given(**strategies_for_function(SPEC_MOD.solve_dimacs))
def test_ffi_solve_dimacs_binary_pbt(num_vars: Any, dimacs: Any) -> None:
    native_fn = _native_fn('solve_dimacs')
    args = (num_vars, dimacs)
    _assume_requires(SPEC_MOD.solve_dimacs, args)
    got = native_fn(*copy.deepcopy(args))
    _assert_ensures(SPEC_MOD.solve_dimacs, args, got, allow_prop=True)
    expected = SPEC_MOD.brute_force_dimacs(*copy.deepcopy(args))
    assert _status_tag(got) == _status_tag(expected), f'status mismatch for args={args!r}: native={got!r}, oracle={expected!r}'
