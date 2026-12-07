"""Hypothesis property-based testing (PBT) runner for `pyspec` functions.

Supports:
1. Pre-verification naive spec checks: synthesizes Hypothesis strategies from type
   annotations (with optional `@strategy(...)` overrides), filters inputs via executable
   `@requires` clauses, runs the naive Python body, and checks executable `@ensures` clauses
   while explicitly reporting any non-executable (`Prop`) clauses that were skipped.
2. Differential checks: compares two functions (e.g., naive Python spec vs. optimized
   candidate or Lean `#eval` oracle) for identical results and matching exception classes.
"""

from __future__ import annotations

import copy
import functools
import inspect
import types
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field, fields, is_dataclass
from typing import Any, Union, get_args, get_origin, get_type_hints

from hypothesis import HealthCheck, assume, given, settings
from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy

from pyspec.decorators import ContractClause, SpecMetadata, get_metadata
from pyspec.logic import Prop, PropLike


@dataclass
class PBTReport:
    """Summary of running `verleank.pbt.check_function` on a decorated Python function."""

    function_name: str
    passed: bool
    examples_tested: int = 0
    executed_requires: int = 0
    executed_ensures: int = 0
    skipped_prop_requires: list[str] = field(default_factory=list)
    skipped_prop_ensures: list[str] = field(default_factory=list)
    failure_message: str | None = None


def strategy_for_type(tp: object, *, int_min: int = -40, int_max: int = 40) -> SearchStrategy[Any]:
    """Derive a conservative Hypothesis strategy from a `pyspec` Python type annotation."""
    if tp is int:
        return st.integers(min_value=int_min, max_value=int_max)
    if tp is bool:
        return st.booleans()
    if tp is str:
        return st.text(max_size=10)
    if tp is type(None):
        return st.none()

    origin = get_origin(tp)
    args = get_args(tp)

    if origin in (list, Sequence):
        elem_t = args[0] if args else int
        return st.lists(strategy_for_type(elem_t, int_min=int_min, int_max=int_max), max_size=10)
    if origin is dict:
        key_t = args[0] if len(args) >= 1 else int
        val_t = args[1] if len(args) >= 2 else int
        return st.dictionaries(
            strategy_for_type(key_t, int_min=int_min, int_max=int_max),
            strategy_for_type(val_t, int_min=int_min, int_max=int_max),
            max_size=8,
        )
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            return st.lists(
                strategy_for_type(args[0], int_min=int_min, int_max=int_max), max_size=8
            ).map(tuple)
        return st.tuples(*(strategy_for_type(a, int_min=int_min, int_max=int_max) for a in args))
    if origin in (Union, types.UnionType):
        return st.one_of(*(strategy_for_type(a, int_min=int_min, int_max=int_max) for a in args))

    if isinstance(tp, type) and is_dataclass(tp):
        hints = get_type_hints(tp)
        field_strats = {
            f.name: strategy_for_type(hints.get(f.name, int), int_min=int_min, int_max=int_max)
            for f in fields(tp)
        }
        return st.builds(tp, **field_strats)

    raise TypeError(f"Cannot automatically synthesize Hypothesis strategy for type {tp!r}.")


def _fn_name(fn: Callable[..., Any]) -> str:
    return str(getattr(fn, "__name__", "<callable>"))


def _clause_label(clause: ContractClause, idx: int) -> str:
    return clause.label or f"{clause.kind}[{idx}]"


def strategies_for_function(
    fn: Callable[..., Any],
    *,
    fallback_fn: Callable[..., Any] | None = None,
    overrides: dict[str, SearchStrategy[Any]] | None = None,
) -> dict[str, SearchStrategy[Any]]:
    """Build parameter-name -> Hypothesis `SearchStrategy` dict for a `pyspec` function."""
    meta: SpecMetadata = get_metadata(fn)
    fb_meta: SpecMetadata | None = get_metadata(fallback_fn) if fallback_fn is not None else None
    sig = inspect.signature(fn)
    hints = get_type_hints(fn)

    param_strategies: dict[str, SearchStrategy[Any]] = {}
    for pname in sig.parameters:
        if overrides is not None and pname in overrides:
            param_strategies[pname] = overrides[pname]
        elif pname in meta.strategies:
            strat = meta.strategies[pname]
            if not isinstance(strat, SearchStrategy):
                raise TypeError(f"@strategy for parameter '{pname}' must be a SearchStrategy.")
            param_strategies[pname] = strat
        elif fb_meta is not None and pname in fb_meta.strategies:
            strat = fb_meta.strategies[pname]
            if not isinstance(strat, SearchStrategy):
                raise TypeError(f"@strategy for parameter '{pname}' must be a SearchStrategy.")
            param_strategies[pname] = strat
        else:
            if pname not in hints:
                raise TypeError(
                    f"Parameter '{pname}' of '{_fn_name(fn)}' lacks a type annotation."
                )
            param_strategies[pname] = strategy_for_type(hints[pname])
    return param_strategies


def check_function(
    fn: Callable[..., Any],
    *,
    max_examples: int = 100,
    strategies: dict[str, SearchStrategy[Any]] | None = None,
) -> PBTReport:
    """Run Hypothesis PBT on `fn`, checking all executable `@requires`/`@ensures` clauses.

    Proof-only (`Prop`) clauses are detected, skipped cleanly, and recorded in the returned
    `PBTReport` so callers have full visibility into what was fuzzed vs. proof-only.
    """
    meta: SpecMetadata = get_metadata(fn)
    sig = inspect.signature(fn)
    param_names = list(sig.parameters.keys())
    param_strategies = strategies_for_function(fn, overrides=strategies)

    executed_req_indices: set[int] = set()
    executed_ens_indices: set[int] = set()
    skipped_req: list[str] = []
    skipped_ens: list[str] = []
    examples_tested = 0

    @settings(
        max_examples=max_examples,
        derandomize=True,
        database=None,
        suppress_health_check=[
            HealthCheck.filter_too_much,
            HealthCheck.too_slow,
            HealthCheck.function_scoped_fixture,
        ],
    )
    @given(**param_strategies)
    def _prop(**kwargs: Any) -> None:
        nonlocal examples_tested
        args = [kwargs[p] for p in param_names]

        for idx, clause in enumerate(meta.requires):
            val: PropLike = clause.predicate(*args)
            if isinstance(val, Prop):
                lbl = _clause_label(clause, idx)
                if lbl not in skipped_req:
                    skipped_req.append(lbl)
                continue
            executed_req_indices.add(idx)
            assume(bool(val))

        orig_args = copy.deepcopy(args)
        result = fn(*copy.deepcopy(args))
        examples_tested += 1

        for idx, clause in enumerate(meta.ensures):
            val = clause.predicate(*orig_args, result)
            if isinstance(val, Prop):
                lbl = _clause_label(clause, idx)
                if lbl not in skipped_ens:
                    skipped_ens.append(lbl)
                continue
            executed_ens_indices.add(idx)
            if not bool(val):
                lbl = _clause_label(clause, idx)
                raise AssertionError(
                    f"Postcondition {lbl} failed on args={orig_args!r}, result={result!r}"
                )

    try:
        _prop()
        return PBTReport(
            function_name=_fn_name(fn),
            passed=True,
            examples_tested=examples_tested,
            executed_requires=len(executed_req_indices),
            executed_ensures=len(executed_ens_indices),
            skipped_prop_requires=skipped_req,
            skipped_prop_ensures=skipped_ens,
        )
    except Exception as exc:  # noqa: BLE001
        return PBTReport(
            function_name=_fn_name(fn),
            passed=False,
            examples_tested=examples_tested,
            executed_requires=len(executed_req_indices),
            executed_ensures=len(executed_ens_indices),
            skipped_prop_requires=skipped_req,
            skipped_prop_ensures=skipped_ens,
            failure_message=str(exc),
        )


def check_differential(
    fn_reference: Callable[..., Any],
    fn_candidate: Callable[..., Any],
    *,
    arg_strategies: dict[str, SearchStrategy[Any]],
    precondition: Callable[..., bool] | None = None,
    max_examples: int = 100,
) -> PBTReport:
    """Differentially fuzz `fn_candidate` against `fn_reference` for identical outputs & exceptions."""
    param_names = list(arg_strategies.keys())
    examples_tested = 0

    @settings(
        max_examples=max_examples,
        derandomize=True,
        database=None,
        suppress_health_check=[HealthCheck.filter_too_much, HealthCheck.too_slow],
    )
    @given(**arg_strategies)
    def _prop(**kwargs: Any) -> None:
        nonlocal examples_tested
        args = [kwargs[p] for p in param_names]
        if precondition is not None:
            assume(precondition(*args))

        ref_exc: type[BaseException] | None = None
        cand_exc: type[BaseException] | None = None
        ref_val: Any = None
        cand_val: Any = None

        try:
            ref_val = fn_reference(*copy.deepcopy(args))
        except BaseException as exc:  # noqa: BLE001
            ref_exc = type(exc)

        try:
            cand_val = fn_candidate(*copy.deepcopy(args))
        except BaseException as exc:  # noqa: BLE001
            cand_exc = type(exc)

        examples_tested += 1

        if ref_exc is not None or cand_exc is not None:
            if ref_exc is not cand_exc:
                raise AssertionError(
                    f"Exception mismatch on args={args!r}: "
                    f"reference raised {ref_exc}, candidate raised {cand_exc}"
                )
        elif ref_val != cand_val:
            raise AssertionError(
                f"Output mismatch on args={args!r}: "
                f"reference={ref_val!r}, candidate={cand_val!r}"
            )

    try:
        _prop()
        return PBTReport(
            function_name=f"{_fn_name(fn_reference)} vs {_fn_name(fn_candidate)}",
            passed=True,
            examples_tested=examples_tested,
        )
    except Exception as exc:  # noqa: BLE001
        return PBTReport(
            function_name=f"{_fn_name(fn_reference)} vs {_fn_name(fn_candidate)}",
            passed=False,
            examples_tested=examples_tested,
            failure_message=str(exc),
        )


def check_compiled_binary(
    spec_fn: Callable[..., Any],
    binary_fn: Callable[..., Any],
    *,
    max_examples: int = 100,
    strategies: dict[str, SearchStrategy[Any]] | None = None,
    compare_against_spec_body: bool = False,
    reference_fn: Callable[..., Any] | None = None,
) -> PBTReport:
    """Hook `verleank.pbt` directly onto a compiled `.so`/`.dylib` Python wrapper function.

    1. Binds the exact signature and `@requires`/`@ensures`/`@strategy` contracts from `spec_fn`
       onto `binary_fn` and runs `check_function` directly on the compiled binary.
    2. When `compare_against_spec_body=True` (or `reference_fn` is provided), also differentially
       fuzzes `binary_fn` against `reference_fn or spec_fn` (checking identical outputs & exceptions).
    """

    @functools.wraps(spec_fn)
    def _bound(*args: Any, **kwargs: Any) -> Any:
        return binary_fn(*args, **kwargs)

    # Create fresh metadata copy so mutating `_bound` never mutates `spec_fn`.
    spec_meta = get_metadata(spec_fn)
    setattr(_bound, "__pyspec__", copy.deepcopy(spec_meta))

    contract_report = check_function(_bound, max_examples=max_examples, strategies=strategies)
    diff_target = reference_fn if reference_fn is not None else (spec_fn if compare_against_spec_body else None)
    if not contract_report.passed or diff_target is None:
        return contract_report

    sig = inspect.signature(spec_fn)
    hints = get_type_hints(spec_fn)
    arg_strategies: dict[str, SearchStrategy[Any]] = {}
    for pname in sig.parameters:
        if strategies is not None and pname in strategies:
            arg_strategies[pname] = strategies[pname]
        elif pname in spec_meta.strategies:
            strat = spec_meta.strategies[pname]
            if not isinstance(strat, SearchStrategy):
                raise TypeError(f"@strategy for parameter '{pname}' must be a SearchStrategy.")
            arg_strategies[pname] = strat
        else:
            arg_strategies[pname] = strategy_for_type(hints[pname])

    def _pre(*args: Any) -> bool:
        for clause in spec_meta.requires:
            val = clause.predicate(*copy.deepcopy(args))
            if isinstance(val, Prop):
                continue
            if not bool(val):
                return False
        return True

    diff_report = check_differential(
        diff_target,
        binary_fn,
        arg_strategies=arg_strategies,
        precondition=_pre if spec_meta.requires else None,
        max_examples=max_examples,
    )
    if not diff_report.passed:
        return diff_report

    return PBTReport(
        function_name=f"{_fn_name(spec_fn)} [binary]",
        passed=True,
        examples_tested=contract_report.examples_tested + diff_report.examples_tested,
        executed_requires=contract_report.executed_requires,
        executed_ensures=contract_report.executed_ensures,
        skipped_prop_requires=contract_report.skipped_prop_requires,
        skipped_prop_ensures=contract_report.skipped_prop_ensures,
    )
