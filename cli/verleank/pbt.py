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
import importlib.util
import inspect
import json
import sys
import types
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field, fields, is_dataclass
from pathlib import Path
from typing import Any, Literal, Union, get_args, get_origin, get_type_hints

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


StrategyProfile = Literal["ci", "hunt"]

I64_MIN: int = -(1 << 63)
I64_MAX: int = (1 << 63) - 1
U64_MAX: int = (1 << 64) - 1
F64_EXACT: int = 1 << 53

BOUNDARY_I64: tuple[int, ...] = (
    I64_MIN,
    I64_MIN + 1,
    -(1 << 62),
    -(F64_EXACT + 1),
    -F64_EXACT,
    -(F64_EXACT - 1),
    -(1 << 31) - 1,
    -(1 << 31),
    -2,
    -1,
    0,
    1,
    2,
    (1 << 31) - 1,
    1 << 31,
    F64_EXACT - 1,
    F64_EXACT,
    F64_EXACT + 1,
    F64_EXACT + 2,
    1 << 62,
    I64_MAX - 1,
    I64_MAX,
)


@dataclass(frozen=True)
class Counterexample:
    """Single shrunk counterexample discovered by `verleank hunt` against an external SUT."""

    target: str
    kind: Literal["postcondition", "oracle_mismatch", "exception", "timeout", "crash"]
    args: list[Any]
    sut_outcome: str
    violated: str = ""
    library: str = ""
    expected: Any = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "target": self.target,
            "kind": self.kind,
            "library": self.library,
            "args": self.args,
            "sut_outcome": self.sut_outcome,
            "violated": self.violated,
            "expected": self.expected,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Counterexample:
        kind_raw = str(data.get("kind", "postcondition"))
        kind: Literal["postcondition", "oracle_mismatch", "exception", "timeout", "crash"] = (
            "oracle_mismatch"
            if kind_raw == "oracle_mismatch"
            else (
                "exception"
                if kind_raw == "exception"
                else (
                    "timeout"
                    if kind_raw == "timeout"
                    else ("crash" if kind_raw == "crash" else "postcondition")
                )
            )
        )
        raw_args = data.get("args", [])
        args = list(raw_args) if isinstance(raw_args, list) else [raw_args]
        return cls(
            target=str(data.get("target", "")),
            kind=kind,
            args=args,
            sut_outcome=str(data.get("sut_outcome", "")),
            violated=str(data.get("violated", "")),
            library=str(data.get("library", "")),
            expected=data.get("expected"),
        )


def counterexamples_path(project_dir: Path) -> Path:
    """Return `<project>/pbt/counterexamples.json`."""
    return project_dir / "pbt" / "counterexamples.json"


def load_counterexamples(project_dir: Path, *, target: str | None = None) -> list[Counterexample]:
    """Load persisted `verleank hunt` counterexamples (empty list if file does not exist)."""
    path = counterexamples_path(project_dir)
    if not path.exists():
        return []
    raw = json.loads(path.read_text(encoding="utf-8"))
    items = raw.get("counterexamples", []) if isinstance(raw, dict) else []
    out = [Counterexample.from_dict(item) for item in items if isinstance(item, dict)]
    if target is not None:
        return [ce for ce in out if ce.target == target]
    return out


def save_counterexamples(
    project_dir: Path, entries: Sequence[Counterexample], *, merge: bool = True
) -> Path:
    """Persist counterexamples to `<project>/pbt/counterexamples.json`, deduplicating by (target, args)."""
    path = counterexamples_path(project_dir)
    path.parent.mkdir(parents=True, exist_ok=True)
    combined: list[Counterexample] = load_counterexamples(project_dir) if merge else []
    seen: set[str] = {
        json.dumps([ce.target, ce.args], sort_keys=True, default=repr) for ce in combined
    }
    for ce in entries:
        key = json.dumps([ce.target, ce.args], sort_keys=True, default=repr)
        if key not in seen:
            seen.add(key)
            combined.append(ce)
    payload = {
        "version": 1,
        "counterexamples": [ce.to_dict() for ce in combined],
    }
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return path


_DATACLASS_STRATEGIES: dict[tuple[type, int, int, StrategyProfile], SearchStrategy[Any]] = {}


def strategy_for_type(
    tp: object,
    *,
    int_min: int = -40,
    int_max: int = 40,
    profile: StrategyProfile = "ci",
) -> SearchStrategy[Any]:
    """Derive a Hypothesis strategy from a `pyspec` Python type annotation.

    - `profile="ci"` (default): small, fast deterministic domain for spec sanity checks.
    - `profile="hunt"`: boundary-biased 64-bit integer + larger-sequence domain for bug hunting.
    """
    if tp is int:
        if profile == "hunt":
            return st.one_of(
                st.integers(min_value=-20, max_value=20),
                st.sampled_from(BOUNDARY_I64),
                st.integers(min_value=I64_MIN, max_value=I64_MAX),
            )
        return st.integers(min_value=int_min, max_value=int_max)
    if tp is bool:
        return st.booleans()
    if tp is str:
        return st.text(max_size=20 if profile == "hunt" else 10)
    if tp is type(None):
        return st.none()

    origin = get_origin(tp)
    args = get_args(tp)
    list_max = 25 if profile == "hunt" else 10

    if origin in (list, Sequence):
        elem_t = args[0] if args else int
        return st.lists(
            strategy_for_type(elem_t, int_min=int_min, int_max=int_max, profile=profile),
            max_size=list_max,
        )
    if origin is dict:
        key_t = args[0] if len(args) >= 1 else int
        val_t = args[1] if len(args) >= 2 else int
        return st.dictionaries(
            strategy_for_type(key_t, int_min=int_min, int_max=int_max, profile=profile),
            strategy_for_type(val_t, int_min=int_min, int_max=int_max, profile=profile),
            max_size=8,
        )
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            return st.lists(
                strategy_for_type(args[0], int_min=int_min, int_max=int_max, profile=profile),
                max_size=8,
            ).map(tuple)
        return st.tuples(
            *(strategy_for_type(a, int_min=int_min, int_max=int_max, profile=profile) for a in args)
        )
    if origin in (Union, types.UnionType):
        return st.one_of(
            *(strategy_for_type(a, int_min=int_min, int_max=int_max, profile=profile) for a in args)
        )

    if isinstance(tp, type) and is_dataclass(tp):
        key = (tp, int_min, int_max, profile)
        if key not in _DATACLASS_STRATEGIES:
            # Deferred, so that a recursive type (`Tree = Leaf | Node`) can refer to itself.
            def build() -> SearchStrategy[Any]:
                hints = get_type_hints(tp)
                return st.builds(
                    tp,
                    **{
                        f.name: strategy_for_type(
                            hints.get(f.name, int), int_min=int_min, int_max=int_max, profile=profile
                        )
                        for f in fields(tp)
                    },
                )

            _DATACLASS_STRATEGIES[key] = st.deferred(build)
        return _DATACLASS_STRATEGIES[key]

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
    profile: StrategyProfile = "ci",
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
            param_strategies[pname] = strategy_for_type(hints[pname], profile=profile)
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


# ---------------------------------------------------------------------------
# Reusable runtime helpers for generated `pbt/test_spec_pbt.py` suites
# ---------------------------------------------------------------------------

DEFAULT_PBT_SETTINGS = settings(
    max_examples=80,
    derandomize=True,
    database=None,
    deadline=None,
    suppress_health_check=[HealthCheck.filter_too_much, HealthCheck.too_slow],
)

_SUT_MODULE_CACHE: dict[Path, types.ModuleType | None] = {}


def _load_python_module(path: Path, mod_name: str) -> types.ModuleType:
    spec = importlib.util.spec_from_file_location(mod_name, path)
    assert spec is not None and spec.loader is not None, f"Cannot import {path}"
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def load_spec_module(project_dir: Path, pkg: str) -> types.ModuleType:
    """Import `<project_dir>/spec/spec.py` as a standalone module."""
    return _load_python_module(project_dir.resolve() / "spec" / "spec.py", f"_verleank_spec_{pkg}")


def to_py_value(value: Any) -> Any:
    """Convert NumPy arrays (or any `.tolist()` container) to plain Python lists/scalars."""
    return value.tolist() if hasattr(value, "tolist") else value


def status_tag(value: object) -> object:
    """Coarse outcome tag for `pbt_relation="contract_and_status"` differential checks."""
    if isinstance(value, bool) or value is None:
        return value
    if isinstance(value, list):
        return (len(value) > 0, value[0] if value else None)
    return type(value)


def assume_requires(spec_fn: Callable[..., Any], args: tuple[Any, ...]) -> None:
    """Filter Hypothesis examples by every executable `@requires` clause on `spec_fn`."""
    for clause in get_metadata(spec_fn).requires:
        verdict = clause.predicate(*copy.deepcopy(args))
        if isinstance(verdict, Prop):
            continue
        assume(bool(verdict))


def assert_ensures(
    spec_fn: Callable[..., Any],
    args: tuple[Any, ...],
    result: Any,
    *,
    allow_prop: bool = False,
) -> None:
    """Assert every executable `@ensures` clause on `spec_fn` holds for `(args, result)`."""
    for idx, clause in enumerate(get_metadata(spec_fn).ensures):
        verdict = clause.predicate(*copy.deepcopy(args), result)
        if isinstance(verdict, Prop):
            assert allow_prop, f"Unexpected non-executable Prop clause #{idx} in bool contract"
            continue
        label = clause.label or f"ensures[{idx}]"
        assert bool(verdict), f"@ensures `{label}` failed for args={args!r}, result={result!r}"


def check_result(
    spec_fn: Callable[..., Any],
    args: tuple[Any, ...],
    result: Any,
    *,
    allow_prop: bool = False,
    oracle: Callable[..., Any] | None = None,
    relation: Literal["exact", "contract_and_status"] = "exact",
    check_oracle_ensures: bool = False,
) -> None:
    """Check `result` against `spec_fn`'s `@ensures` contract and optional `@oracle`."""
    got = to_py_value(result)
    assert_ensures(spec_fn, args, got, allow_prop=allow_prop)
    if oracle is not None:
        expected = to_py_value(oracle(*copy.deepcopy(args)))
        if check_oracle_ensures:
            assert_ensures(spec_fn, args, expected, allow_prop=allow_prop)
        if relation == "exact":
            assert got == expected, (
                f"oracle mismatch for args={args!r}: got={got!r}, oracle={expected!r}"
            )
        else:
            assert status_tag(got) == status_tag(expected), (
                f"status mismatch for args={args!r}: got={got!r}, oracle={expected!r}"
            )


def unpack_args(raw: Any, param_names: Sequence[str]) -> tuple[Any, ...]:
    """Normalize a Hypothesis strategy draw (dict or positional tuple) to a positional tuple."""
    return tuple(raw[p] for p in param_names) if isinstance(raw, dict) else tuple(raw)


def ffi_strategy(
    project_dir: Path, target_name: str, spec_fn: Callable[..., Any]
) -> SearchStrategy[Any]:
    """Use `pbt/sut.py`'s `strategy_<target>()` if defined, else derive strategies from `spec_fn`."""
    resolved = project_dir.resolve()
    if resolved not in _SUT_MODULE_CACHE:
        sut_path = resolved / "pbt" / "sut.py"
        loaded: types.ModuleType | None = None
        if sut_path.exists():
            try:
                loaded = _load_python_module(sut_path, f"_verleank_sut_{abs(hash(resolved))}")
            except Exception:  # noqa: BLE001
                loaded = None
        _SUT_MODULE_CACHE[resolved] = loaded
    sut_mod = _SUT_MODULE_CACHE[resolved]
    if sut_mod is not None:
        strat_fn = getattr(sut_mod, f"strategy_{target_name}", None)
        if callable(strat_fn):
            strat: SearchStrategy[Any] = strat_fn()
            return strat
    return st.fixed_dictionaries(strategies_for_function(spec_fn))


def replay_counterexamples(
    project_dir: Path,
    target_name: str,
    spec_fn: Callable[..., Any],
    impl_fn: Callable[..., Any],
    *,
    allow_prop: bool = False,
    oracle: Callable[..., Any] | None = None,
    relation: Literal["exact", "contract_and_status"] = "exact",
) -> None:
    """Replay every saved `verleank hunt` counterexample for `target_name` against `impl_fn`."""
    ces = load_counterexamples(project_dir, target=target_name)
    for ce in ces:
        args = tuple(ce.args)
        got = impl_fn(*copy.deepcopy(args))
        check_result(
            spec_fn,
            args,
            got,
            allow_prop=allow_prop,
            oracle=oracle,
            relation=relation,
        )
