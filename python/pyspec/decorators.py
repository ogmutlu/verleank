"""Specification decorators and loop-annotation helpers for `pyspec`.

Decorators preserve the underlying function signature for `ty`
while attaching structured metadata (`SpecMetadata`) consumed by `pyspec.pbt` and
`pyspec.transpiler`.
"""

from __future__ import annotations

import functools
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Literal, ParamSpec, TypeVar, cast, overload

from pyspec.logic import Prop, PropLike

P = ParamSpec("P")
R = TypeVar("R")
F = TypeVar("F", bound=Callable[..., object])

PBTRelation = Literal["exact", "contract_and_status"]


@dataclass
class ContractClause:
    """Single `@requires` or `@ensures` clause attached to a function."""

    kind: str  # "requires" | "ensures"
    predicate: Callable[..., PropLike]
    label: str = ""


@dataclass
class SpecMetadata:
    """Metadata attached as `__pyspec__` on decorated functions."""

    requires: list[ContractClause] = field(default_factory=list)
    ensures: list[ContractClause] = field(default_factory=list)
    strategies: dict[str, object] = field(default_factory=dict)
    is_ghost: bool = False
    is_inductive: bool = False
    is_rule: bool = False
    is_target: bool = False
    target_ffi: bool = True
    target_pbt_relation: PBTRelation | None = None
    oracle_for: str | None = None
    lean_target: str | None = None


def get_metadata(fn: object) -> SpecMetadata:
    """Retrieve or initialize `SpecMetadata` attached to `fn`."""
    meta = getattr(fn, "__pyspec__", None)
    if isinstance(meta, SpecMetadata):
        return meta
    meta = SpecMetadata()
    setattr(fn, "__pyspec__", meta)
    return meta


def requires(
    predicate: Callable[..., PropLike], *, label: str = ""
) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Attach a precondition clause (`@requires(lambda ...: ...)`) to a function."""

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(fn)
        # Decorators execute bottom-up, so insert at 0 to preserve source order.
        meta.requires.insert(0, ContractClause(kind="requires", predicate=predicate, label=label))
        return fn

    return decorator


def ensures(
    predicate: Callable[..., PropLike], *, label: str = ""
) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Attach a postcondition clause (`@ensures(lambda ..., res: ...)`) to a function."""

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(fn)
        meta.ensures.insert(0, ContractClause(kind="ensures", predicate=predicate, label=label))
        return fn

    return decorator


def spec(fn: Callable[P, R]) -> Callable[P, R]:
    """Mark a pure mathematical ghost function (specification-only, transpiles to Lean `def`)."""
    meta = get_metadata(fn)
    meta.is_ghost = True
    return fn


@overload
def target(fn: Callable[P, R]) -> Callable[P, R]: ...


@overload
def target(
    fn: None = None,
    *,
    ffi: bool = True,
    pbt_relation: PBTRelation | None = None,
) -> Callable[[Callable[P, R]], Callable[P, R]]: ...


def target(
    fn: Callable[P, R] | None = None,
    *,
    ffi: bool = True,
    pbt_relation: PBTRelation | None = None,
) -> Callable[P, R] | Callable[[Callable[P, R]], Callable[P, R]]:
    """Mark a top-level verification entrypoint (executable body or `...` stub).

    Supports both `@target` and `@target(ffi=True, pbt_relation=...)`.
    """

    def decorator(inner: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(inner)
        meta.is_target = True
        meta.target_ffi = ffi
        meta.target_pbt_relation = pbt_relation
        return inner

    if fn is not None:
        return decorator(fn)
    return decorator


def oracle(
    for_: str | Callable[..., object],
) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Mark an executable PBT oracle for a `@target` function (never a verification target)."""
    target_name = for_ if isinstance(for_, str) else str(getattr(for_, "__name__", ""))

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(fn)
        meta.oracle_for = target_name
        return fn

    return decorator


def inductive(fn: Callable[P, Prop]) -> Callable[P, Prop]:
    """Mark a Horn-clause inductive predicate (`@inductive` with nested `@rule` definitions).

    Calling an `@inductive` predicate at runtime (e.g., inside a contract evaluated by PBT)
    returns a non-executable `Prop` sentinel so `pyspec.pbt` skips and reports the clause.
    """
    existing = get_metadata(fn)
    existing.is_inductive = True

    @functools.wraps(fn)
    def wrapper(*args: P.args, **kwargs: P.kwargs) -> Prop:
        _ = (args, kwargs)
        return Prop(str(getattr(fn, "__name__", "inductive")))

    setattr(wrapper, "__pyspec__", existing)
    return wrapper


def rule(fn: Callable[P, Prop]) -> Callable[P, Prop]:
    """Mark an introduction rule inside an `@inductive` predicate definition."""
    meta = get_metadata(fn)
    meta.is_rule = True
    return fn


def lean_spec(lean_name: str) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Bind a typed Python stub to an existing Lean declaration (Tier B escape hatch)."""

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        existing = get_metadata(fn)
        existing.lean_target = lean_name
        ret_ann = fn.__annotations__.get("return")
        is_prop_ret = ret_ann is Prop or ret_ann == "Prop" or ret_ann == "PropLike"
        if not is_prop_ret:
            return fn

        @functools.wraps(fn)
        def wrapper(*args: P.args, **kwargs: P.kwargs) -> R:
            res = fn(*args, **kwargs)
            if res is None:
                return cast(R, Prop(lean_name))
            return res

        setattr(wrapper, "__pyspec__", existing)
        return wrapper

    return decorator


def strategy(**param_strategies: object) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Attach custom Hypothesis strategies for parameters when testing via `pyspec.pbt`."""

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(fn)
        meta.strategies.update(param_strategies)
        return fn

    return decorator


def invariant(cond: PropLike) -> None:
    """Optional loop invariant hint inside a `while` / `for` loop (no-op at runtime)."""
    _ = cond


def variant(measure: int) -> None:
    """Optional loop termination measure hint (no-op at runtime)."""
    _ = measure
