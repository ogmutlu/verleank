"""Specification decorators and loop-annotation helpers for `pyspec`.

Decorators preserve the underlying function signature for `ty`
while attaching structured metadata (`SpecMetadata`) consumed by `verleank.pbt` and
`pyspec.transpiler`.
"""

from __future__ import annotations

import functools
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Literal, ParamSpec, TypeVar, overload

from pyspec.logic import Prop, PropLike

P = ParamSpec("P")
R = TypeVar("R")
F = TypeVar("F", bound=Callable[..., object])

PBTRelation = Literal["exact", "contract_and_status"]
ImplSource = Literal["lean", "python"]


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
    target_impl: ImplSource = "lean"
    target_ffi: bool = True
    target_pbt_relation: PBTRelation | None = None
    oracle_for: str | None = None
    is_lean_spec: bool = False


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
    impl: ImplSource = "lean",
    ffi: bool = True,
    pbt_relation: PBTRelation | None = None,
) -> Callable[[Callable[P, R]], Callable[P, R]]: ...


def target(
    fn: Callable[P, R] | None = None,
    *,
    impl: ImplSource = "lean",
    ffi: bool = True,
    pbt_relation: PBTRelation | None = None,
) -> Callable[P, R] | Callable[[Callable[P, R]], Callable[P, R]]:
    """Mark a top-level verification entrypoint (executable body or `...` stub).

    Supports `@target`, `@target(impl="python")`, and `@target(ffi=True, pbt_relation=...)`:
    - `impl="lean"` (default): synthesize and prove `Impl.<name>` in `lean/Impl.lean`.
    - `impl="python"`: prove the transpiled Python function body itself (`GeneratedSpec.<name>_spec`)
      satisfies its `@requires`/`@ensures` contract without writing `lean/Impl.lean`.
    """

    def decorator(inner: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(inner)
        meta.is_target = True
        meta.target_impl = impl
        meta.target_ffi = ffi
        meta.target_pbt_relation = pbt_relation
        return inner

    if fn is not None:
        return decorator(fn)
    return decorator


def oracle(
    for_: str | Callable[..., object],
) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Mark a Python-only executable PBT/benchmark oracle for a `@target` function.

    Oracles are strictly Python-side (never transpiled to Lean and exempt from the
    pure `pyspec` subset restrictions—arbitrary Python such as `set`, `dict`,
    mutation, `//`, `%`, and stdlib libraries may be used). Non-oracle code and
    contracts may not call an `@oracle` function.
    """
    target_name = for_ if isinstance(for_, str) else str(getattr(for_, "__name__", ""))

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(fn)
        meta.oracle_for = target_name
        return fn

    return decorator


def inductive(fn: Callable[P, Prop]) -> Callable[P, Prop]:
    """Mark a Horn-clause inductive predicate (`@inductive` with nested `@rule` definitions).

    Calling an `@inductive` predicate at runtime (e.g., inside a contract evaluated by PBT)
    returns a non-executable `Prop` sentinel so `verleank.pbt` skips and reports the clause.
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


def lean_spec(fn: Callable[P, R]) -> Callable[P, R]:
    """Mark a `@target` whose ground-truth specification is extended/strengthened in `lean/Spec.lean`.

    Requires `idiomatic_spec = true` (default). Instead of biconditional `Spec ↔ GeneratedSpec`,
    `SpecEquiv` proves one-way Hoare-consequence strengthening (`GeneratedSpec.<fn>_pre → Spec.<fn>_pre`
    and `Spec.<fn>_post → GeneratedSpec.<fn>_post`), allowing `lean/Spec.lean` to add richer
    Lean `Prop` clauses while Python keeps executable `bool` contracts, ADTs, and oracles.
    """
    meta = get_metadata(fn)
    meta.is_lean_spec = True
    return fn


def strategy(**param_strategies: object) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Attach custom Hypothesis strategies for parameters when testing via `verleank.pbt`."""

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(fn)
        meta.strategies.update(param_strategies)
        return fn

    return decorator


def variant(measure: int) -> None:
    """Optional termination measure for recursive functions (`termination_by`) and `while` loops (a `vcgen` hint).

    No-op at runtime.
    """
    _ = measure
