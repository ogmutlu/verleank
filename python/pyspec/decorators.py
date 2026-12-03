"""Specification decorators and loop-annotation helpers for `pyspec`.

Decorators preserve the underlying function signature for `mypy --strict` / `pyright`
while attaching structured metadata (`SpecMetadata`) consumed by `pyspec.pbt` and
`pyspec.transpiler`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import ParamSpec, TypeVar

from pyspec.logic import Prop, PropLike

P = ParamSpec("P")
R = TypeVar("R")
F = TypeVar("F", bound=Callable[..., object])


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


def inductive(fn: Callable[P, Prop]) -> Callable[P, Prop]:
    """Mark a Horn-clause inductive predicate (`@inductive` with nested `@rule` definitions)."""
    meta = get_metadata(fn)
    meta.is_inductive = True
    return fn


def rule(fn: Callable[P, Prop]) -> Callable[P, Prop]:
    """Mark an introduction rule inside an `@inductive` predicate definition."""
    meta = get_metadata(fn)
    meta.is_rule = True
    return fn


def lean_spec(lean_name: str) -> Callable[[Callable[P, R]], Callable[P, R]]:
    """Bind a typed Python stub to an existing Lean declaration (Tier B escape hatch)."""

    def decorator(fn: Callable[P, R]) -> Callable[P, R]:
        meta = get_metadata(fn)
        meta.lean_target = lean_name
        return fn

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
