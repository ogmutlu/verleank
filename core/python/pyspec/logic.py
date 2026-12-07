"""Proof-only logical connectives and quantifiers for `pyspec`.

Fully compatible with Astral `ty`:
- `Prop` marks non-executable mathematical propositions (erased/skipped during PBT,
  translated 1-to-1 to Lean `Prop`).
- `PropLike = bool | Prop` allows mixing executable `bool` clauses with proof-only `Prop` clauses.
- `forall` / `exists` are overloaded for 1–5 bound variables so type checkers infer lambda
  parameter types automatically.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import NoReturn, TypeAlias, TypeVar, overload

T1 = TypeVar("T1")
T2 = TypeVar("T2")
T3 = TypeVar("T3")
T4 = TypeVar("T4")
T5 = TypeVar("T5")


class Prop:
    """Non-executable mathematical proposition (erased at runtime, verified in Lean 4)."""

    __slots__ = ("_label",)

    def __init__(self, label: str = "Prop") -> None:
        self._label = label

    def __bool__(self) -> NoReturn:
        raise TypeError(
            "pyspec.logic.Prop is non-executable and cannot be evaluated as a runtime bool."
        )

    def __and__(self, other: PropLike) -> Prop:
        return Prop("and")

    def __rand__(self, other: PropLike) -> Prop:
        return Prop("and")

    def __or__(self, other: PropLike) -> Prop:
        return Prop("or")

    def __ror__(self, other: PropLike) -> Prop:
        return Prop("or")

    def __invert__(self) -> Prop:
        return Prop("not")

    def __repr__(self) -> str:
        return f"Prop({self._label!r})"


PropLike: TypeAlias = bool | Prop


@overload
def forall(t1: type[T1], pred: Callable[[T1], PropLike], /) -> Prop: ...
@overload
def forall(t1: type[T1], t2: type[T2], pred: Callable[[T1, T2], PropLike], /) -> Prop: ...
@overload
def forall(
    t1: type[T1], t2: type[T2], t3: type[T3], pred: Callable[[T1, T2, T3], PropLike], /
) -> Prop: ...
@overload
def forall(
    t1: type[T1],
    t2: type[T2],
    t3: type[T3],
    t4: type[T4],
    pred: Callable[[T1, T2, T3, T4], PropLike],
    /,
) -> Prop: ...
@overload
def forall(
    t1: type[T1],
    t2: type[T2],
    t3: type[T3],
    t4: type[T4],
    t5: type[T5],
    pred: Callable[[T1, T2, T3, T4, T5], PropLike],
    /,
) -> Prop: ...
def forall(*args: object) -> Prop:
    """Unbounded universal quantifier (non-executable `Prop`, transpiles to Lean `∀`)."""
    return Prop("forall")


@overload
def exists(t1: type[T1], pred: Callable[[T1], PropLike], /) -> Prop: ...
@overload
def exists(t1: type[T1], t2: type[T2], pred: Callable[[T1, T2], PropLike], /) -> Prop: ...
@overload
def exists(
    t1: type[T1], t2: type[T2], t3: type[T3], pred: Callable[[T1, T2, T3], PropLike], /
) -> Prop: ...
@overload
def exists(
    t1: type[T1],
    t2: type[T2],
    t3: type[T3],
    t4: type[T4],
    pred: Callable[[T1, T2, T3, T4], PropLike],
    /,
) -> Prop: ...
@overload
def exists(
    t1: type[T1],
    t2: type[T2],
    t3: type[T3],
    t4: type[T4],
    t5: type[T5],
    pred: Callable[[T1, T2, T3, T4, T5], PropLike],
    /,
) -> Prop: ...
def exists(*args: object) -> Prop:
    """Unbounded existential quantifier (non-executable `Prop`, transpiles to Lean `∃`)."""
    return Prop("exists")


@overload
def implies(p: bool, q: bool) -> bool: ...
@overload
def implies(p: Prop, q: PropLike) -> Prop: ...
@overload
def implies(p: bool, q: Prop) -> Prop: ...
@overload
def implies(p: PropLike, q: PropLike) -> PropLike: ...
def implies(p: PropLike, q: PropLike) -> PropLike:
    """Logical implication: executable when both arguments are `bool`, otherwise `Prop`."""
    if isinstance(p, Prop) or isinstance(q, Prop):
        return Prop("implies")
    return (not p) or q


@overload
def iff(p: bool, q: bool) -> bool: ...
@overload
def iff(p: Prop, q: PropLike) -> Prop: ...
@overload
def iff(p: bool, q: Prop) -> Prop: ...
@overload
def iff(p: PropLike, q: PropLike) -> PropLike: ...
def iff(p: PropLike, q: PropLike) -> PropLike:
    """Logical biconditional: executable when both arguments are `bool`, otherwise `Prop`."""
    if isinstance(p, Prop) or isinstance(q, Prop):
        return Prop("iff")
    return p == q
