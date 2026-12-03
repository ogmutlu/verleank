"""Stage 1 (`ty` default + `mypy` optional) and Stage 2 (AST soundness, aliasing, positivity) checker tests."""

from __future__ import annotations

import pytest

from pyspec.checker import check_source


def _codes(source: str, *, run_stage1: bool = False) -> set[str]:
    res = check_source(source, run_stage1=run_stage1)
    return {e.code for e in res.all_errors}


# --- Stage 1 + Stage 2 valid acceptance tests ---


def test_valid_pure_function_passes_both_stages() -> None:
    src = """
from pyspec.decorators import ensures, requires

@requires(lambda n: n >= 0)
@ensures(lambda n, res: res * res <= n and n < (res + 1) * (res + 1))
def isqrt(n: int) -> int:
    '''Floor integer square root.'''
    ...
"""
    res = check_source(src, run_stage1=True)
    assert res.ok, [str(e) for e in res.all_errors]
    assert not res.effects["isqrt"].uses_pycompat
    assert not res.effects["isqrt"].is_fallible
    assert res.effects["isqrt"].is_contract_only


def test_valid_copy_prevents_aliasing() -> None:
    src = """
def duplicate_and_append(xs: list[int], v: int) -> list[int]:
    ys: list[int] = xs.copy()
    ys.append(v)
    if len(xs) > 0:
        return ys
    return xs
"""
    res = check_source(src, run_stage1=True)
    assert res.ok, [str(e) for e in res.all_errors]
    assert not res.effects["duplicate_and_append"].is_fallible


def test_valid_move_without_subsequent_use() -> None:
    src = """
def move_only(xs: list[int]) -> list[int]:
    ys: list[int] = xs
    ys.append(1)
    return ys
"""
    res = check_source(src, run_stage1=True)
    assert res.ok, [str(e) for e in res.all_errors]


def test_valid_frozen_dataclass_and_inductive() -> None:
    src = """
from dataclasses import dataclass
from pyspec.decorators import inductive, rule, spec
from pyspec.logic import Prop, implies

@dataclass(frozen=True)
class Graph:
    adj: list[list[int]]

@spec
def has_edge(g: Graph, u: int, v: int) -> bool:
    return 0 <= u < len(g.adj) and v in g.adj[u]

@inductive
def reachable(g: Graph, u: int, v: int) -> Prop:
    @rule
    def refl(g: Graph, u: int) -> Prop:
        return reachable(g, u, u)

    @rule
    def step(g: Graph, u: int, w: int, v: int) -> Prop:
        return implies(has_edge(g, u, w) & reachable(g, w, v), reachable(g, u, v))
"""
    res = check_source(src, run_stage1=True)
    assert res.ok, [str(e) for e in res.all_errors]
    assert res.effects["reachable"].is_inductive
    assert res.effects["has_edge"].is_ghost


# --- Stage 1 (`ty`) type-checking & soundness rejections ---


def test_rejects_untyped_function() -> None:
    src = """
def untyped(x):
    return x + 1
"""
    res = check_source(src, run_stage1=True)
    assert not res.ok
    assert any(e.code == "E_TYPE" for e in res.stage2_errors)


def test_stage1_rejects_type_mismatch() -> None:
    src = """
def bad_ret(x: int) -> str:
    return x + 1
"""
    res = check_source(src, run_stage1=True)
    assert not res.ok
    assert any(e.code == "E_STAGE1_TYPE" for e in res.stage1_errors)


def test_stage1_ty_rejects_missing_type_argument() -> None:
    src = """
def raw_list(xs: list) -> int:
    return len(xs)
"""
    res = check_source(src, run_stage1=True)
    assert not res.ok
    assert any(e.code == "E_STAGE1_TYPE" for e in res.stage1_errors)


@pytest.mark.parametrize(
    "comment",
    [
        "# type: ignore",
        "# ty: ignore",
    ],
)
def test_stage1_ty_rejects_ignore_comment_smuggling(comment: str) -> None:
    src = f"""
def bad_ret(x: int) -> str:
    return x  {comment}
"""
    res = check_source(src, run_stage1=True)
    assert not res.ok
    assert any(e.code == "E_STAGE1_TYPE" for e in res.stage1_errors)


def test_stage1_ty_rejects_missing_return_in_real_function() -> None:
    src = """
def forgot_return(x: int) -> int:
    if x > 0:
        return x
"""
    res = check_source(src, run_stage1=True)
    assert not res.ok
    assert any(e.code == "E_STAGE1_TYPE" for e in res.stage1_errors)


def test_stage1_mypy_fallback_supported() -> None:
    src = """
def bad_ret(x: int) -> str:
    return x + 1
"""
    res = check_source(src, run_stage1=True, type_checker="mypy")
    assert not res.ok
    assert any(e.code == "E_STAGE1_TYPE" for e in res.stage1_errors)


# --- Stage 2 aliasing / single-ownership rejections ---


def test_rejects_use_after_move_alias() -> None:
    src = """
def aliased(xs: list[int]) -> list[int]:
    ys: list[int] = xs
    ys.append(1)
    xs.append(2)
    return ys
"""
    assert "E_ALIAS" in _codes(src)


def test_rejects_duplicate_mutable_call_args() -> None:
    src = """
def combine(a: list[int], b: list[int]) -> int:
    return len(a) + len(b)

def caller(xs: list[int]) -> int:
    return combine(xs, xs)
"""
    assert "E_ALIAS" in _codes(src)


def test_rejects_self_extend_aliasing() -> None:
    src = """
def bad_extend(xs: list[int]) -> list[int]:
    xs.extend(xs)
    return xs
"""
    assert "E_ALIAS" in _codes(src)


def test_rejects_move_inside_loop() -> None:
    src = """
def move_in_loop(xs: list[int], n: int) -> int:
    acc: int = 0
    for i in range(n):
        ys: list[int] = xs
        acc += len(ys)
    return acc
"""
    assert "E_ALIAS" in _codes(src)


def test_rejects_chained_assignment() -> None:
    src = """
def chained(xs: list[int]) -> list[int]:
    a = b = xs
    return a
"""
    assert "E_ALIAS" in _codes(src)


# --- Stage 2 soundness lockdown rejections ---


@pytest.mark.parametrize(
    "bad_src",
    [
        """
from typing import Any
def f(x: Any) -> int:
    return 1
""",
        """
from typing import cast
def f(x: int) -> int:
    return cast(int, x)
""",
        """
def f(s: str) -> int:
    return eval(s)
""",
        """
def f(s: str) -> None:
    exec(s)
""",
        """
def f(x: int) -> None:
    setattr(x, "a", 1)
""",
        """
def f(x: int) -> int:
    return getattr(x, "real")
""",
        """
SHARED: list[int] = [1, 2, 3]
def f() -> int:
    return len(SHARED)
""",
        """
X: int = 1
def f() -> int:
    global X
    X = 2
    return X
""",
        """
from dataclasses import dataclass
@dataclass
class MutableBox:
    val: int
""",
        """
class PlainClass:
    val: int
""",
        """
def f(*args: int) -> int:
    return 0
""",
    ],
)
def test_soundness_lockdown_rejects_unsafe_constructs(bad_src: str) -> None:
    codes = _codes(bad_src)
    assert codes & {"E_SOUNDNESS", "E_TYPE"}, f"Expected rejection, got {codes}"


# --- Stage 2 int/bool conflation rejections ---


@pytest.mark.parametrize(
    "bad_src",
    [
        """
def f(x: int) -> bool:
    return x == True
""",
        """
def f(b: bool) -> int:
    return b + 1
""",
        """
def f() -> int:
    return True + False
""",
        """
def f(x: int) -> int:
    if x:
        return 1
    return 0
""",
        """
def f(xs: list[int], b: bool) -> int:
    return xs[b]
""",
        """
def f(b: bool) -> bool:
    return b < 2
""",
    ],
)
def test_rejects_int_bool_conflation(bad_src: str) -> None:
    assert "E_BOOL_INT" in _codes(bad_src)


# --- Stage 2 inductive strict positivity rejections ---


def test_rejects_negated_recursive_inductive_rule() -> None:
    src = """
from pyspec.decorators import inductive, rule
from pyspec.logic import Prop, implies

@inductive
def bad_pred(n: int) -> Prop:
    @rule
    def neg_step(n: int) -> Prop:
        return implies(not bad_pred(n), bad_pred(n + 1))
"""
    assert "E_POSITIVITY" in _codes(src)


def test_rejects_left_of_nested_implies_inductive_rule() -> None:
    src = """
from pyspec.decorators import inductive, rule
from pyspec.logic import Prop, implies

@inductive
def paradox(n: int) -> Prop:
    @rule
    def bad(n: int) -> Prop:
        return implies(implies(paradox(n), False), paradox(n))
"""
    assert "E_POSITIVITY" in _codes(src)


def test_rejects_iff_recursive_inductive_rule() -> None:
    src = """
from pyspec.decorators import inductive, rule
from pyspec.logic import Prop, iff, implies

@inductive
def bad_iff(n: int) -> Prop:
    @rule
    def r(n: int) -> Prop:
        return implies(iff(bad_iff(n), True), bad_iff(n))
"""
    assert "E_POSITIVITY" in _codes(src)


# --- Stage 2 effect inference tests ---


def test_effect_inference_pure_vs_fallible_and_propagation() -> None:
    src = """
def pure_add(a: int, b: int) -> int:
    return a + b

def fallible_div(a: int, b: int) -> int:
    return a // b

def caller_of_fallible(a: int, b: int) -> int:
    return fallible_div(a, b) + 1

def slicer_only(xs: list[int]) -> list[int]:
    return xs[1:-1]
"""
    res = check_source(src, run_stage1=True)
    assert res.ok, [str(e) for e in res.all_errors]
    assert not res.effects["pure_add"].is_fallible
    assert not res.effects["pure_add"].uses_pycompat
    assert res.effects["fallible_div"].is_fallible
    assert res.effects["fallible_div"].uses_pycompat
    assert res.effects["caller_of_fallible"].is_fallible
    assert res.effects["caller_of_fallible"].uses_pycompat
    assert not res.effects["slicer_only"].is_fallible
    assert res.effects["slicer_only"].uses_pycompat
