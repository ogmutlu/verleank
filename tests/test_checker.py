"""Stage 1 (`ty`) and Stage 2 (pure total immutable AST soundness & positivity) checker tests."""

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
    assert res.effects["isqrt"].is_contract_only


def test_valid_total_helpers_comprehensions_and_guarded_indexing() -> None:
    src = """
from pyspec.predicates import fdiv, fmod, get_opt, get_or, safe_div, safe_mod, slice_list

def total_ops(xs: list[int], d: int, idx: int) -> list[int]:
    q: int | None = safe_div(7, d)
    r: int | None = safe_mod(7, d)
    fq: int = fdiv(7, d)
    fr: int = fmod(7, d)
    first: int | None = get_opt(xs, 0)
    fallback: int = get_or(xs, idx, fq + fr)
    sub: list[int] = slice_list(xs, 0, len(xs))
    base: int = 0 if q is None or r is None else q + r
    if first is None:
        return [x + base for x in sub if x >= 0]
    return [xs[i] + fallback for i in range(len(xs))]

def guarded_reads(xs: list[int], i: int, pair: tuple[int, int]) -> int:
    if i < 0 or i >= len(xs):
        return pair[0] + pair[1]
    a: int = xs[i]
    if 0 <= i < len(xs):
        return a + xs[i]
    return a
"""
    res = check_source(src, run_stage1=True)
    assert res.ok, [str(e) for e in res.all_errors]


def test_valid_shared_immutable_list_reads() -> None:
    """Because containers are strictly immutable, passing `xs` twice or rebinding is safe."""
    src = """
def combine(a: list[int], b: list[int]) -> int:
    return len(a) + len(b)

def caller(xs: list[int]) -> list[int]:
    ys: list[int] = xs
    n: int = combine(xs, ys)
    return xs + [n]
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
    if 0 <= u < len(g.adj):
        return v in g.adj[u]
    return False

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


# --- Stage 2 pure immutability (Level 2) rejections ---


@pytest.mark.parametrize(
    "bad_src",
    [
        """
def mut_append(xs: list[int]) -> list[int]:
    xs.append(1)
    return xs
""",
        """
def mut_extend(xs: list[int], ys: list[int]) -> list[int]:
    xs.extend(ys)
    return xs
""",
        """
def mut_pop(xs: list[int]) -> list[int]:
    xs.pop()
    return xs
""",
        """
def mut_sort(xs: list[int]) -> list[int]:
    xs.sort()
    return xs
""",
        """
def mut_sub(xs: list[int]) -> list[int]:
    if len(xs) > 0:
        xs[0] = 99
    return xs
""",
        """
def mut_iadd(xs: list[int]) -> list[int]:
    xs += [1]
    return xs
""",
    ],
)
def test_rejects_all_container_mutation(bad_src: str) -> None:
    assert "E_MUTATION" in _codes(bad_src)


# --- Stage 2 totality (Option A) rejections ---


@pytest.mark.parametrize(
    "bad_src",
    [
        """
def raw_div(a: int, b: int) -> int:
    return a // b
""",
        """
def raw_mod(a: int, b: int) -> int:
    return a % b
""",
        """
def raw_raise(x: int) -> int:
    raise ValueError("nope")
""",
        """
def raw_try(x: int) -> int:
    try:
        return x
    except ValueError:
        return 0
""",
        """
def raw_slice(xs: list[int]) -> list[int]:
    return xs[1:-1]
""",
        """
def unguarded_idx(xs: list[int], i: int) -> int:
    return xs[i]
""",
        """
def negative_idx(xs: list[int]) -> int:
    return xs[-1]
""",
        """
def dynamic_tuple_idx(t: tuple[int, int], i: int) -> int:
    return t[i]
""",
    ],
)
def test_rejects_partial_and_throwing_constructs(bad_src: str) -> None:
    codes = _codes(bad_src)
    assert codes & {"E_PARTIAL", "E_SOUNDNESS", "E_CONTROL_FLOW"}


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
    if 0 <= len(xs):
        return xs[b]
    return 0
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


# --- Dead-type (`dict`/`set`) rejections & Python-only `@oracle` boundary ---


@pytest.mark.parametrize(
    "bad_src",
    [
        """
def bad_dict_ann(m: dict[int, int]) -> int:
    return len(m)
""",
        """
def bad_dict_lit() -> int:
    m = {1: 2}
    return len(m)
""",
        """
def bad_dict_ctor() -> int:
    m = dict()
    return len(m)
""",
        """
def bad_set_lit() -> int:
    s = {1, 2}
    return len(s)
""",
        """
def bad_set_ctor() -> int:
    s = set()
    return len(s)
""",
    ],
)
def test_rejects_dict_and_set_in_pyspec(bad_src: str) -> None:
    assert "E_TYPE" in _codes(bad_src)


def test_python_only_oracle_and_private_helper_allow_arbitrary_python() -> None:
    src = """
from pyspec import ensures, oracle, requires, target

@target
@requires(lambda xs: len(xs) >= 0)
@ensures(lambda xs, res: res >= 0)
def count_distinct(xs: list[int]) -> int:
    ...

def _oracle_normalize(xs: list[int]) -> list[int]:
    out: list[int] = []
    for x in xs[0:len(xs)]:
        try:
            out.append(x // 1 + x % 1)
        except ZeroDivisionError:
            raise ValueError("impossible")
    out.sort()
    return out

@oracle(for_="count_distinct")
def brute_distinct(xs: list[int]) -> int:
    norm = _oracle_normalize(xs)
    seen: set[int] = set()
    freq: dict[int, int] = {}
    for i in range(len(norm)):
        val = norm[i]
        seen.add(val)
        freq[val] = freq.get(val, 0) + 1
    return len(seen)
"""
    res = check_source(src, run_stage1=True)
    assert res.ok, [str(e) for e in res.all_errors]
    assert res.effects["brute_distinct"].is_oracle is True
    assert res.effects["_oracle_normalize"].is_oracle is True
    assert res.effects["count_distinct"].is_oracle is False


@pytest.mark.parametrize(
    "bad_src",
    [
        """
from pyspec import oracle, target

@oracle(for_="f")
def ora(x: int) -> int:
    return x // 2

@target
def f(x: int) -> int:
    return ora(x)
""",
        """
from pyspec import ensures, oracle, target

@oracle(for_="f")
def ora(x: int) -> int:
    return x

@target
@ensures(lambda x, r: r == ora(x))
def f(x: int) -> int:
    ...
""",
        """
from pyspec import oracle, spec, target

@oracle(for_="f")
def ora(x: int) -> int:
    return x

@spec
def helper(x: int) -> int:
    return ora(x)

@target
def f(x: int) -> int:
    ...
""",
        """
from pyspec import oracle, target

@target
@oracle(for_="f")
def f(x: int) -> int:
    return x
""",
    ],
)
def test_rejects_non_oracle_calling_or_combining_with_oracle(bad_src: str) -> None:
    assert "E_SOUNDNESS" in _codes(bad_src)
