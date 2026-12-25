"""Regression tests for the pyspec soundness audit (ADR-031).

Each program below was accepted by an earlier checker and produced a Lean definition whose meaning
differed from CPython (name capture, shadowed builtins, aliasing, partial indexing, identity tests, ...).
Stage 2 must now reject every one of them.
"""

from __future__ import annotations

import ast

import pytest

from pyspec.ast_lower import LowerError, lower_module_strict
from pyspec.checker import check_ast, check_source
from pyspec.transpiler import transpile_source

_PRELUDE = (
    'from __future__ import annotations\n'
    'from pyspec import *\n'
    'from pyspec.predicates import *\n'
    'from dataclasses import dataclass, field\n'
    'from typing import Optional, TypeAlias\n'
    'from collections.abc import Sequence, Callable\n'
)

_REJECTED: dict[str, str] = {
    'F1a local true': _PRELUDE + '''
def f(x: bool) -> bool:
    true = x
    return True
''',
    'F1b param none': _PRELUDE + '''
def g(none: Optional[int]) -> Optional[int]:
    return None
''',
    'F1c local false': _PRELUDE + '''
def h(x: int) -> bool:
    false = x > 0
    return False
''',
    'F1d global true': _PRELUDE + '''
true: bool = False

def f(x: int) -> bool:
    return True
''',
    'F2a spec decide': _PRELUDE + '''
@spec
def decide(p: bool) -> bool:
    return not p

def f(a: int, b: int) -> bool:
    return a < b
''',
    'F2b spec id filterMap': _PRELUDE + '''
@spec
def id(x: Optional[int]) -> Optional[int]:
    return None

def f(xs: list[int]) -> list[int]:
    return [i for i in range(5) if i > 1]
''',
    'F2c fwd id': _PRELUDE + '''
def f(x: int) -> int:
    return id(x)

@spec
def id(x: int) -> int:
    return x + 1
''',
    'F3a shadow abs/min/len': _PRELUDE + '''
def abs(x: int) -> int:
    return x + 1

def min(a: int, b: int) -> int:
    return a

def len(xs: list[int]) -> int:
    return 7

def f(x: int, xs: list[int]) -> int:
    return abs(x) + min(x, 100) + len(xs)
''',
    'F3b shadow range': _PRELUDE + '''
def range(n: int) -> list[int]:
    return [n, n]

def f(n: int) -> list[int]:
    return [i for i in range(n)]
''',
    'F3c shadow get_or': '''from __future__ import annotations

def get_or(xs: list[int], i: int, d: int) -> int:
    return d

def f(xs: list[int]) -> int:
    return get_or(xs, 0, -1)
''',
    'F3d import alias': '''from __future__ import annotations

from pyspec import requires, ensures, target
from pyspec.predicates import fmod as fdiv
from pyspec.predicates import strictly_sorted as sorted_list

def f(a: int, b: int) -> int:
    return fdiv(a, b)

def g(xs: list[int]) -> bool:
    return sorted_list(xs)
''',
    'F4a is list/int exec': _PRELUDE + '''
def f(xs: list[int], ys: list[int]) -> bool:
    return xs is ys

def g(a: int, b: int) -> bool:
    return (a + 1000) is (b + 1000)
''',
    'F4b is contract': _PRELUDE + '''
@ensures(lambda xs, res: res is not xs)
@target
def copy_list(xs: list[int]) -> list[int]:
    ...
''',
    'F4c id()/hash() contract': _PRELUDE + '''
@requires(lambda xs, ys: id(xs) == id(ys))
@target
def f(xs: list[int], ys: list[int]) -> int:
    ...

@requires(lambda a, b: hash(a) == hash(b))
@target
def g(a: int, b: int) -> int:
    ...
''',
    'F5 nested tuple': _PRELUDE + '''
def f(p: tuple[int, tuple[int, int]], q: tuple[int, tuple[int, int]]) -> bool:
    return p[1] == q[1]
''',
    'F6 predicate= kw': _PRELUDE + '''
@requires(predicate=lambda x: x > 0)
@ensures(predicate=lambda x, res: res > x)
@target
def f(x: int) -> int:
    ...
''',
    'F7a contract neg index': _PRELUDE + '''
@requires(lambda xs, i: -len(xs) <= i < len(xs))
@ensures(lambda xs, i, res: res == xs[i])
@target
def f(xs: list[int], i: int) -> int:
    ...
''',
    'F7b spec xs[i-1]': _PRELUDE + '''
@spec
def adjacent_sorted(xs: list[int]) -> PropLike:
    return all(xs[i - 1] <= xs[i] for i in range(len(xs)))
''',
    'F8 str(bool) contract': _PRELUDE + '''
@ensures(lambda x, res: str(res) != "False")
@target
def f(x: int) -> bool:
    ...

@ensures(lambda b, res: res == str(b))
@target
def g(flag: bool) -> str:
    ...
''',
    'F9 ~bool contract': _PRELUDE + '''
@requires(lambda x: ~(x > 0))
@target
def f(x: int) -> int:
    ...
''',
    'F11a global captured by param': _PRELUDE + '''
LIMIT: int = 10

@requires(lambda a: a < LIMIT)
@target
def f(LIMIT: int) -> int:
    ...
''',
    'F11b global res captured': _PRELUDE + '''
res: int = 0

@ensures(lambda x, r: r == res)
@target
def f(x: int) -> int:
    ...
''',
    'F11c kwonly default lambda': _PRELUDE + '''
k: int = 100

@requires(lambda x, *, k=5: x > k)
@target
def c(x: int) -> int:
    ...
''',
    'F12 _x unused-param capture': _PRELUDE + '''
_limit: int = 5

@requires(lambda xs, limit: len(xs) < _limit)
@target
def f(xs: list[int], limit: int) -> int:
    ...
''',
    'F13a comp temp _i_lo': _PRELUDE + '''
def f(_i_lo: int) -> list[int]:
    return [i for i in range(1, _i_lo)]
''',
    'F13b loop temp _j_nat global': _PRELUDE + '''
_j_nat: int = 100

def g(n: int) -> int:
    total = 0
    for j in range(n):
        total += _j_nat
    return total
''',
    'F14a __opt_x_0': _PRELUDE + '''
def f(x: Optional[int], __opt_x_0: int) -> int:
    if x is None:
        return 0
    return x + __opt_x_0
''',
    'F14b c_spec': _PRELUDE + '''
def c() -> int:
    return 5

def f(c_spec: int) -> int:
    return c() + c_spec
''',
    'F16 generator bound capture': _PRELUDE + '''
@spec
def p(xs: list[int], i: int) -> PropLike:
    return all(get_or(xs, i, 0) > 0 for i in range(i))
''',
    'F17a inductive fwd const': _PRELUDE + '''
@inductive
def reach(a: int, b: int) -> Prop:
    @rule
    def step(a: int, b: int) -> Prop:
        return implies(b == a + STEP, reach(a, b))

STEP: int = 2
''',
    'F18 variant widening': _PRELUDE + '''
@dataclass(frozen=True)
class Ok:
    v: int

@dataclass(frozen=True)
class Err:
    code: int

Result: TypeAlias = Ok | Err

@ensures(lambda x, res: exists(Ok, lambda r: res == r))
@target
def f(x: int) -> Ok:
    ...
''',
}


@pytest.mark.parametrize("name", sorted(_REJECTED))
def test_stage2_rejects_soundness_repro(name: str) -> None:
    errors, _ = check_ast(_REJECTED[name])
    assert errors, f"Stage 2 accepted soundness repro {name!r}"


@pytest.mark.parametrize(
    "source",
    [
        # `ty: ignore` / `type: ignore` comments are banned outright (Stage 1 bypass).
        "def f(x: int) -> str:\n    return x  # type: ignore\n",
        "def f(x: int) -> str:\n    return x  # ty: ignore[invalid-return-type]\n",
        # Strict frozen-dataclass form.
        "from dataclasses import dataclass\n\n@dataclass(frozen=True, eq=False)\nclass P:\n    x: int\n",
        # Non-ASCII identifiers.
        "def f(\u00e9: int) -> int:\n    return \u00e9\n",
    ],
)
def test_stage2_rejects_hardening_rules(source: str) -> None:
    errors, _ = check_ast("from __future__ import annotations\n" + source)
    assert errors


def test_contract_parameter_named_like_function_parameters_still_passes() -> None:
    src = _PRELUDE + '''
@requires(lambda xs, limit: limit >= 0)
@ensures(lambda xs, limit, res: res <= limit)
@target
def clamp_len(xs: list[int], limit: int) -> int:
    ...
'''
    assert check_source(src, run_stage1=False).ok


# Builtin and method calls that Python accepts but the lowering does not translate (ADR-048):
# (expression, result type, error code, text of the error message)
_UNTRANSLATED_CALLS = [
    ("max(xs)", "int", "E_PARTIAL", "max_range(xs, 0, len(xs))"),
    ("min(xs)", "int", "E_PARTIAL", "min_range(xs, 0, len(xs))"),
    ("max([x for x in xs])", "int", "E_PARTIAL", "max_range"),
    ("max(x for x in xs)", "int", "E_PARTIAL", "max_range"),
    ("max(xs, default=0)", "int", "E_PARTIAL", "max_range"),
    ("max(a, b, 3)", "int", "E_SOUNDNESS", "max(a, max(b, c))"),
    ("max(a, b, key=abs)", "int", "E_SOUNDNESS", "exactly 2"),
    ("max(*xs, *xs)", "int", "E_SOUNDNESS", "exactly 2"),
    ("str()", "str", "E_SOUNDNESS", "exactly 1"),
    ("xs.index(a)", "int", "E_PARTIAL", "first_index_of(xs, v)"),
    ("xs.count(a)", "int", "E_SOUNDNESS", "len([x for x in xs if x == v])"),
    ("s.index(s)", "int", "E_SOUNDNESS", "'.index()' is not supported"),
    ("s.count(s)", "int", "E_SOUNDNESS", "'.count()' is not supported"),
    ("s.upper()", "str", "E_SOUNDNESS", "'.upper()' is not supported"),
    ("a.bit_length()", "int", "E_SOUNDNESS", "'.bit_length()' is not supported"),
    ("list(xs)", "list[int]", "E_SOUNDNESS", "[x for x in xs]"),
    ("list(range(a))", "list[int]", "E_SOUNDNESS", "[x for x in xs]"),
    ("len(range(a))", "int", "E_CONTROL_FLOW", "`for` loop or comprehension"),
    ("a in range(b)", "bool", "E_CONTROL_FLOW", "`for` loop or comprehension"),
    ("[i for i in range(0, a, 2)]", "list[int]", "E_CONTROL_FLOW", "no step"),
]


def _body_and_contract(expr: str, result: str) -> tuple[str, str]:
    params = "xs: list[int], s: str, a: int, b: int"
    body = f"{_PRELUDE}\n@target\ndef f({params}) -> {result}:\n    return {expr}\n"
    contract = (
        f"{_PRELUDE}\n@target\n@ensures(lambda xs, s, a, b, res: res == ({expr}))\n"
        f"def f({params}) -> {result}:\n    ...\n"
    )
    return body, contract


@pytest.mark.parametrize(("expr", "result", "code", "text"), _UNTRANSLATED_CALLS, ids=[c[0] for c in _UNTRANSLATED_CALLS])
def test_calls_the_lowering_does_not_translate_are_rejected(expr: str, result: str, code: str, text: str) -> None:
    for source in _body_and_contract(expr, result):
        errors, _ = check_ast(source)
        assert any(e.code == code and text in e.message and e.line > 0 for e in errors), errors


def test_range_step_is_rejected_in_for_loops() -> None:
    errors, _ = check_ast(
        _PRELUDE + "\ndef f(n: int) -> int:\n    t: int = 0\n    for i in range(0, n, 2):\n        t = t + i\n    return t\n"
    )
    assert [e.code for e in errors] == ["E_CONTROL_FLOW"]


@pytest.mark.parametrize(
    ("expr", "result"),
    [
        ("max_range(xs, 0, len(xs))", "int | None"),
        ("min_range(xs, 0, len(xs))", "int | None"),
        ("first_index_of(xs, a)", "int | None"),
        ("len([x for x in xs if x == a])", "int"),
        ("max(a, max(b, 3))", "int"),
        ("[x for x in xs]", "list[int]"),
        ("xs.copy()", "list[int]"),
    ],
)
def test_replacements_named_in_the_error_messages_work(expr: str, result: str) -> None:
    for source in _body_and_contract(expr, result):
        assert transpile_source(source)


def test_lowering_itself_rejects_unknown_functions_in_formulas() -> None:
    """Second line of defence: Lean reads `max xs` as a function, so this contract compiled but compared
    `max xs` and `max ys` as functions, and `max(xs) != max(ys)` was provable for equal maxima."""
    source = _PRELUDE + """
@target
@ensures(lambda xs, ys, res: max(xs) != max(ys))
def f(xs: list[int], ys: list[int]) -> int:
    ...
"""
    with pytest.raises(LowerError, match="Unknown function 'max' with 1 argument"):
        lower_module_strict(ast.parse(source))


def test_lowering_errors_name_the_line_and_the_source() -> None:
    source = "def f(xs: list[int]) -> int:\n    return xs.index(3)\n"
    with pytest.raises(LowerError, match=r"\(line 2\): xs\.index\(3\)"):
        lower_module_strict(ast.parse(source))
