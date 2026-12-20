"""Regression tests for the pyspec soundness audit (ADR-031).

Each program below was accepted by an earlier checker and produced a Lean definition whose meaning
differed from CPython (name capture, shadowed builtins, aliasing, partial indexing, identity tests, ...).
Stage 2 must now reject every one of them.
"""

from __future__ import annotations

import pytest

from pyspec.checker import check_ast, check_source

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
