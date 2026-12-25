"""Random contract generator shared by the contract differential test and the wrapper precondition test.

Every generated expression is well typed and total, so the only acceptable outcomes are a rejection by
the front end or a Lean proposition with the same truth value as the Python predicate.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, fields, is_dataclass
from typing import Any

from pyspec.transpiler_core import PyParam

PRELUDE = '''from __future__ import annotations

from dataclasses import dataclass
from typing import TypeAlias

from pyspec import (
    PropLike, all_unique, count_p, ensures, exists_in_range, fdiv, first_index_of, fmod, forall_in_range, get_opt,
    get_or, iff, implies, max_range, perm, requires, safe_div, safe_mod, same_elems, slice_list, sorted_list,
    spec, sum_range, target,
)


@dataclass(frozen=True)
class Pt:
    x: int
    ok: bool


@dataclass(frozen=True)
class Row:
    items: list[int]
    pair: tuple[int, bool]


@dataclass(frozen=True)
class Box:
    v: int | None
    k: int


@dataclass(frozen=True)
class Dot:
    n: int


@dataclass(frozen=True)
class Seg:
    a: Pt
    b: int


@dataclass(frozen=True)
class Nil:
    pass


Shape: TypeAlias = Dot | Seg | Nil

LIMIT: int = 2


@spec
def weight(shape: Shape) -> int:
    match shape:
        case Dot(n=n):
            return n
        case Seg(a=p, b=b):
            return p.x + b
        case _:
            return 0


@spec
def near(a: int, flag: bool) -> bool:
    return flag and a < 2


@spec
def swap(p: tuple[int, int]) -> tuple[int, int]:
    return (p[1], p[0])


@spec
def holds(shape: Shape, k: int) -> PropLike:
    match shape:
        case Dot(n=n):
            return n <= k and k != 2
        case Seg(a=p, b=_):
            return (p.x, p.ok) == (k, k > 0)
        case Nil():
            return k == 0


'''

SCALARS = ("int", "bool", "str")
LISTS = (
    "list[int]", "list[bool]", "list[Pt]", "list[Shape]", "list[tuple[int, int]]", "list[list[int]]",
    "list[int | None]",
)
TUPLES = ("tuple[int, int]", "tuple[int, bool]", "tuple[list[int], int]", "tuple[int, bool, str]")
OPTIONS = ("int | None", "Pt | None")
CLASSES = ("Pt", "Row", "Box", "Shape")
TYPES = (*SCALARS, *LISTS, *TUPLES, *OPTIONS, *CLASSES)
# The types that `match` helpers inspect.
MATCHED = (*SCALARS, "Pt", "Box", "Shape", "int | None")

_TUPLE_ITEMS = {
    "tuple[int, int]": ("int", "int"),
    "tuple[int, bool]": ("int", "bool"),
    "tuple[list[int], int]": ("list[int]", "int"),
    "tuple[int, bool, str]": ("int", "bool", "str"),
}
_FIELDS = {
    "Pt": {"x": "int", "ok": "bool"},
    "Row": {"items": "list[int]", "pair": "tuple[int, bool]"},
    "Box": {"v": "int | None", "k": "int"},
}
_SHAPES = {"Dot": {"n": "int"}, "Seg": {"a": "Pt", "b": "int"}, "Nil": {}}


class ContractGen:
    """Draws well-typed contract expressions over the variables in scope.

    The pseudo-type `formula` is a `bool` expression that may also use `Prop` helpers and compare unions. The front
    end rejects those as part of a value (`test_values_that_lean_cannot_compute_are_rejected`).
    """

    def __init__(self, rng: random.Random, *, unguarded: bool = False, body: bool = False) -> None:
        self.rng = rng
        self.fresh = 0
        self.quantifiers = True
        self.helpers: list[str] = []
        # Also index lists anywhere, which the checker rejects because it can raise.
        self.unguarded = unguarded
        # Only what a function body may contain: no `in`, `implies`, `iff`, lambda or `Prop` helper.
        self.body = body

    def var(self) -> str:
        self.fresh += 1
        return f"v{self.fresh}"

    def expr(self, ty: str, env: dict[str, str], depth: int) -> str:
        """An expression of type `ty`; at depth 0 only variables, projections and literals."""
        if depth > 0 and self.rng.random() < 0.8:
            groups = [group for group in self.operations(ty, env, depth) if group]
            if groups:
                return self.rng.choice(self.rng.choice(groups))()
        return self.leaf(ty, env)

    def leaf(self, ty: str, env: dict[str, str]) -> str:
        if ty == "formula":
            ty = "bool"
        found = [name for name, var_ty in env.items() if var_ty == ty]
        for name, var_ty in env.items():
            found += [f"{name}[{i}]" for i, item in enumerate(_TUPLE_ITEMS.get(var_ty, ())) if item == ty]
            found += [f"{name}.{field}" for field, field_ty in _FIELDS.get(var_ty, {}).items() if field_ty == ty]
        return self.rng.choice(found) if found and self.rng.random() < 0.85 else self.literal(ty, env)

    def literal(self, ty: str, env: dict[str, str]) -> str:
        rng = self.rng

        def e(t: str) -> str:
            return self.leaf(t, env)

        if ty == "int":
            return rng.choice(("-2", "-1", "0", "1", "2", "3", "LIMIT"))
        if ty == "bool":
            return rng.choice(("True", "False"))
        if ty == "str":
            return repr(rng.choice(("", "a", "-1", "é")))
        if ty in OPTIONS:
            return "None" if rng.random() < 0.5 else e(ty.removesuffix(" | None"))
        if ty == "list[int | None]" and self.body:
            return f"[{self.option('int | None', env)}]"
        if ty == "list[int | None]":
            items = [e("int"), rng.choice(("None", self.option("int | None", env))), *(e("int") for _ in range(rng.randint(0, 1)))]
            return f"[{', '.join(rng.sample(items, len(items)))}]"
        if ty in LISTS:
            return f"[{', '.join(e(ty[5:-1]) for _ in range(rng.randint(1, 2)))}]"
        if ty in TUPLES:
            return f"({', '.join(self.expr(t, env, rng.randint(0, 1)) for t in _TUPLE_ITEMS[ty])})"
        if ty == "Pt":
            return f"Pt({e('int')}, {self.expr('bool', env, 1)})"
        if ty == "Row":
            return f"Row(pair={e('tuple[int, bool]')}, items={e('list[int]')})"
        if ty == "Box":
            return f"Box({e('int | None')}, {e('int')})"
        return rng.choice((f"Dot({e('int')})", f"Seg({e('Pt')}, {e('int')})", "Nil()"))

    def option(self, ty: str, env: dict[str, str]) -> str:
        """An expression whose static type is the optional type `ty`, never a bare value or `None`.

        `None == None` and `None is None` do not tell Lean the type of `None`."""
        names = [name for name, var_ty in env.items() if var_ty == ty]
        if names and self.rng.random() < 0.7:
            return self.rng.choice(names)
        elem = ty.removesuffix(" | None")
        return f"get_opt({self.leaf(f'list[{elem}]', env)}, {self.leaf('int', env)})"

    def operations(self, ty: str, env: dict[str, str], depth: int) -> list[list[Callable[[], str]]]:
        """Groups of ways to build a `ty` from smaller expressions; every group is equally likely."""

        def e(t: str) -> str:
            return self.expr(t, env, depth - 1)

        def call(name: str, *types: str) -> Callable[[], str]:
            return lambda: f"{name}({', '.join(e(t) for t in types)})"

        def infix(op: str, left: str, right: str) -> Callable[[], str]:
            return lambda: f"({e(left)} {op} {e(right)})"

        if ty in ("bool", "formula"):
            return self.boolean_operations(env, depth, ty)
        choose: list[Callable[[], str]] = [lambda: f"({e(ty)} if {e('bool')} else {e(ty)})"]
        if ty == "int":
            return [
                choose,
                [infix("+", "int", "int"), infix("-", "int", "int"), infix("*", "int", "int")],
                [lambda: f"(-{e('int')})", call("abs", "int"), call("min", "int", "int"), call("max", "int", "int")],
                [call("fdiv", "int", "int"), call("fmod", "int", "int")],
                [lambda ls=ls: f"len({e(ls)})" for ls in (*LISTS, "str")],
                [call("get_or", "list[int]", "int", "int"), call("sum_range", "list[int]", "int", "int")],
                [] if self.body else [lambda: self.predicate_call("count_p", env, depth)],
                [lambda: f"{self.leaf('list[int]', env)}[{e('int')}]"] if self.unguarded else [],
                [call("weight", "Shape")],
                [lambda i=i: f"swap({e('tuple[int, int]')})[{i}]" for i in (0, 1)],
            ]
        if ty == "str":
            return [choose, [infix("+", "str", "str"), call("str", "int")]]
        if ty in OPTIONS:
            elem = ty.removesuffix(" | None")
            groups: list[list[Callable[[], str]]] = [
                [
                    lambda: f"({e(ty)} if {e('bool')} else {self.option(ty, env)})",
                    lambda: f"(None if {e('bool')} else {e(elem)})",
                    lambda: f"({e(elem)} if {e('bool')} else None)",
                ],
                [call("get_opt", f"list[{elem}]", "int")],
            ]
            if elem == "int":
                groups += [
                    [call("safe_div", "int", "int"), call("safe_mod", "int", "int")],
                    [call("max_range", "list[int]", "int", "int"), call("first_index_of", "list[int]", "int")],
                ]
            return groups
        if ty in LISTS:
            groups = [choose, [infix("+", ty, ty)], [call("slice_list", ty, "int", "int")]]
            if self.quantifiers:
                groups.append([lambda src=src: self.comprehension(ty, src, env, depth) for src in ("range", *LISTS)])
            return groups
        if ty == "Box":
            return [choose, [lambda: f"Box({e('int')}, {e('int')})"]]
        if ty == "tuple[int, int]":
            return [choose, [call("swap", ty)]]
        return [choose]

    def comprehension(self, ty: str, source: str, env: dict[str, str], depth: int) -> str:
        """A list comprehension of type `ty` over a range or a list of type `source`."""
        v = self.rng.choice(list(env)) if source != "range" and self.rng.random() < 0.3 else self.var()
        inner = {**env, v: "int" if source == "range" else source[5:-1]}
        if source == "range":
            bounds = ", ".join(self.expr("int", env, depth - 1) for _ in range(self.rng.randint(1, 2)))
            items = f"range({bounds})"
        else:
            items = self.expr(source, env, depth - 1)
        elem = ty[5:-1]
        item = self.expr(elem, inner, depth - 1)
        if elem in OPTIONS and (self.body or item == "None"):  # Nothing tells Lean the type of `len([None for ...])`.
            item = self.option(elem, inner)
        guard = f" if {self.expr('bool', inner, 1)}" if self.rng.random() < 0.4 else ""
        if self.body and "[" in items:  # See `test_index_loop_over_filtered_literal_compiles`.
            guard = ""
        return f"[{item} for {v} in {items}{guard}]"

    def boolean_operations(self, env: dict[str, str], depth: int, kind: str) -> list[list[Callable[[], str]]]:
        rng = self.rng
        # Lean derives no decidable equality for unions, so only a proposition may compare them.
        comparable = [t for t in TYPES if kind == "formula" or "Shape" not in t]

        def e(t: str) -> str:
            return self.expr(t, env, depth - 1)

        def compare(ty: str, op: str) -> str:
            left, right = self.option(ty, env) if ty in OPTIONS else e(ty), e(ty)
            return f"({left} {op} {right})" if rng.random() < 0.5 else f"({right} {op} {left})"

        def chain(op: str) -> str:
            more = f" {rng.choice(('<', '<=', '>', '>=', '==', '!='))} {e('int')}" if rng.random() < 0.4 else ""
            return f"({e('int')} {op} {e('int')}{more})"

        def member(ty: str, op: str) -> str:
            return f"({e(ty[5:-1])} {op} {e(ty)})"

        def guard(inner: dict[str, str]) -> str:
            return f" if {self.expr('bool', inner, 1)}" if rng.random() < 0.3 else ""

        def quantified_range(name: str) -> str:
            v = self.var()
            inner = {**env, v: "int"}
            bounds = e("int") if rng.random() < 0.5 else f"{e('int')}, {e('int')}"
            return f"{name}({self.expr(kind, inner, depth - 1)} for {v} in range({bounds}){guard(inner)})"

        def quantified_list(name: str, ty: str) -> str:
            # Some binders reuse a name in scope, usually with another type.
            v = rng.choice(list(env)) if rng.random() < 0.3 else self.var()
            inner = {**env, v: ty[5:-1]}
            return f"{name}({self.expr(kind, inner, depth - 1)} for {v} in {e(ty)}{guard(inner)})"

        def every_index() -> str:
            xs, v = rng.choice([name for name, ty in env.items() if ty == "list[int]"]), self.var()
            return f"all({xs}[{v}] {rng.choice(('<=', '!='))} {e('int')} for {v} in range(len({xs})))"

        def guarded_index() -> str:
            xs = rng.choice([name for name, ty in env.items() if ty == "list[int]"])
            i = rng.choice([name for name, ty in env.items() if ty == "int"])
            return f"(0 <= {i} and {i} < len({xs}) and {xs}[{i}] {rng.choice(('<=', '!='))} {e('int')})"

        groups: list[list[Callable[[], str]]] = [
            [lambda t=t, op=op: compare(t, op) for t in comparable for op in ("==", "!=")],
            [lambda op=op: chain(op) for op in ("<", "<=", ">", ">=", "==", "!=")],
            [lambda op=op: f"({e('str')} {op} {e('str')})" for op in ("<", "<=", ">", ">=")],
            [
                lambda: f"({e(kind)} and {e(kind)})",
                lambda: f"({e(kind)} or {e(kind)})",
                lambda: f"(not {e(kind)})",
                lambda: f"({e(kind)} if {e('bool')} else {e(kind)})",
                lambda: f"({e(kind)} {rng.choice(('==', '!='))} {e(kind)})",
            ],
            [
                lambda t=t, op=op: f"({self.option(t, env)} {op} None)"
                for t in OPTIONS
                for op in ("is", "is not")
            ],
            [
                lambda: f"near({e('int')}, {e('bool')})",
                lambda: f"sorted_list({e('list[int]')})",
                lambda: f"all_unique({e('list[int]')})",
                lambda: f"perm({e('list[int]')}, {e('list[int]')})",
                lambda: f"same_elems({e('list[int]')}, {e('list[int]')})",
            ],
        ]
        if not self.body:
            groups += [
                [lambda t=t, op=op: member(t, op) for t in LISTS if t[5:-1] in comparable for op in ("in", "not in")],
                [
                    # `implies` evaluates both arguments, but the proof ignores an error in the second one if the first
                    # is `False`. That only matters below `forall` and `exists`; elsewhere the checker rejects it.
                    lambda: f"implies({e(kind)}, {e(kind)})" if not self.unguarded else f"iff({e(kind)}, {e(kind)})",
                    lambda: f"iff({e(kind)}, {e(kind)})",
                ],
                [lambda n=n: self.predicate_call(n, env, depth) for n in ("forall_in_range", "exists_in_range")],
            ]
        if kind == "formula":
            groups.append([lambda: f"holds({e('Shape')}, {e('int')})"])
            # A branch that Lean can compute next to one that it cannot.
            groups.append(
                [
                    lambda: f"({self.leaf('bool', env)} if {e('bool')} else holds({e('Shape')}, {e('int')}))",
                    lambda: f"(({e('Shape')} == {e('Shape')}) if {e('bool')} else {e('bool')})",
                ]
            )
            groups.append([lambda t=t: f"{self.match_helper(t)}({e(t)}, {e('int')})" for t in MATCHED if t not in OPTIONS])
            groups.append([lambda: f"{self.match_helper('int | None')}({self.option('int | None', env)}, {e('int')})"])
        if self.quantifiers:
            groups.append([lambda n=n: quantified_range(n) for n in ("all", "any")])
            groups.append([lambda n=n, t=t: quantified_list(n, t) for n in ("all", "any") for t in LISTS])
            groups.append([lambda n=n: f"{n}({e('list[bool]')})" for n in ("all", "any")])
            if "list[int]" in env.values():
                groups.append([every_index, *([guarded_index] if "int" in env.values() and not self.body else [])])
        return groups

    def match_helper(self, ty: str) -> str:
        """Define a `Prop` helper that matches a `ty` with random patterns, and return its name."""
        name = f"case_{self.rng.getrandbits(40)}"
        lines = ["@spec", f"def {name}(s: {ty}, k: int) -> PropLike:", "    match s:"]
        outer, self.quantifiers = self.quantifiers, False
        patterns = [self.pattern(ty, top=True) for _ in range(self.rng.randint(1, 3))]
        patterns = [p for p in patterns if p[0] != "_"]
        patterns += [("None", {}), ("v", {"v": ty.removesuffix(" | None")})] if ty in OPTIONS else [("_", {})]
        for pattern, bound in patterns:
            lines += [f"        case {pattern}:", f"            return {self.expr('bool', {'k': 'int', **bound}, 1)}"]
        self.quantifiers = outer
        self.helpers.append("\n".join([*lines, "", "", ""]))
        return name

    def pattern(self, ty: str, *, top: bool = False) -> tuple[str, dict[str, str]]:
        """A pattern for a `ty` and the types of the variables that it binds."""
        rng = self.rng
        ty = ty.removesuffix(" | None") if top else ty
        literals = {
            "int": ("0", "1", "-1", "1 | 2", "0 | -2 | 3"),
            "bool": ("True", "False", "True | False"),
            "str": ("''", "'a'", "'a' | 'é'"),
        }
        if not top and rng.random() < 0.5:
            v, w = self.var(), self.var()
            return rng.choice([(v, {v: ty}), (v, {v: ty}), ("_", {}), (f"_ as {v}", {v: ty}), (f"{w} as {v}", {v: ty, w: ty})])
        if ty in literals:
            text = rng.choice(literals[ty])
            v = self.var()
            return rng.choice([(text, {}), (text, {}), (f"{text} as {v}", {v: ty})])
        if ty in OPTIONS:
            v = self.var()
            return rng.choice([("None", {}), ("1", {}), ("-1 | 2", {}), ("None | 1", {}), (f"None as {v}", {v: ty}), (f"1 as {v}", {v: "int"})])
        if ty not in ("Shape", "Pt", "Box"):
            return "_", {}
        if ty == "Shape" and rng.random() < 0.2:
            return "Dot(0 | 1) | Nil()", {}
        name = rng.choice(tuple(_SHAPES)) if ty == "Shape" else ty
        parts = {field: self.pattern(field_ty) for field, field_ty in (_SHAPES.get(name) or _FIELDS.get(name, {})).items()}
        keywords = rng.random() < 0.5
        text = f"{name}({', '.join(f'{f}={p}' if keywords else p for f, (p, _) in parts.items())})"
        variables = {v: t for _, bound in parts.values() for v, t in bound.items()}
        if rng.random() < 0.3:
            v = self.var()
            return f"{text} as {v}", {**variables, v: ty}
        return text, variables

    def predicate_call(self, name: str, env: dict[str, str], depth: int) -> str:
        v, ty = self.var(), self.rng.choice(LISTS)
        pred = f"lambda {v}: {self.expr('bool', {**env, v: ty[5:-1]}, max(depth - 1, 1))}"
        xs, lo, hi = self.leaf(ty, env), self.leaf("int", env), self.leaf("int", env)
        return f"{name}({pred}, {xs}, {lo}, {hi})" if name == "count_p" else f"{name}({xs}, {lo}, {hi}, {pred})"


@dataclass(frozen=True)
class Contract:
    """`subject == value` (or `iff`): setting `subject` to `value` makes it true, almost anything else false."""

    params: dict[str, str]
    subject: str
    value: str
    helpers: str = ""

    @property
    def clause(self) -> str:
        if self.params[self.subject] == "bool":
            return f"iff({self.subject}, {self.value})"
        return f"{self.subject} == {self.value}"


def random_contracts(
    rng: random.Random,
    types: Sequence[str],
    subject: str,
    depth: int,
    *,
    unguarded: bool = False,
    body: bool = False,
) -> Iterator[Contract]:
    """One contract for every operation that yields one of `types`, in an endless loop.

    With `body`, a function body may return the value of the contract."""
    while True:
        for ty in types:
            # The number of operations does not depend on the random choices made for the operands.
            count = len(_flatten(ContractGen(rng, unguarded=unguarded, body=body), ty, _environment(rng, types), depth))
            for k in range(count):
                env = _environment(rng, types)
                gen = ContractGen(rng, unguarded=unguarded, body=body)
                value = _flatten(gen, ty, env, depth)[k]()
                yield Contract({**env, subject: ty}, subject, value, "".join(gen.helpers))


def random_match_helpers(rng: random.Random) -> Iterator[tuple[str, str, str]]:
    """The name, the matched type and the source of random `match` helpers, in an endless loop."""
    while True:
        for ty in MATCHED:
            gen = ContractGen(rng)
            name = gen.match_helper(ty)
            yield name, ty, gen.helpers[0]


def _environment(rng: random.Random, types: Sequence[str]) -> dict[str, str]:
    # An `int` and a `list[int]` parameter make every indexing operation available.
    fixed = [t for t in ("int", "list[int]") if t in types]
    return {f"a{i}": ty for i, ty in enumerate([*fixed, *rng.choices(types, k=2)])}


def _flatten(gen: ContractGen, ty: str, env: dict[str, str], depth: int) -> list[Callable[[], str]]:
    groups = gen.operations("formula" if ty == "bool" and not gen.body else ty, env, depth)
    return [operation for group in groups for operation in group]


def random_value(rng: random.Random, ty: str, ns: Any) -> Any:
    """A small random value of `ty`, built with the classes found in `ns`."""

    def v(t: str) -> Any:
        return random_value(rng, t, ns)

    if ty == "int":
        return rng.randint(-3, 4)
    if ty == "bool":
        return rng.random() < 0.5
    if ty == "str":
        return rng.choice(("", "a", "-1", "é", "a\nb", '"\\'))
    if ty in OPTIONS:
        return None if rng.random() < 0.3 else v(ty.removesuffix(" | None"))
    if ty in LISTS:
        return [v(ty[5:-1]) for _ in range(rng.randint(0, 3))]
    if ty in TUPLES:
        return tuple(v(t) for t in _TUPLE_ITEMS[ty])
    if ty == "Pt":
        return ns.Pt(x=v("int"), ok=v("bool"))
    if ty == "Row":
        return ns.Row(items=v("list[int]"), pair=v("tuple[int, bool]"))
    if ty == "Box":
        return ns.Box(v=v("int | None"), k=v("int"))
    return rng.choice((lambda: ns.Dot(n=v("int")), lambda: ns.Seg(a=v("Pt"), b=v("int")), lambda: ns.Nil()))()


def rebuild(value: Any, ns: Any) -> Any:
    """`value` with every dataclass replaced by the class of the same name in `ns`."""
    if isinstance(value, (list, tuple)):
        return type(value)(rebuild(item, ns) for item in value)
    if is_dataclass(value) and not isinstance(value, type):
        return getattr(ns, type(value).__name__)(**{f.name: rebuild(getattr(value, f.name), ns) for f in fields(value)})
    return value


def lean_value(value: Any, ty: str) -> str:
    """`value` as a Lean term of the type `pyspec` gives to `ty`."""
    if ty == "bool":
        return "true" if value else "false"
    if ty == "int":
        return f"({value} : Int)"
    if ty == "str":
        body = "".join(c if c.isalnum() or c == "-" else f"\\u{ord(c):04x}" for c in value)
        return f'"{body}"'
    if ty in OPTIONS:
        return "none" if value is None else f"(some {lean_value(value, ty.removesuffix(' | None'))})"
    if ty in LISTS:
        return "#[" + ", ".join(lean_value(item, ty[5:-1]) for item in value) + "]"
    if ty in TUPLES:
        return "(" + ", ".join(lean_value(v, t) for v, t in zip(value, _TUPLE_ITEMS[ty], strict=True)) + ")"
    assert is_dataclass(value)
    name = type(value).__name__
    ctor = f"{name}.mk" if name in _FIELDS else f"Shape.{name}"
    types = _FIELDS.get(name) or _SHAPES[name]
    return f"({' '.join([ctor, *(lean_value(getattr(value, f.name), types[f.name]) for f in fields(value))])})"


def lean_term(value: Any) -> str:
    """A formula of `transpiler_core` as a Lean term; the constructors take the fields in the order of the dataclass."""
    if isinstance(value, list):
        return f"#[{', '.join(map(lean_term, value))}]"
    if isinstance(value, (bool, int, str)):
        return lean_value(value, type(value).__name__)
    name = "mk" if isinstance(value, PyParam) else type(value).__name__
    return f"(.{' '.join([name, *(lean_term(getattr(value, f.name)) for f in fields(value))])})"
