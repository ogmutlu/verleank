"""Thin untrusted frontend adapter lowering CPython `ast.Module` into pure total `PyIR`.

Resolves names, annotations, and syntax into typed PyIR. The verified core consumes
that IR and lowers it directly into pure total LeanIR.
"""

from __future__ import annotations

import ast
import re
from collections.abc import Callable, Generator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from itertools import pairwise, product

from pyspec.checker import (
    FunctionEffects,
    _decorator_name,
    _extract_union_variants,
    _is_frozen_dataclass_decorator,
    _is_type_alias_ann,
    check_ast,
    extract_neg_array_guard,
    extract_pos_array_guard,
    extract_range_len_guard,
    preserves_index_scope,
)
from pyspec.transpiler_core import (
    CmpEq,
    CmpGe,
    CmpGt,
    CmpLe,
    CmpLt,
    CmpNe,
    FAnd,
    FArm,
    FBool,
    FCall,
    FComp,
    FCompare,
    FEach,
    FField,
    FIf,
    FIff,
    FImplies,
    FInt,
    FList,
    FMatch,
    FName,
    FNone,
    FNot,
    FOr,
    FQuant,
    FRange,
    FSome,
    FSpan,
    FStr,
    FTotal,
    FTuple,
    FTupleGet,
    OpAdd,
    OpAnd,
    OpMul,
    OpOr,
    OpSub,
    PEApply,
    PEAscribe,
    PEBinOp,
    PEBool,
    PECall,
    PECmp,
    PECompElem,
    PECompRange,
    PEIf,
    PEInt,
    PELen,
    PEList,
    PENone,
    PEStr,
    PEUnOp,
    PEVar,
    PSForElem,
    PSForRange,
    PSIf,
    PSLet,
    PSMatch,
    PSReturn,
    PSWhile,
    PTBool,
    PTInt,
    PTList,
    PTNamed,
    PTOption,
    PTPair,
    PTProp,
    PTStr,
    PTUnit,
    PatAs,
    PatBool,
    PatCapture,
    PatCtor,
    PatInt,
    PatNone,
    PatOr,
    PatStr,
    PatWildcard,
    PrimConcat,
    PrimCtor,
    PrimDecide,
    PrimFDiv,
    PrimField,
    PrimFMod,
    PrimGetOpt,
    PrimGetOr,
    PrimLiteralIndex,
    PrimOptionToInt,
    PrimProvenIndex,
    PrimSafeDiv,
    PrimSafeMod,
    PrimSlice,
    PrimAll,
    PrimAny,
    PrimSome,
    PrimStrBool,
    PrimStrInt,
    PrimToNat,
    PrimTuple,
    PrimTupleGet,
    PrimUnit,
    PyBinOp,
    PyCmpOp,
    PyCtorDecl,
    PyDataDecl,
    PyExpr,
    PyForm,
    PyFunc,
    PyLogicDecl,
    PyLogicRule,
    PyModule,
    PyParam,
    PyPattern,
    PyStmt,
    PyType,
    UnNeg,
    UnNot,
    is_prop_form,
)


class LowerError(Exception):
    """Raised when an AST construct lies outside the pure total `PyIR` subset."""


def _matches_none(pattern: ast.pattern) -> bool:
    match pattern:
        case ast.MatchSingleton(value=None) | ast.MatchAs(pattern=None):
            return True
        case ast.MatchAs(pattern=sub):
            return sub is not None and _matches_none(sub)
        case ast.MatchOr(patterns=patterns):
            return any(_matches_none(p) for p in patterns)
        case _:
            return False


def lower_type_ast(ann: ast.expr | None) -> PyType:
    if ann is None or (isinstance(ann, ast.Constant) and ann.value is None):
        return PTUnit()
    if isinstance(ann, ast.Name):
        if ann.id == "int":
            return PTInt()
        if ann.id == "bool":
            return PTBool()
        if ann.id == "str":
            return PTStr()
        if ann.id in {"Prop", "PropLike"}:
            return PTProp()
        if ann.id == "None":
            return PTUnit()
        return PTNamed(ann.id)
    if isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name):
        if ann.value.id in {"list", "Sequence"}:
            return PTList(lower_type_ast(ann.slice))
        if ann.value.id == "Optional":
            return PTOption(lower_type_ast(ann.slice))
        if ann.value.id == "tuple":
            items = ann.slice.elts if isinstance(ann.slice, ast.Tuple) else [ann.slice]
            return _tuple_type([lower_type_ast(item) for item in items])
    if isinstance(ann, ast.BinOp) and isinstance(ann.op, ast.BitOr):
        if isinstance(ann.right, ast.Constant) and ann.right.value is None:
            return PTOption(lower_type_ast(ann.left))
        if isinstance(ann.left, ast.Constant) and ann.left.value is None:
            return PTOption(lower_type_ast(ann.right))
    raise LowerError(f"Unsupported type annotation in PyIR: {ast.dump(ann)}")


def _lower_binop(op: ast.operator) -> PyBinOp:
    if isinstance(op, ast.Add):
        return OpAdd()
    if isinstance(op, ast.Sub):
        return OpSub()
    if isinstance(op, ast.Mult):
        return OpMul()
    raise LowerError(f"Unsupported binary operator in pure total PyIR: {type(op).__name__}")


def _lower_cmpop(op: ast.cmpop) -> PyCmpOp:
    if isinstance(op, (ast.Eq, ast.Is)):
        return CmpEq()
    if isinstance(op, (ast.NotEq, ast.IsNot)):
        return CmpNe()
    if isinstance(op, ast.Lt):
        return CmpLt()
    if isinstance(op, ast.LtE):
        return CmpLe()
    if isinstance(op, ast.Gt):
        return CmpGt()
    if isinstance(op, ast.GtE):
        return CmpGe()
    raise LowerError(f"Unsupported comparison operator in PyIR: {type(op).__name__}")


def _tuple_type(items: list[PyType]) -> PyType:
    if not items:
        return PTUnit()
    if len(items) == 1:
        return PTPair(items[0], PTUnit())
    tail = items[-1]
    for item in reversed(items[:-1]):
        tail = PTPair(item, tail)
    return tail


def _tuple_arity(ty: PyType | None) -> int:
    if not isinstance(ty, PTPair):
        return 0
    if isinstance(ty.right, PTUnit):
        return 1
    n = 1
    cur: PyType = ty
    while isinstance(cur, PTPair):
        n += 1
        cur = cur.right
    return n


def _tuple_field(ty: PyType | None, index: int, arity: int) -> PyType | None:
    for _ in range(index):
        if not isinstance(ty, PTPair):
            return None
        ty = ty.right
    if index == arity - 1 and arity > 1:
        return ty
    return ty.left if isinstance(ty, PTPair) else None


def _common_type(a: PyType | None, b: PyType | None) -> PyType | None:
    """The type that two compared values have in common: a value and `None` make an optional."""
    match a, b:
        case None, _:
            return b
        case _, None:
            return a
        case PTUnit(), PTUnit():
            return a
        case (PTUnit(), PTOption() as opt) | (PTOption() as opt, PTUnit()):
            return opt
        case (PTUnit(), other) | (other, PTUnit()):
            return PTOption(other)
        case (PTOption(x), PTOption(y)) | (PTOption(x), y) | (x, PTOption(y)):
            return PTOption(_common_type(x, y) or x)
        case PTList(x), PTList(y):
            return PTList(_common_type(x, y) or x)
        case PTPair(x1, x2), PTPair(y1, y2):
            return PTPair(_common_type(x1, y1) or x1, _common_type(x2, y2) or x2)
    return a


def _operand(term: PyForm) -> PyForm:
    """Leave out `some` where Lean adds it by itself, so that the translation of older specs stays the same.

    `term` is an operand of `=` or an argument. Lean cannot add `some` to a negation or a `Prop`. It converts the
    later elements of a list, and the second branch of an `if`, to the type of the first."""
    match term:
        case FSome(FTotal("neg", _)):
            return term
        case FSome(item) if not is_prop_form(item):
            return item
        case FIf(test, yes, no) if not isinstance(yes, FSome):
            return FIf(test, _operand(yes), _operand(no))
        case FList([first, *rest]) if not isinstance(first, FSome):
            return FList([first, *map(_operand, rest)])
    return term


def _bool_as_prop(term: PyForm) -> PyForm:
    """`term == True` if `term` is a plain `bool` value. Lean converts the other branches of an `if` to the type of
    the first one, and it cannot convert every `Prop` to a `bool`."""
    if isinstance(term, FIf):
        return FIf(term.test, _bool_as_prop(term.yes), term.no)
    return FCompare("eq", term, FBool(True)) if isinstance(term, (FName, FField, FTupleGet, FTotal)) else term


def _needs_prop(term: PyForm) -> bool:
    """Whether `lower_form` turns `term` into a `bool` unless Lean expects a `Prop`."""
    while isinstance(term, FIf):
        term = term.yes
    return isinstance(term, (FBool, FNot, FSpan)) or (isinstance(term, FCall) and term.result != "value")


def _comparison(kind: str, left: tuple[PyForm, bool], right: tuple[PyForm, bool]) -> PyForm:
    """`left kind right`. `==` becomes `iff` if a side has to be a `Prop`; only `bool` values can be one."""
    if kind in {"eq", "ne"} and (left[1] or right[1]):
        same = FIff(left[0], right[0])
        return same if kind == "eq" else FNot(same)
    return FCompare(kind, left[0], right[0])


def _is_empty(expr: ast.expr) -> bool:
    """Whether this is `None` or `[]`, with which Lean can compare everything."""
    return (isinstance(expr, ast.Constant) and expr.value is None) or (isinstance(expr, ast.List) and not expr.elts)


def _choices(pat: PyPattern) -> list[PyPattern]:
    return pat.patterns if isinstance(pat, PatOr) else [pat]


def _one_of(pats: list[PyPattern]) -> PyPattern:
    """`p | q | ...`. Lean only allows alternatives outside of other patterns, so `C(1 | 2)` becomes `C(1) | C(2)`."""
    return pats[0] if len(pats) == 1 else PatOr(pats)


def _int_literal(expr: ast.expr) -> int | None:
    if isinstance(expr, ast.Constant) and type(expr.value) is int:
        return expr.value
    if (
        isinstance(expr, ast.UnaryOp)
        and isinstance(expr.op, ast.USub)
        and isinstance(expr.operand, ast.Constant)
        and type(expr.operand.value) is int
    ):
        return -expr.operand.value
    return None


@dataclass(frozen=True)
class _CoreCall:
    name: str
    arity: int
    naturals: tuple[int, ...] = ()
    result: PyType = PTBool()


_CORE_CALLS = {
    "sorted_list": _CoreCall("Sorted", 1),
    "sorted_range": _CoreCall("SortedRange", 3, (1, 2)),
    "strictly_sorted": _CoreCall("StrictlySorted", 1),
    "strictly_sorted_range": _CoreCall("StrictlySortedRange", 3, (1, 2)),
    "partitioned": _CoreCall("Partitioned", 4, (1, 2, 3)),
    "perm": _CoreCall("Perm", 2),
    "bag_eq": _CoreCall("BagEq", 2),
    "all_unique": _CoreCall("AllUnique", 1),
    "same_elems": _CoreCall("SameElems", 2),
    "same_size": _CoreCall("SameSize", 2),
    "eq_outside": _CoreCall("EqOutside", 4, (2, 3)),
    "sum_range": _CoreCall("SumRange", 3, (1, 2), PTInt()),
    "max_range": _CoreCall("MaxRange", 3, (1, 2), PTOption(PTInt())),
    "min_range": _CoreCall("MinRange", 3, (1, 2), PTOption(PTInt())),
    "count_p": _CoreCall("CountP", 4, (2, 3), PTInt()),
    "first_index_of": _CoreCall("FirstIndexOf", 2, (), PTOption(PTInt())),
    "forall_in_range": _CoreCall("ForallInRange", 4, (1, 2)),
    "exists_in_range": _CoreCall("ExistsInRange", 4, (1, 2)),
}

# Built-in total functions that `transpiler_core.lower_total` accepts, with their number of arguments.
_TOTAL_CALLS = {
    "len": 1,
    "abs": 1,
    "min": 2,
    "max": 2,
    "fdiv": 2,
    "fmod": 2,
    "safe_div": 2,
    "safe_mod": 2,
    "get_opt": 2,
    "get_or": 3,
    "slice_list": 3,
}

_LOGIC_COMPARE: dict[type[ast.cmpop], str] = {
    ast.Eq: "eq",
    ast.NotEq: "ne",
    ast.Is: "eq",
    ast.IsNot: "ne",
    ast.Lt: "lt",
    ast.LtE: "le",
    ast.Gt: "gt",
    ast.GtE: "ge",
    ast.In: "mem",
    ast.NotIn: "not_mem",
}


def _where(expr: ast.expr) -> str:
    """Line number (if known) and source text of `expr`, for error messages."""
    line = getattr(expr, "lineno", None)
    return f"{f' (line {line})' if line else ''}: {ast.unparse(expr)}"


def _is_range_call(expr: ast.expr) -> bool:
    return isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id == "range"


def _always_exits(stmts: list[ast.stmt]) -> bool:
    for stmt in stmts:
        if isinstance(stmt, ast.Return):
            return True
        if isinstance(stmt, ast.If) and stmt.orelse:
            if _always_exits(stmt.body) and _always_exits(stmt.orelse):
                return True
        if isinstance(stmt, ast.Match) and stmt.cases:
            if all(_always_exits(c.body) for c in stmt.cases):
                return True
    return False


def _assigned_names(stmts: list[ast.stmt]) -> set[str]:
    names: set[str] = set()
    for stmt in stmts:
        if isinstance(stmt, ast.Assign):
            for t in stmt.targets:
                if isinstance(t, ast.Name):
                    names.add(t.id)
                elif isinstance(t, ast.Tuple):
                    for e in t.elts:
                        if isinstance(e, ast.Name):
                            names.add(e.id)
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            names.add(stmt.target.id)
        elif isinstance(stmt, ast.If):
            names |= _assigned_names(stmt.body) | _assigned_names(stmt.orelse)
        elif isinstance(stmt, ast.Match):
            for c in stmt.cases:
                names |= _assigned_names(c.body)
    return names


def _match_none_cmp(expr: ast.expr) -> tuple[bool, str] | None:
    """Match `x is None` / `x == None` -> `(True, x)` or `x is not None` / `x != None` -> `(False, x)`."""
    if not isinstance(expr, ast.Compare) or len(expr.ops) != 1 or len(expr.comparators) != 1:
        return None
    op, left, right = expr.ops[0], expr.left, expr.comparators[0]
    is_none: bool | None = None
    if isinstance(op, (ast.Is, ast.Eq)):
        is_none = True
    elif isinstance(op, (ast.IsNot, ast.NotEq)):
        is_none = False
    if is_none is None:
        return None
    if isinstance(left, ast.Name) and isinstance(right, ast.Constant) and right.value is None:
        return is_none, left.id
    if isinstance(right, ast.Name) and isinstance(left, ast.Constant) and left.value is None:
        return is_none, right.id
    return None


def _extract_none_guards(test: ast.expr) -> tuple[bool, list[str]] | None:
    """Match `x is None`, `x is None or y is None`, `x is not None`, or `x is not None and y is not None`."""
    single = _match_none_cmp(test)
    if single is not None:
        return single[0], [single[1]]
    if isinstance(test, ast.BoolOp) and isinstance(test.op, ast.Or):
        names: list[str] = []
        for val in test.values:
            hit = _match_none_cmp(val)
            if hit is None or not hit[0]:
                return None
            if hit[1] not in names:
                names.append(hit[1])
        return (True, names) if names else None
    if isinstance(test, ast.BoolOp) and isinstance(test.op, ast.And):
        names = []
        for val in test.values:
            hit = _match_none_cmp(val)
            if hit is None or hit[0]:
                return None
            if hit[1] not in names:
                names.append(hit[1])
        return (False, names) if names else None
    return None


def _uses_as_option(name: str, suite: list[ast.stmt]) -> bool:
    """True iff `name` is still matched or compared against `None` inside `suite`."""
    for stmt in suite:
        for node in ast.walk(stmt):
            if isinstance(node, ast.Match) and isinstance(node.subject, ast.Name) and node.subject.id == name:
                for case in node.cases:
                    if isinstance(case.pattern, ast.MatchSingleton) and case.pattern.value is None:
                        return True
            if isinstance(node, ast.Compare):
                hit = _match_none_cmp(node)
                if hit is not None and hit[1] == name:
                    return True
    return False


class _Adapter:
    def __init__(
        self,
        tree: ast.Module,
        effects: dict[str, FunctionEffects],
        *,
        strict: bool,
        emit_spec_suffix: bool = True,
    ) -> None:
        self.effects = effects
        self.strict = strict
        self.emit_spec_suffix = emit_spec_suffix
        self.globals: dict[str, PyType] = {}
        self.bounds: set[tuple[str, str]] = set()
        self.classes: dict[str, list[tuple[str, PyType, ast.expr | None]]] = {}
        self.sums: dict[str, list[str]] = {}
        self.variant_owner: dict[str, str] = {}
        self.functions: dict[str, ast.FunctionDef] = {}
        self.locals: dict[str, PyType] = {}
        self.var_aliases: dict[str, str] = {}
        self.ret_ty: PyType = PTUnit()
        self.temp = 0
        # Parts of formulas for which Lean cannot compute whether they hold: quantifiers over a whole type, `Prop`
        # helpers and comparisons of unions (the generated types have no `DecidableEq`).
        self.undecidable: list[ast.expr] = []

        for node in tree.body:
            if isinstance(node, ast.ClassDef):
                frozen = (
                    len(node.decorator_list) == 1
                    and _is_frozen_dataclass_decorator(node.decorator_list[0])
                )
                if not frozen or node.bases or node.keywords:
                    raise LowerError(f"Expected a frozen dataclass declaration for {node.name!r}.")
                self.classes[node.name] = [
                    (item.target.id, lower_type_ast(item.annotation), item.value)
                    for item in node.body
                    if isinstance(item, ast.AnnAssign) and isinstance(item.target, ast.Name)
                ]
            elif (
                isinstance(node, ast.AnnAssign)
                and isinstance(node.target, ast.Name)
                and _is_type_alias_ann(node.annotation)
                and node.value is not None
            ):
                variants = _extract_union_variants(node.value)
                if variants is None or not variants:
                    raise LowerError(f"Expected a frozen dataclass union for {node.target.id!r}.")
                self.sums[node.target.id] = variants
                for variant in variants:
                    if variant in self.variant_owner:
                        raise LowerError(f"Multiple sum types contain {variant!r}.")
                    self.variant_owner[variant] = node.target.id
            elif isinstance(node, ast.FunctionDef):
                eff = self.effects.get(node.name)
                if eff is not None and eff.is_oracle:
                    continue
                self.functions[node.name] = node

    def _resolved(self, ty: PyType) -> PyType:
        match ty:
            case PTNamed(name):
                return PTNamed(self.variant_owner.get(name, name))
            case PTList(elem):
                return PTList(self._resolved(elem))
            case PTOption(elem):
                return PTOption(self._resolved(elem))
            case PTPair(left, right):
                return PTPair(self._resolved(left), self._resolved(right))
            case _:
                return ty

    def _ctor_name(self, cls: str) -> str:
        owner = self.variant_owner.get(cls)
        return f"{owner}.{cls}" if owner is not None else f"{cls}.mk"

    def _needs_beq(self, ty: PyType, seen: frozenset[str] = frozenset()) -> bool:
        match ty:
            case PTNamed(name):
                if name in self.sums or name in self.variant_owner or name in seen:
                    return True
                return any(
                    self._needs_beq(field_ty, seen | {name})
                    for _, field_ty, _ in self.classes.get(name, [])
                )
            case PTList(elem) | PTOption(elem):
                return self._needs_beq(elem, seen)
            case PTPair(left, right):
                return self._needs_beq(left, seen) or self._needs_beq(right, seen)
            case _:
                return False

    def _fields(self, cls: str) -> list[tuple[str, PyType, ast.expr | None]]:
        if cls not in self.classes:
            raise LowerError(f"Unknown frozen dataclass {cls!r}.")
        return self.classes[cls]

    def _type_of(self, expr: ast.expr) -> PyType | None:
        match expr:
            case ast.Constant(value=value):
                if isinstance(value, bool):
                    return PTBool()
                if isinstance(value, int):
                    return PTInt()
                if isinstance(value, str):
                    return PTStr()
                if value is None:
                    return PTUnit()
            case ast.Name(id=name):
                return self.locals.get(name, self.globals.get(name))
            case ast.List(elts=items):
                elem = None
                for item in items:
                    elem = _common_type(elem, self._type_of(item))
                return PTList(elem) if elem is not None else None
            case ast.ListComp(elt=elt, generators=[gen]) if isinstance(gen.target, ast.Name):
                is_range = (
                    isinstance(gen.iter, ast.Call)
                    and isinstance(gen.iter.func, ast.Name)
                    and gen.iter.func.id == "range"
                )
                saved = self.locals
                iter_ty = self._type_of(gen.iter)
                var_ty: PyType | None = (
                    PTInt()
                    if is_range
                    else (iter_ty.elem if isinstance(iter_ty, PTList) else None)
                )
                self.locals = dict(saved)
                if var_ty is not None:
                    self.locals[gen.target.id] = var_ty
                elem_ty = self._type_of(elt)
                self.locals = saved
                return PTList(elem_ty) if elem_ty is not None else None
            case ast.Tuple(elts=items):
                types = [self._type_of(item) for item in items]
                if all(t is not None for t in types):
                    return _tuple_type([t for t in types if t is not None])
            case ast.Attribute(value=base, attr=attr):
                ty = self._type_of(base)
                if isinstance(ty, PTNamed):
                    return next((t for name, t, _ in self._fields(ty.name) if name == attr), None)
            case ast.Subscript(value=base, slice=index):
                ty = self._type_of(base)
                if isinstance(ty, PTList):
                    return ty.elem
                if isinstance(ty, PTPair):
                    const = _int_literal(index)
                    arity = _tuple_arity(ty)
                    if const is not None and 0 <= const < arity:
                        return _tuple_field(ty, const, arity)
            case ast.BinOp(left=left, op=op, right=right):
                if isinstance(op, ast.Add):
                    left_ty, right_ty = self._type_of(left), self._type_of(right)
                    return _common_type(left_ty, right_ty) if isinstance(left_ty, PTList) else left_ty or right_ty
                return PTInt()
            case ast.UnaryOp(op=op):
                return PTBool() if isinstance(op, ast.Not) else PTInt()
            case ast.BoolOp() | ast.Compare():
                return PTBool()
            case ast.IfExp(body=yes, orelse=no):
                return _common_type(self._type_of(yes), self._type_of(no))
            case ast.Call(func=ast.Attribute(value=base, attr="copy")):
                return self._type_of(base)
            case ast.Call(func=ast.Name(id=name), args=args):
                if name in _CORE_CALLS:
                    return _CORE_CALLS[name].result
                if name in {"safe_div", "safe_mod"}:
                    return PTOption(PTInt())
                if name in {"fdiv", "fmod", "len", "min", "max", "abs"}:
                    return PTInt()
                if name in {"all", "any"}:
                    return PTBool()
                if name == "get_opt" and len(args) == 2:
                    arr_ty = self._type_of(args[0])
                    if isinstance(arr_ty, PTList):
                        return PTOption(arr_ty.elem)
                if name == "get_or" and len(args) == 3:
                    arr_ty = self._type_of(args[0])
                    if isinstance(arr_ty, PTList):
                        return arr_ty.elem
                    return self._type_of(args[2])
                if name == "slice_list" and len(args) == 3:
                    return self._type_of(args[0])
                if name == "str":
                    return PTStr()
                if name in self.classes:
                    return PTNamed(name)
                if name in self.functions:
                    return lower_type_ast(self.functions[name].returns)
        return None

    def _check_get_opt(self, xs: ast.expr) -> None:
        """Reject `get_opt` where Lean would have `some none` and `none`, but Python only has `None`."""
        ty = self._type_of(xs)
        if isinstance(ty, PTList) and isinstance(ty.elem, (PTOption, PTUnit)):
            raise LowerError(
                "`get_opt` on a list that may contain `None` cannot tell a missing element from a `None` element; "
                "use `get_or(xs, i, None)`, or a frozen dataclass as the element type."
            )
        if self.strict and not isinstance(ty, PTList):
            raise LowerError(
                "The element type of the list passed to `get_opt` is unknown; pass a variable with a type annotation."
            )

    def _target_name(self, name: str) -> str:
        effect = self.effects.get(name)
        if effect is not None and (effect.is_ghost or effect.is_contract_only):
            return name
        return f"{name}_spec" if self.emit_spec_suffix else name

    def _core_exec_call(self, name: str, args: list[ast.expr], core: _CoreCall) -> PyExpr:
        if len(args) != core.arity:
            raise LowerError(f"Incorrect argument count for {name!r}.")
        values = [self.expr(arg) for arg in args]
        for i in core.naturals:
            values[i] = PEApply(PrimToNat(), [values[i]])
        term: PyExpr = PECall(f"SpecCore.{core.name}", values)
        if isinstance(core.result, PTBool):
            return PEApply(PrimDecide(), [term])
        if name == "first_index_of":
            return PEApply(PrimOptionToInt(), [term])
        if name == "count_p":
            return PEAscribe(term, PTInt())
        return term

    def _constructor(
        self, name: str, args: list[ast.expr], keywords: list[ast.keyword]
    ) -> PyExpr:
        fields = self._fields(name)
        if len(args) > len(fields):
            raise LowerError(f"Too many positional arguments to {name!r}.")
        indices = {field: i for i, (field, _, _) in enumerate(fields[: len(args)])}
        values = [self.expr(arg, field[1]) for arg, field in zip(args, fields)]
        by_name = {field: ty for field, ty, _ in fields}
        for kw in keywords:
            if kw.arg is None or kw.arg in indices or kw.arg not in by_name:
                raise LowerError(f"Invalid argument name in constructor {name!r}.")
            indices[kw.arg] = len(values)
            values.append(self.expr(kw.value, by_name[kw.arg]))
        for field, ty, default in fields:
            if field in indices:
                continue
            if default is None:
                raise LowerError(f"Missing field {field!r} in constructor {name!r}.")
            if (
                isinstance(default, ast.Call)
                and isinstance(default.func, ast.Name)
                and default.func.id == "field"
                and not default.args
                and len(default.keywords) == 1
                and default.keywords[0].arg == "default_factory"
                and isinstance(default.keywords[0].value, ast.Name)
                and default.keywords[0].value.id == "list"
            ):
                value: PyExpr = PEList([])
            elif isinstance(default, ast.Constant):
                value = self.expr(default, ty)
            else:
                raise LowerError(f"Unsupported default for {name}.{field}.")
            indices[field] = len(values)
            values.append(value)
        return PEApply(PrimCtor(self._ctor_name(name), [indices[n] for n, _, _ in fields]), values)

    def _comprehension(self, arg: ast.expr) -> ast.ListComp | ast.GeneratorExp:
        """The argument of `all` or `any` as a comprehension: `flags` means `flag for flag in flags`."""
        if isinstance(arg, (ast.ListComp, ast.GeneratorExp)):
            return arg
        var = f"__pyspec_item_{self.temp}"
        self.temp += 1
        loop = ast.comprehension(target=ast.Name(id=var, ctx=ast.Store()), iter=arg, ifs=[], is_async=0)
        return ast.GeneratorExp(elt=ast.Name(id=var, ctx=ast.Load()), generators=[loop])

    def _lower_listcomp(self, comp: ast.ListComp | ast.GeneratorExp, expected: PyType | None) -> PyExpr:
        if len(comp.generators) != 1:
            raise LowerError("List comprehensions require a single `for` clause.")
        gen = comp.generators[0]
        if gen.is_async or not isinstance(gen.target, ast.Name):
            raise LowerError("List comprehension target must be a single variable name.")
        var = gen.target.id
        elem_expected = expected.elem if isinstance(expected, PTList) else None

        is_range = (
            isinstance(gen.iter, ast.Call)
            and isinstance(gen.iter.func, ast.Name)
            and gen.iter.func.id == "range"
            and not gen.iter.keywords
        )

        saved_locals = self.locals
        saved_bounds = self.bounds
        try:
            if is_range:
                assert isinstance(gen.iter, ast.Call)
                if len(gen.iter.args) == 1:
                    lo: PyExpr = PEInt(0)
                    hi = self.expr(gen.iter.args[0])
                elif len(gen.iter.args) == 2:
                    lo = self.expr(gen.iter.args[0])
                    hi = self.expr(gen.iter.args[1])
                else:
                    raise LowerError("range() with step is outside the verified backend.")
                self.locals = saved_locals | {var: PTInt()}
                range_arr = extract_range_len_guard(gen.iter)
                if range_arr is not None:
                    self.bounds = saved_bounds | {
                        (ast.dump(range_arr), ast.dump(ast.Name(id=var, ctx=ast.Load())))
                    }
                has_cond = bool(gen.ifs)
                cond_expr: PyExpr = PEBool(True)
                if gen.ifs:
                    cond_expr = self.expr(gen.ifs[0])
                    for extra in gen.ifs[1:]:
                        cond_expr = PEBinOp(OpAnd(), cond_expr, self.expr(extra))
                body_expr = self.expr(comp.elt, elem_expected)
                return PECompRange(var, lo, hi, body_expr, has_cond, cond_expr)

            iter_ty = self._type_of(gen.iter)
            if not isinstance(iter_ty, PTList):
                raise LowerError("Element list comprehension requires a list or sequence.")
            items_expr = self.expr(gen.iter)
            self.locals = saved_locals | {var: iter_ty.elem}
            has_cond = bool(gen.ifs)
            cond_expr = PEBool(True)
            if gen.ifs:
                cond_expr = self.expr(gen.ifs[0])
                for extra in gen.ifs[1:]:
                    cond_expr = PEBinOp(OpAnd(), cond_expr, self.expr(extra))
            body_expr = self.expr(comp.elt, elem_expected)
            return PECompElem(var, items_expr, body_expr, has_cond, cond_expr)
        finally:
            self.locals = saved_locals
            self.bounds = saved_bounds

    def expr(self, expr: ast.expr, expected: PyType | None = None) -> PyExpr:
        if isinstance(expr, ast.IfExp):
            cond = self.expr(expr.test)
            saved_bounds = self.bounds
            pos_guard = extract_pos_array_guard(expr.test)
            neg_guard = extract_neg_array_guard(expr.test)
            try:
                if pos_guard is not None:
                    self.bounds = saved_bounds | {(ast.dump(pos_guard[0]), ast.dump(pos_guard[1]))}
                yes = self.expr(expr.body, expected)
            finally:
                self.bounds = saved_bounds
            try:
                if neg_guard is not None:
                    self.bounds = saved_bounds | {(ast.dump(neg_guard[0]), ast.dump(neg_guard[1]))}
                no = self.expr(expr.orelse, expected)
            finally:
                self.bounds = saved_bounds
            return PEIf(cond, yes, no)

        if isinstance(expected, PTOption):
            if isinstance(expr, ast.Constant) and expr.value is None:
                return PENone()
            if not isinstance(self._type_of(expr), PTOption):
                return PEApply(PrimSome(), [self.expr(expr, expected.elem)])

        match expr:
            case ast.Constant(value=value):
                if isinstance(value, bool):
                    return PEBool(value)
                if isinstance(value, int):
                    return PEInt(value)
                if isinstance(value, str):
                    return PEStr(value)
                if value is None:
                    return PEApply(PrimUnit(), [])
            case ast.Name(id=name):
                return PEVar(self.var_aliases.get(name, name))
            case ast.List(elts=items):
                elem = expected.elem if isinstance(expected, PTList) else None
                return PEList([self.expr(item, elem) for item in items])
            case ast.ListComp() as comp:
                return self._lower_listcomp(comp, expected)
            case ast.Tuple(elts=items):
                return PEApply(
                    PrimTuple(),
                    [
                        self.expr(item, _tuple_field(expected, i, len(items)))
                        for i, item in enumerate(items)
                    ],
                )
            case ast.Attribute(value=base, attr=attr):
                ty = self._type_of(base)
                if isinstance(ty, PTNamed) and ty.name not in self.variant_owner:
                    for index, (field, _, _) in enumerate(self._fields(ty.name)):
                        if field == attr:
                            return PEApply(PrimField(attr, index), [self.expr(base)])
            case ast.BinOp(left=left, op=op, right=right):
                l = self.expr(left, expected)
                r = self.expr(right, expected)
                if isinstance(op, ast.Add) and any(
                    isinstance(t, (PTStr, PTList))
                    for t in (self._type_of(left), self._type_of(right), expected)
                ):
                    return PEApply(PrimConcat(), [l, r])
                return PEBinOp(_lower_binop(op), l, r)
            case ast.BoolOp(op=op, values=values):
                binop: PyBinOp = OpAnd() if isinstance(op, ast.And) else OpOr()
                acc = self.expr(values[0])
                for nxt in values[1:]:
                    acc = PEBinOp(binop, acc, self.expr(nxt))
                return acc
            case ast.UnaryOp(op=op, operand=operand):
                if isinstance(op, ast.USub):
                    return PEUnOp(UnNeg(), self.expr(operand))
                if isinstance(op, ast.UAdd):
                    return self.expr(operand, expected)
                if isinstance(op, ast.Not):
                    return PEUnOp(UnNot(), self.expr(operand))
            case ast.Compare(left=left, ops=ops, comparators=comparators):
                acc_cmp: PyExpr | None = None
                for op, right in zip(ops, comparators, strict=True):
                    left_ty, right_ty = self._type_of(left), self._type_of(right)
                    lhs = self.expr(left, right_ty if isinstance(right_ty, PTOption) else None)
                    rhs = self.expr(right, left_ty if isinstance(left_ty, PTOption) else None)
                    piece = PECmp(_lower_cmpop(op), lhs, rhs)
                    acc_cmp = piece if acc_cmp is None else PEBinOp(OpAnd(), acc_cmp, piece)
                    left = right
                assert acc_cmp is not None
                return acc_cmp
            case ast.Subscript(value=base, slice=index):
                if isinstance(index, ast.Slice):
                    raise LowerError("Raw slicing is banned; use total slice_list(xs, lo, hi).")
                arr = self.expr(base)
                if (ast.dump(base), ast.dump(index)) in self.bounds:
                    return PEApply(PrimProvenIndex(), [arr, self.expr(index)])
                const = _int_literal(index)
                base_ty = self._type_of(base)
                if isinstance(base_ty, PTPair) and const is not None:
                    arity = _tuple_arity(base_ty)
                    if 0 <= const < arity:
                        return PEApply(PrimTupleGet(const, arity), [arr])
                if isinstance(base, ast.List) and const is not None and 0 <= const < len(base.elts):
                    return PEApply(PrimLiteralIndex(const), [arr])
                raise LowerError(
                    "Unguarded subscript indexing is banned; use get_opt/get_or or a bounds guard."
                )
            case ast.Call(func=ast.Attribute(value=base, attr="copy"), args=[], keywords=[]):
                return self.expr(base, expected)
            case ast.Call(func=ast.Name(id=name), args=args, keywords=keywords):
                if name in self.classes:
                    return self._constructor(name, args, keywords)
                if keywords:
                    raise LowerError(f"Keyword arguments to {name!r} are outside the verified backend.")
                if name == "len" and len(args) == 1:
                    if isinstance(self._type_of(args[0]), PTStr):
                        return PEAscribe(PECall("String.length", [self.expr(args[0])]), PTInt())
                    return PELen(self.expr(args[0]))
                if name == "safe_div" and len(args) == 2:
                    return PEApply(PrimSafeDiv(), [self.expr(args[0]), self.expr(args[1])])
                if name == "safe_mod" and len(args) == 2:
                    return PEApply(PrimSafeMod(), [self.expr(args[0]), self.expr(args[1])])
                if name == "fdiv" and len(args) == 2:
                    return PEApply(PrimFDiv(), [self.expr(args[0]), self.expr(args[1])])
                if name == "fmod" and len(args) == 2:
                    return PEApply(PrimFMod(), [self.expr(args[0]), self.expr(args[1])])
                if name == "get_opt" and len(args) == 2:
                    self._check_get_opt(args[0])
                    return PEApply(PrimGetOpt(), [self.expr(args[0]), self.expr(args[1])])
                if name == "get_or" and len(args) == 3:
                    arr_ty = self._type_of(args[0])
                    def_expected = arr_ty.elem if isinstance(arr_ty, PTList) else expected
                    return PEApply(
                        PrimGetOr(),
                        [self.expr(args[0]), self.expr(args[1]), self.expr(args[2], def_expected)],
                    )
                if name == "slice_list" and len(args) == 3:
                    return PEApply(
                        PrimSlice(),
                        [self.expr(args[0]), self.expr(args[1]), self.expr(args[2])],
                    )
                if name in {"all", "any"} and len(args) == 1:
                    tests = self._lower_listcomp(self._comprehension(args[0]), PTList(PTBool()))
                    return PEApply(PrimAll() if name == "all" else PrimAny(), [tests])
                if name in _CORE_CALLS:
                    return self._core_exec_call(name, args, _CORE_CALLS[name])
                if name in {"min", "max"} and len(args) == 2:
                    return PECall(name, [self.expr(arg) for arg in args])
                if name == "abs" and len(args) == 1:
                    return PEAscribe(PECall("Int.natAbs", [self.expr(args[0])]), PTInt())
                if name == "str" and len(args) == 1:
                    ty = self._type_of(args[0])
                    value = self.expr(args[0])
                    match ty:
                        case PTStr():
                            return value
                        case PTBool():
                            return PEApply(PrimStrBool(), [value])
                        case PTInt():
                            return PEApply(PrimStrInt(), [value])
                    raise LowerError("Verified str(...) requires an int, bool, or str value.")
                if name in self.functions:
                    fn = self.functions[name]
                    params = fn.args.posonlyargs + fn.args.args
                    if len(args) != len(params):
                        raise LowerError(f"Mismatched argument count for {name!r}.")
                    return PECall(
                        self._target_name(name),
                        [
                            self.expr(arg, lower_type_ast(param.annotation))
                            for arg, param in zip(args, params, strict=True)
                        ],
                    )
                if not self.strict:
                    return PECall(name, [self.expr(arg) for arg in args])
        raise LowerError(f"Unsupported expression in PyIR{_where(expr)}")

    def _pattern(
        self, pattern: ast.pattern, ty: PyType | None, *, narrow_option: bool = False
    ) -> PyPattern:
        if isinstance(ty, PTOption):
            match pattern:
                case ast.MatchSingleton(value=None):
                    return PatNone()
                case ast.MatchAs(pattern=None, name=None):
                    return PatWildcard()
                case ast.MatchOr(patterns=patterns):
                    parts = [self._pattern(p, ty, narrow_option=narrow_option) for p in patterns]
                    return _one_of([choice for part in parts for choice in _choices(part)])
                case ast.MatchAs(pattern=None, name=name) if not narrow_option:
                    assert name is not None
                    self.locals[name] = ty
                    return PatCapture(name)
                case ast.MatchAs(pattern=sub, name=name) if (
                    sub is not None and name is not None and not narrow_option and _matches_none(sub)
                ):
                    self.locals[name] = ty
                    return _one_of([PatAs(c, name) for c in _choices(self._pattern(sub, ty))])
                case _:
                    return _one_of([PatCtor("some", [c]) for c in _choices(self._pattern(pattern, ty.elem))])
        match pattern:
            case ast.MatchAs(pattern=None, name=None):
                return PatWildcard()
            case ast.MatchAs(pattern=sub, name=name):
                if name is None:
                    assert sub is not None
                    return self._pattern(sub, ty)
                if ty is not None:
                    self.locals[name] = ty
                if sub is None:
                    return PatCapture(name)
                return _one_of([PatAs(c, name) for c in _choices(self._pattern(sub, ty))])
            case ast.MatchSingleton(value=None):
                return PatNone()
            case ast.MatchSingleton(value=value) if isinstance(value, bool):
                return PatBool(value)
            case ast.MatchValue(value=ast.Constant(value=value)) if isinstance(value, str):
                return PatStr(value)
            case ast.MatchValue(value=value):
                integer = _int_literal(value)
                if integer is not None:
                    return PatInt(integer)
            case ast.MatchOr(patterns=patterns):
                return _one_of([choice for p in patterns for choice in _choices(self._pattern(p, ty))])
            case ast.MatchClass(cls=ast.Name(id=name), patterns=pos, kwd_attrs=attrs, kwd_patterns=kw):
                fields = self._fields(name)
                if len(pos) > len(fields) or any(attr not in {f for f, _, _ in fields} for attr in attrs):
                    raise LowerError(f"Invalid pattern for class {name!r}.")
                kw_patterns = dict(zip(attrs, kw, strict=True))
                parts = [
                    self._pattern(pos[i], fty)
                    if i < len(pos)
                    else self._pattern(kw_patterns[field], fty)
                    if field in kw_patterns
                    else PatWildcard()
                    for i, (field, fty, _) in enumerate(fields)
                ]
                return _one_of([PatCtor(self._ctor_name(name), list(p)) for p in product(*map(_choices, parts))])
        raise LowerError(f"Unsupported case pattern in PyIR: {ast.dump(pattern)}")

    def _let(self, name: str, value: ast.expr, annotation: PyType | None = None) -> PSLet:
        expected = annotation or self.locals.get(name)
        lowered = self.expr(value, expected)
        ty = expected or self._type_of(value)
        if ty is not None:
            self.locals[name] = ty
        if annotation is not None:
            lowered = PEAscribe(lowered, self._resolved(annotation))
        return PSLet(name, lowered)

    def _block(self, stmts: list[ast.stmt], bindings: dict[str, PyType]) -> list[PyStmt]:
        saved = self.locals
        self.locals = bindings
        result = self.stmts(stmts)
        self.locals = saved
        return result

    def _unpack(self, target: ast.Tuple, value: ast.expr) -> list[PyStmt]:
        temp = f"__pyspec_unpack_{self.temp}"
        self.temp += 1
        result: list[PyStmt] = [PSLet(temp, self.expr(value))]
        ty = self._type_of(value)
        for i, name in enumerate(target.elts):
            if not isinstance(name, ast.Name):
                raise LowerError("Tuple unpacking requires plain variable targets.")
            field = _tuple_field(ty, i, len(target.elts))
            if field is not None:
                self.locals[name.id] = field
            result.append(PSLet(name.id, PEApply(PrimTupleGet(i, len(target.elts)), [PEVar(temp)])))
        return result

    def _variant(self, stmts: list[ast.stmt]) -> tuple[PyExpr | None, list[ast.stmt]]:
        for i, stmt in enumerate(stmts):
            if (
                isinstance(stmt, ast.Expr)
                and isinstance(stmt.value, ast.Constant)
                and isinstance(stmt.value.value, str)
            ):
                continue
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
                call = stmt.value
                if isinstance(call.func, ast.Name) and call.func.id == "variant":
                    if (
                        len(call.args) != 1
                        or call.keywords
                        or not isinstance(self._type_of(call.args[0]), PTInt)
                    ):
                        raise LowerError("A variant requires one integer measure.")
                    measure = self.expr(call.args[0])
                    return measure, stmts[:i] + stmts[i + 1 :]
            break
        return None, stmts

    def stmts(self, stmts: list[ast.stmt]) -> list[PyStmt]:
        out: list[PyStmt] = []
        for i, stmt in enumerate(stmts):
            match stmt:
                case ast.Pass() | ast.Expr(value=ast.Constant(value=str())):
                    continue
                case ast.Return(value=value):
                    out.append(
                        PSReturn(
                            self.expr(value, self.ret_ty)
                            if value is not None
                            else PEApply(PrimUnit(), [])
                        )
                    )
                case ast.AnnAssign(target=ast.Name(id=name), annotation=ann, value=value) if value is not None:
                    out.append(self._let(name, value, lower_type_ast(ann)))
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    out.append(self._let(name, value))
                case ast.Assign(targets=[ast.Tuple() as target], value=value):
                    out.extend(self._unpack(target, value))
                case ast.AugAssign(target=ast.Name(id=name), op=op, value=value):
                    out.append(
                        self._let(
                            name,
                            ast.BinOp(left=ast.Name(id=name, ctx=ast.Load()), op=op, right=value),
                        )
                    )
                case ast.If(test=test, body=body, orelse=otherwise):
                    continuation = stmts[i + 1 :]
                    live_after = {
                        n.id
                        for s in continuation
                        for n in ast.walk(s)
                        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)
                    }
                    new_in_if = (
                        (_assigned_names(body) | _assigned_names(otherwise)) - self.locals.keys()
                    ) & live_after
                    move_tail = bool(continuation and otherwise and new_in_if)
                    yes_suite = (
                        body + continuation if (move_tail and not _always_exits(body)) else body
                    )
                    no_base = (
                        otherwise + continuation
                        if (move_tail and not _always_exits(otherwise))
                        else otherwise
                    )

                    # Optional narrowing: `if x is None: return ...` / `if x is not None: ...` -> `PSMatch`
                    none_guard = _extract_none_guards(test)
                    if none_guard is not None:
                        is_none_guard, guard_names = none_guard
                        opt_inners: dict[str, PyType] = {}
                        for gname in guard_names:
                            gty = self.locals.get(gname)
                            if isinstance(gty, PTOption):
                                opt_inners[gname] = gty.elem
                        if len(opt_inners) == len(guard_names):
                            ends = bool(body) and _always_exits(body)
                            if is_none_guard and (otherwise or (ends and continuation)):
                                narrowed_suite = no_base if otherwise else continuation
                                if all(
                                    not _uses_as_option(v, narrowed_suite)
                                    and preserves_index_scope(
                                        ast.Name(id=v, ctx=ast.Load()),
                                        ast.Constant(value=0),
                                        narrowed_suite,
                                    )
                                    for v in guard_names
                                ):
                                    yes_stmts = self._block(yes_suite, self.locals.copy())
                                    saved_aliases = self.var_aliases.copy()
                                    fresh_map: dict[str, str] = {}
                                    for v in guard_names:
                                        fresh = f"__opt_{v}_{self.temp}"
                                        self.temp += 1
                                        fresh_map[v] = fresh
                                    narrowed_env = self.locals.copy()
                                    narrowed_env.update(opt_inners)
                                    self.var_aliases = saved_aliases | fresh_map
                                    inner_stmts: list[PyStmt] = self._block(narrowed_suite, narrowed_env)
                                    self.var_aliases = saved_aliases
                                    for v in reversed(guard_names):
                                        subj = saved_aliases.get(v, v)
                                        none_arms: list[tuple[PyPattern, list[PyStmt]]] = [
                                            (PatNone(), yes_stmts),
                                            (PatCtor("some", [PatCapture(fresh_map[v])]), inner_stmts),
                                        ]
                                        inner_stmts = [PSMatch(PEVar(subj), none_arms)]
                                    out.extend(inner_stmts)
                                    if not otherwise or move_tail:
                                        return out
                                    continue
                            elif (not is_none_guard) and all(
                                not _uses_as_option(v, yes_suite)
                                and preserves_index_scope(
                                    ast.Name(id=v, ctx=ast.Load()),
                                    ast.Constant(value=0),
                                    yes_suite,
                                )
                                for v in guard_names
                            ):
                                no_stmts = self._block(no_base, self.locals.copy())
                                saved_aliases = self.var_aliases.copy()
                                fresh_map = {}
                                for v in guard_names:
                                    fresh = f"__opt_{v}_{self.temp}"
                                    self.temp += 1
                                    fresh_map[v] = fresh
                                narrowed_env = self.locals.copy()
                                narrowed_env.update(opt_inners)
                                self.var_aliases = saved_aliases | fresh_map
                                some_inner: list[PyStmt] = self._block(yes_suite, narrowed_env)
                                self.var_aliases = saved_aliases
                                for v in reversed(guard_names):
                                    subj = saved_aliases.get(v, v)
                                    some_arms: list[tuple[PyPattern, list[PyStmt]]] = [
                                        (PatCtor("some", [PatCapture(fresh_map[v])]), some_inner),
                                        (PatNone(), no_stmts),
                                    ]
                                    some_inner = [PSMatch(PEVar(subj), some_arms)]
                                out.extend(some_inner)
                                if move_tail:
                                    return out
                                continue

                    cond = self.expr(test)

                    saved_bounds = self.bounds
                    pos_guard = extract_pos_array_guard(test)
                    if pos_guard is not None and preserves_index_scope(pos_guard[0], pos_guard[1], yes_suite):
                        self.bounds = saved_bounds | {(ast.dump(pos_guard[0]), ast.dump(pos_guard[1]))}
                    yes = self._block(yes_suite, self.locals.copy())
                    self.bounds = saved_bounds

                    neg_guard = extract_neg_array_guard(test)
                    ends = bool(body) and _always_exits(body)
                    if neg_guard is not None and (otherwise or ends):
                        no_suite = no_base if otherwise else continuation
                        items, index = neg_guard
                        if preserves_index_scope(items, index, no_suite):
                            self.bounds = saved_bounds | {(ast.dump(items), ast.dump(index))}
                            no = self._block(no_suite, self.locals.copy())
                            self.bounds = saved_bounds
                            out.append(PSIf(cond, yes, no))
                            if not otherwise or move_tail:
                                return out
                            continue
                    out.append(PSIf(cond, yes, self._block(no_base, self.locals.copy())))
                    if move_tail:
                        return out
                case ast.For(
                    target=ast.Name(id=name),
                    iter=ast.Call(func=ast.Name(id="range"), args=args, keywords=[]),
                    body=body,
                    orelse=[],
                ):
                    if len(args) == 1:
                        lo, hi = PEInt(0), self.expr(args[0])
                    elif len(args) == 2:
                        lo, hi = self.expr(args[0]), self.expr(args[1])
                    else:
                        raise LowerError("range() with step is outside the verified backend.")
                    saved_bounds = self.bounds
                    range_arr = extract_range_len_guard(stmt.iter)
                    if range_arr is not None:
                        idx_node = ast.Name(id=name, ctx=ast.Load())
                        if preserves_index_scope(range_arr, idx_node, body):
                            self.bounds = saved_bounds | {(ast.dump(range_arr), ast.dump(idx_node))}
                    body_ir = self._block(body, self.locals | {name: PTInt()})
                    self.bounds = saved_bounds
                    out.append(PSForRange(name, lo, hi, body_ir))
                case ast.For(target=ast.Name(id=name), iter=items, body=body, orelse=[]):
                    ty = self._type_of(items)
                    if not isinstance(ty, PTList):
                        raise LowerError("Verified element iteration requires a list or sequence.")
                    if isinstance(items, ast.Name) and name == items.id:
                        raise LowerError("Iteration target cannot rebind the iterated container.")
                    out.append(
                        PSForElem(name, self.expr(items), self._block(body, self.locals | {name: ty.elem}))
                    )
                case ast.While(test=test, body=body, orelse=[]):
                    cond = self.expr(test)
                    measure, body = self._variant(body)
                    variants = [measure] if measure is not None else []
                    out.append(PSWhile(cond, variants, self._block(body, self.locals.copy())))
                case ast.Match(subject=subject, cases=cases):
                    start_locals = self.locals
                    arms: list[tuple[PyPattern, list[PyStmt]]] = []
                    ty = self._type_of(subject)
                    follow = stmts[i + 1 :]
                    live_after = {
                        n.id
                        for s in follow
                        for n in ast.walk(s)
                        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)
                    }
                    patterns: list[tuple[PyPattern, dict[str, PyType], list[ast.stmt]]] = []
                    matched_none = False
                    for case in cases:
                        if case.guard is not None:
                            raise LowerError("Case guards are outside the verified backend.")
                        self.locals = start_locals.copy()
                        pattern = self._pattern(case.pattern, ty, narrow_option=matched_none)
                        if isinstance(pattern, PatNone):
                            matched_none = True
                        patterns.append((pattern, self.locals, case.body))
                    self.locals = start_locals
                    move_tail = bool(follow) and any(
                        ((set(bindings) | _assigned_names(body)) - start_locals.keys()) & live_after
                        for _, bindings, body in patterns
                    )
                    for pattern, bindings, body in patterns:
                        arm_suite = body + follow if (move_tail and not _always_exits(body)) else body
                        arms.append((pattern, self._block(arm_suite, bindings)))
                    out.append(PSMatch(self.expr(subject), arms))
                    if move_tail:
                        return out
                case _:
                    raise LowerError(f"Unsupported statement in PyIR: {ast.dump(stmt)}")
        return out

    def _logic_params(
        self, args: list[ast.arg], types: list[PyType], rename: dict[str, str]
    ) -> tuple[list[PyParam], dict[str, str]]:
        inner = rename.copy()
        params: list[PyParam] = []
        for arg, ty in zip(args, types, strict=True):
            name = arg.arg
            if name in inner.values():
                name = f"__pyspec_logic_{self.temp}"
                self.temp += 1
            inner[arg.arg] = name
            params.append(PyParam(name, self._resolved(ty)))
        return params, inner

    @contextmanager
    def _bound(self, args: list[ast.arg], types: Sequence[PyType | None]) -> Generator[None]:
        """Type the variables of a lambda or comprehension while its body is lowered."""
        saved = self.locals
        names = [a.arg for a in args]
        outer = {name: ty for name, ty in saved.items() if name not in names}
        self.locals = outer | {n: ty for n, ty in zip(names, types, strict=True) if ty is not None}
        try:
            yield
        finally:
            self.locals = saved

    def _logic_value(self, expr: ast.expr, rename: dict[str, str], expected: PyType | None = None) -> PyForm:
        """Lower an expression whose value Lean has to compute; `lower_form` wraps a `Prop` in `decide`."""
        start = len(self.undecidable)
        term = self._logic(expr, rename, expected)
        if len(self.undecidable) > start:
            raise LowerError(
                "Lean cannot compute a comparison of union values, `forall`, `exists` or a `Prop` helper. So inside a "
                "formula, it cannot be an argument, the condition of an `if`, a tuple or list element, or part of "
                "`count_p` or a list comprehension. Use a @spec function that returns `bool`, for a union with `match`"
                f"{_where(self.undecidable[start])}"
            )
        return term

    def _logic_if(self, test: PyForm, yes: Callable[[], PyForm], no: Callable[[], PyForm]) -> PyForm:
        start = len(self.undecidable)
        first, second = yes(), no()
        return FIf(test, _bool_as_prop(first) if len(self.undecidable) > start else first, second)

    def _logic_loop(
        self,
        comp: ast.ListComp | ast.GeneratorExp,
        rename: dict[str, str],
        lower: Callable[[ast.expr, dict[str, str]], PyForm],
    ) -> tuple[PyParam, bool, list[PyForm], PyForm]:
        """The variable of a comprehension, whether its type is known, the conditions, and the body.

        `lower` translates the conditions and the body.
        """
        if len(comp.generators) != 1:
            raise LowerError("A comprehension inside a formula requires a single `for` clause.")
        loop = comp.generators[0]
        if loop.is_async or not isinstance(loop.target, ast.Name):
            raise LowerError("A comprehension inside a formula requires a single variable name.")
        binder = [ast.arg(arg=loop.target.id)]
        iter_ty = self._type_of(loop.iter)
        var_ty = PTInt() if _is_range_call(loop.iter) else iter_ty.elem if isinstance(iter_ty, PTList) else None
        [var], inner = self._logic_params(binder, [var_ty or PTUnit()], rename)
        with self._bound(binder, [var_ty]):
            body = lower(comp.elt, inner)
            guards = [lower(condition, inner) for condition in loop.ifs]
        return var, var_ty is not None, guards, body

    def _logic_range(self, items: ast.expr, rename: dict[str, str]) -> list[PyForm]:
        """The two bounds if `items` is a `range(...)`, otherwise nothing."""
        if not (isinstance(items, ast.Call) and _is_range_call(items)):
            return []
        if items.keywords or len(items.args) not in {1, 2}:
            raise LowerError("A logical range requires one or two integer bounds.")
        bounds = [self._logic(arg, rename) for arg in items.args]
        return bounds if len(bounds) == 2 else [FInt(0), *bounds]

    def _logic_quantified(
        self, every: bool, comp: ast.ListComp | ast.GeneratorExp, rename: dict[str, str]
    ) -> PyForm:
        var, _, guards, body = self._logic_loop(comp, rename, self._logic)
        items = comp.generators[0].iter
        bounds = self._logic_range(items, rename)
        if bounds:
            return FRange(every, var.name, bounds[0], bounds[1], guards, body)
        return FEach(every, var.name, self._logic(items, rename), guards, body)

    def _logic_call(
        self,
        name: str,
        args: list[ast.expr],
        keywords: list[ast.keyword],
        rename: dict[str, str],
        expected: PyType | None = None,
    ) -> PyForm:
        if name in self.classes:
            fields = self._fields(name)
            by_name = {kw.arg: kw.value for kw in keywords}
            if len(args) > len(fields) or set(by_name) - {n for n, _, _ in fields[len(args) :]}:
                raise LowerError(f"Invalid record construction in a formula for {name!r}.")
            values = [
                _operand(self._logic_value(arg, rename, ty)) for arg, (_, ty, _) in zip(args, fields, strict=False)
            ]
            for field, ty, default in fields[len(args) :]:
                arg = by_name.get(field, default)
                if arg is None:
                    raise LowerError(f"Missing field {field!r} in a formula.")
                values.append(_operand(self._logic_value(arg, rename, ty)))
            return FCall(self._ctor_name(name), values, "value")
        if keywords:
            raise LowerError(f"Keyword arguments to {name!r} are unsupported inside a formula.")
        if name in {"forall", "exists"} and len(args) >= 2 and isinstance(args[-1], ast.Lambda):
            fn = args[-1]
            types = [lower_type_ast(t) for t in args[:-1]]
            params, inner = self._logic_params(fn.args.args, types, rename)
            with self._bound(fn.args.args, types):
                return FQuant(name == "forall", params, self._logic(fn.body, inner))
        if name in {"all", "any"} and len(args) == 1:
            return self._logic_quantified(name == "all", self._comprehension(args[0]), rename)
        if name in {"implies", "iff"} and len(args) == 2:
            left, right = (self._logic(arg, rename) for arg in args)
            return FImplies(left, right) if name == "implies" else FIff(left, right)
        if _TOTAL_CALLS.get(name) == len(args):
            if name == "get_opt":
                self._check_get_opt(args[0])
            items_ty = self._type_of(args[0])
            if name == "len" and isinstance(items_ty, PTStr):
                return FTotal("str_len", [self._logic(args[0], rename)])
            types: list[PyType | None] = [None] * len(args)
            if name == "slice_list":
                types[0] = expected
            if name == "get_or" and isinstance(items_ty, PTList):
                types[2] = items_ty.elem
            values = [self._logic(arg, rename, ty) for arg, ty in zip(args, types, strict=True)]
            return FTotal(name, [*values[:2], *map(_operand, values[2:])])
        if name == "str" and len(args) == 1:
            term = self._logic(args[0], rename)
            if isinstance(self._type_of(args[0]), PTBool):
                return FIf(term, FStr("True"), FStr("False"))
            return FTotal("str", [term])
        if name in _CORE_CALLS:
            core = _CORE_CALLS[name]
            if len(args) != core.arity:
                raise LowerError(f"Incorrect argument count for {name!r}.")
            if name in {"count_p", "forall_in_range", "exists_in_range"}:
                fn, spanned = (args[0], args[1:]) if name == "count_p" else (args[3], args[:3])
                if isinstance(fn, ast.Lambda):
                    if len(fn.args.args) != 1:
                        raise LowerError(f"The lambda of {name!r} must have one parameter.")
                    items, lo, hi = (self._logic(arg, rename) for arg in spanned)
                    items_ty = self._type_of(spanned[0])
                    elem = items_ty.elem if isinstance(items_ty, PTList) else None
                    [param], inner = self._logic_params(fn.args.args, [elem or PTUnit()], rename)
                    # `CountP` takes the lambda before the list, so Lean does not know the type of its variable yet.
                    typed = name == "count_p" and elem is not None
                    lower = self._logic_value if name == "count_p" else self._logic
                    with self._bound(fn.args.args, [elem]):
                        return FSpan(name, items, lo, hi, param, typed, lower(fn.body, inner))
            values = [self._logic(arg, rename) for arg in args]
            for i in core.naturals:
                values[i] = FTotal("to_nat", [values[i]])
            result = FCall(
                f"SpecCore.{core.name}", values, "prop" if isinstance(core.result, PTBool) else "value"
            )
            if name == "first_index_of":
                return FTotal("option_int", [result])
            return FTotal("int_cast", [result]) if name == "count_p" else result
        returns_bool = name in self.functions and isinstance(
            lower_type_ast(self.functions[name].returns), PTBool
        )
        if name not in self.functions and name not in rename and name not in self.locals:
            # Lean would read the name as one of its own constants: `max(xs)` became the function `max xs`,
            # so `max(xs) == max(ys)` compared two functions instead of the largest elements.
            raise LowerError(f"Unknown function {name!r} with {len(args)} argument(s) inside a formula.")
        target = self._target_name(name) if name in self.functions else rename.get(name, name)
        params: list[PyType | None] = [None] * len(args)
        if name in self.functions:
            fn = self.functions[name]
            declared = [lower_type_ast(p.annotation) for p in fn.args.posonlyargs + fn.args.args]
            if len(declared) == len(args):
                params = [*declared]
        values = [
            _operand((self._logic if isinstance(ty, PTProp) else self._logic_value)(arg, rename, ty))
            for arg, ty in zip(args, params, strict=True)
        ]
        return FCall(target, values, "bool" if returns_bool else "value")

    def _logic(self, expr: ast.expr, rename: dict[str, str], expected: PyType | None = None) -> PyForm:
        """Lower an expression of a contract. `expected` is the type that its context asks for, if known: Lean
        does not always turn a value into an optional by itself, so such a value becomes `some`."""
        if (
            isinstance(expected, PTOption)
            and not isinstance(expr, ast.IfExp)
            and not isinstance(self._type_of(expr), (PTOption, PTUnit, type(None)))
        ):
            return FSome(self._logic_value(expr, rename, expected.elem))
        if isinstance(expr, (ast.List, ast.ListComp, ast.IfExp)):
            expected = _common_type(self._type_of(expr), expected)
        match expr:
            case ast.Constant(value=value):
                if isinstance(value, bool):
                    return FBool(value)
                if isinstance(value, int):
                    return FInt(value)
                if isinstance(value, str):
                    return FStr(value)
                if value is None:
                    return FNone()
            case ast.Name(id=name):
                return FName(rename.get(name, name))
            case ast.Attribute(value=base, attr=attr):
                return FField(self._logic(base, rename), attr)
            case ast.List(elts=items):
                elem = expected.elem if isinstance(expected, PTList) else None
                return FList([self._logic_value(item, rename, elem) for item in items])
            case ast.ListComp(elt=elt):
                elem = expected.elem if isinstance(expected, PTList) else None
                var, typed, guards, body = self._logic_loop(
                    expr, rename, lambda e, names: self._logic_value(e, names, elem if e is elt else None)
                )
                bounds = self._logic_range(expr.generators[0].iter, rename)
                items = FTotal("range", bounds) if bounds else self._logic(expr.generators[0].iter, rename)
                return FComp(var, typed, items, guards, body)
            case ast.Tuple(elts=items):
                types = [_tuple_field(expected, i, len(items)) for i in range(len(items))]
                return FTuple([self._logic_value(item, rename, ty) for item, ty in zip(items, types, strict=True)])
            case ast.Compare(left=left, ops=ops, comparators=rights):
                for a, b in pairwise((left, *rights)):
                    if any(ty is not None and self._needs_beq(ty) for ty in (self._type_of(a), self._type_of(b))):
                        if not (_is_empty(a) or _is_empty(b)):
                            self.undecidable.append(expr)
                if len(ops) == 1:
                    return self._logic_comparison(ops[0], left, rights[0], rename)
                sides = [self._logic_side(term, rename) for term in (left, *rights)]
                pairs = zip(ops, pairwise(sides), strict=True)
                return FAnd([_comparison(_LOGIC_COMPARE[type(op)], a, b) for op, (a, b) in pairs])
            case ast.BoolOp(op=op, values=values):
                items = [self._logic(v, rename) for v in values]
                return FAnd(items) if isinstance(op, ast.And) else FOr(items)
            case ast.BinOp(op=ast.BitAnd() | ast.BitOr(), left=left, right=right):
                items = [self._logic(left, rename), self._logic(right, rename)]
                return FAnd(items) if isinstance(expr.op, ast.BitAnd) else FOr(items)
            case ast.BinOp(op=ast.Add() | ast.Sub() | ast.Mult() as op, left=left, right=right):
                name = "sub" if isinstance(op, ast.Sub) else "mul"
                whole: PyType | None = None
                if isinstance(op, ast.Add):
                    types = [self._type_of(left), self._type_of(right)]
                    cat = any(isinstance(ty, (PTStr, PTList)) for ty in types)
                    name = "concat" if cat else "add"
                    whole = _common_type(_common_type(*types), expected) if cat else None
                return FTotal(name, [self._logic(left, rename, whole), self._logic(right, rename, whole)])
            case ast.UnaryOp(op=ast.Not() | ast.Invert(), operand=value):
                return FNot(self._logic(value, rename))
            case ast.UnaryOp(op=ast.USub(), operand=value):
                return FTotal("neg", [self._logic(value, rename)])
            case ast.UnaryOp(op=ast.UAdd(), operand=value):
                return self._logic(value, rename)
            case ast.IfExp(test=test, body=yes, orelse=no):
                return self._logic_if(
                    self._logic_value(test, rename),
                    lambda: self._logic(yes, rename, expected),
                    lambda: self._logic(no, rename, expected),
                )
            case ast.Subscript(value=items, slice=index):
                if isinstance(index, ast.Slice):
                    raise LowerError("Raw slicing is banned inside a formula; use slice_list(xs, lo, hi).")
                base = self._logic(items, rename)
                i = _int_literal(index)
                items_ty = self._type_of(items)
                if isinstance(items_ty, PTPair):
                    arity = _tuple_arity(items_ty)
                    if i is None or not 0 <= i < arity:
                        raise LowerError(f"A tuple index must be a constant between 0 and {arity - 1}.")
                    return FTupleGet(base, i, arity)
                if i is not None and i < 0:
                    raise LowerError("Negative indexing is banned inside a formula.")
                return FTotal("index", [base, self._logic(index, rename)])
            case ast.Lambda():
                raise LowerError(
                    "Inside a formula, a lambda is only allowed as an argument of forall, exists, count_p, "
                    "forall_in_range or exists_in_range."
                )
            case ast.Call(func=ast.Attribute(value=base, attr="copy"), args=[], keywords=[]):
                return self._logic(base, rename, expected)
            case ast.Call(func=ast.Name(id=name), args=args, keywords=keywords):
                if name in {"forall", "exists"} or isinstance(self._type_of(expr), PTProp):
                    self.undecidable.append(expr)
                return self._logic_call(name, args, keywords, rename, expected)
        raise LowerError(f"Unsupported syntax inside a formula{_where(expr)}")

    def _logic_comparison(self, op: ast.cmpop, left: ast.expr, right: ast.expr, rename: dict[str, str]) -> PyForm:
        """`left op right`. If only one side is optional, or contains optionals, the other side is adapted to it."""
        kind = _LOGIC_COMPARE[type(op)]
        left_ty, right_ty = self._type_of(left), self._type_of(right)
        if kind in {"mem", "not_mem"}:
            items_ty = _common_type(PTList(left_ty) if left_ty is not None else None, right_ty)
            elem = items_ty.elem if isinstance(items_ty, PTList) else None
            return FCompare(kind, self._logic_value(left, rename, elem), self._logic(right, rename, items_ty))
        both = _common_type(left_ty, right_ty) if kind in {"eq", "ne"} else None
        (a, prop_a), (b, prop_b) = self._logic_side(left, rename, both), self._logic_side(right, rename, both)
        # One side has to tell Lean the type, as in `[None, x] == [None, y]`.
        return _comparison(kind, (_operand(a), prop_a), (b if _operand(a) != a else _operand(b), prop_b))

    def _logic_side(
        self, expr: ast.expr, rename: dict[str, str], expected: PyType | None = None
    ) -> tuple[PyForm, bool]:
        """A side of a comparison, and whether it only compiles where Lean expects a `Prop`."""
        start = len(self.undecidable)
        term = self._logic(expr, rename, expected)
        return term, len(self.undecidable) > start and _needs_prop(term)

    def _logic_body(self, body: list[ast.stmt]) -> PyForm:
        suite = [
            s
            for s in body
            if not isinstance(s, ast.Expr)
            or not isinstance(s.value, ast.Constant)
            or not isinstance(s.value.value, str)
        ]
        if suite and isinstance(suite[0], ast.If):
            stmt = suite[0]
            yes, no = stmt.body, stmt.orelse or suite[1:]
            return self._logic_if(
                self._logic_value(stmt.test, {}), lambda: self._logic_body(yes), lambda: self._logic_body(no)
            )
        if len(suite) == 1 and isinstance(suite[0], ast.Return) and suite[0].value is not None:
            return self._logic(suite[0].value, {})
        if len(suite) == 1 and isinstance(suite[0], ast.Match):
            stmt = suite[0]
            arms: list[PyForm] = []
            saved = self.locals
            subj_ty = self._type_of(stmt.subject)
            matched_none = False
            for case in stmt.cases:
                if case.guard is not None:
                    raise LowerError("Case guards are unsupported inside a formula.")
                self.locals = saved.copy()
                pat = self._pattern(case.pattern, subj_ty, narrow_option=matched_none)
                if isinstance(pat, PatNone):
                    matched_none = True
                arms.append(FArm(pat, self._logic_body(case.body)))
            self.locals = saved
            return FMatch(self._logic(stmt.subject, {}), arms)
        raise LowerError("A Prop definition requires a total return, if, or exhaustive match.")

    def _contract_clause(self, expr: ast.expr, names: list[str], types: Sequence[PyType | None]) -> PyForm:
        if isinstance(expr, ast.Lambda):
            args = expr.args.args
            if len(args) != len(names):
                raise LowerError("A contract lambda must bind the function arguments and result.")
            with self._bound(args, types):
                return self._logic(expr.body, {a.arg: n for a, n in zip(args, names, strict=True)})
        if isinstance(expr, ast.Name):
            return self._logic_call(expr.id, [ast.Name(id=n) for n in names], [], {})
        return self._logic(expr, {})

    def _premises(self, expr: PyForm) -> list[PyForm]:
        if isinstance(expr, FAnd):
            return [premise for item in expr.items for premise in self._premises(item)]
        return [expr]

    def _horn(self, expr: PyForm) -> tuple[list[PyForm], PyForm]:
        if isinstance(expr, FImplies):
            tail, end = self._horn(expr.right)
            return self._premises(expr.left) + tail, end
        return [], expr

    def _logic_rules(self, fn: ast.FunctionDef) -> list[PyLogicRule]:
        rules: list[PyLogicRule] = []
        for rule in fn.body:
            if not isinstance(rule, ast.FunctionDef) or not any(
                _decorator_name(d) == "rule" for d in rule.decorator_list
            ):
                continue
            saved = self.locals
            self.locals = {a.arg: lower_type_ast(a.annotation) for a in rule.args.args}
            params = [PyParam(name, self._resolved(ty)) for name, ty in self.locals.items()]
            premises, result = self._horn(self._logic_body(rule.body))
            self.locals = saved
            rules.append(PyLogicRule(rule.name, params, premises, result))
        return rules

    def _logic_declarations(
        self,
        fn: ast.FunctionDef,
        params: list[PyParam],
        position: int,
    ) -> tuple[list[PyLogicDecl], bool]:
        effect = self.effects.get(fn.name)
        doc = ast.get_docstring(fn) or ""
        yes = FBool(True)
        if effect is not None and effect.is_inductive:
            rule = PyLogicDecl(
                fn.name,
                position,
                "inductive",
                params,
                PTProp(),
                yes,
                self._logic_rules(fn),
                doc,
            )
            return [rule], False
        abstract = effect is not None and (effect.is_contract_only or effect.calls_contract_only)
        names = [p.name for p in params]
        res_name = "res" if "res" not in names else "__pyspec_result"
        types = [self.locals.get(name) for name in names]
        pre: list[PyForm] = []
        post: list[PyForm] = []
        for dec in fn.decorator_list:
            if not isinstance(dec, ast.Call) or not dec.args:
                continue
            kind = _decorator_name(dec)
            if kind == "requires":
                pre.append(self._contract_clause(dec.args[0], names, types))
            if kind == "ensures":
                post.append(self._contract_clause(dec.args[0], [*names, res_name], [*types, self.ret_ty]))
        decls: list[PyLogicDecl] = []
        if pre or abstract:
            body = FAnd(pre) if pre else yes
            decls.append(PyLogicDecl(f"{fn.name}_pre", position, "def", params, PTProp(), body, [], ""))
        if post:
            out = [*params, PyParam(res_name, self._resolved(self.ret_ty))]
            decls.append(
                PyLogicDecl(
                    f"{fn.name}_post",
                    position,
                    "def",
                    out,
                    PTProp(),
                    FAnd(post),
                    [],
                    doc if abstract else "",
                )
            )
        if not abstract and effect is not None and effect.is_ghost and isinstance(self.ret_ty, PTProp):
            decls.append(
                PyLogicDecl(
                    fn.name,
                    position,
                    "def",
                    params,
                    PTProp(),
                    self._logic_body(fn.body),
                    [],
                    doc,
                )
            )
            return decls, False
        return decls, not abstract

    def lower(self, tree: ast.Module, name: str) -> PyModule:
        functions: list[PyFunc] = []
        data: list[PyDataDecl] = []
        logic: list[PyLogicDecl] = []
        for node in tree.body:
            match node:
                case ast.Import() | ast.ImportFrom() | ast.Expr(value=ast.Constant(value=str())):
                    continue
                case ast.ClassDef(name=cls) if cls not in self.variant_owner:
                    fields = [PyParam(field, self._resolved(ty)) for field, ty, _ in self._fields(cls)]
                    data.append(
                        PyDataDecl(
                            cls,
                            False,
                            not self._needs_beq(PTNamed(cls)),
                            [PyCtorDecl("mk", fields)],
                            ast.get_docstring(node) or "",
                        )
                    )
                case ast.ClassDef():
                    continue
                case ast.AnnAssign(target=ast.Name(id=alias)) if (
                    alias in self.sums and _is_type_alias_ann(node.annotation)
                ):
                    ctors = [
                        PyCtorDecl(
                            cls,
                            [
                                PyParam(field, self._resolved(ty))
                                for field, ty, _ in self._fields(cls)
                            ],
                        )
                        for cls in self.sums[alias]
                    ]
                    data.append(PyDataDecl(alias, True, False, ctors))
                case ast.AnnAssign(target=ast.Name(id=constant), annotation=ann, value=value) if (
                    value is not None
                ):
                    ty = lower_type_ast(ann)
                    self.globals[constant] = ty
                    logic.append(
                        PyLogicDecl(
                            constant,
                            len(functions),
                            "def",
                            [],
                            self._resolved(ty),
                            self._logic(value, {}),
                            [],
                            "",
                        )
                    )
                case ast.Assign(targets=[ast.Name(id=constant)], value=value):
                    const_ty = self._type_of(value)
                    if const_ty is None:
                        raise LowerError(f"Expected a type annotation for global {constant!r}.")
                    self.globals[constant] = const_ty
                    logic.append(
                        PyLogicDecl(
                            constant,
                            len(functions),
                            "def",
                            [],
                            self._resolved(const_ty),
                            self._logic(value, {}),
                            [],
                            "",
                        )
                    )
                case ast.FunctionDef() as fn:
                    eff = self.effects.get(fn.name)
                    if eff is not None and eff.is_oracle:
                        continue
                    if fn.args.vararg or fn.args.kwarg or fn.args.kwonlyargs or fn.args.defaults:
                        raise LowerError(
                            f"Unsupported declaration for verified executable function {fn.name!r}."
                        )
                    parameters = fn.args.posonlyargs + fn.args.args
                    self.locals = {arg.arg: lower_type_ast(arg.annotation) for arg in parameters}
                    params = [PyParam(arg.arg, self._resolved(self.locals[arg.arg])) for arg in parameters]
                    self.ret_ty = lower_type_ast(fn.returns)
                    self.temp = 0
                    self.bounds.clear()
                    decls, executable = self._logic_declarations(fn, params, len(functions))
                    logic.extend(decls)
                    if not executable:
                        continue
                    measure, suite = self._variant(fn.body)
                    body = self.stmts(suite)
                    if isinstance(self.ret_ty, PTUnit):
                        body.append(PSReturn(PEApply(PrimUnit(), [])))
                    variants = [measure] if measure is not None else []
                    functions.append(
                        PyFunc(
                            fn.name,
                            params,
                            self._resolved(self.ret_ty),
                            body,
                            variants,
                            self._target_name(fn.name),
                            ast.get_docstring(fn) or "",
                        )
                    )
                case _:
                    raise LowerError(f"Top-level {type(node).__name__} is outside the verified backend.")
        return PyModule(name, functions, data, logic, ast.get_docstring(tree) or "")


def lower_module_strict(
    tree: ast.Module,
    module_name: str = "Main",
    *,
    effects: dict[str, FunctionEffects] | None = None,
    emit_spec_suffix: bool = True,
) -> PyModule:
    """Resolve a checked module into pure total executable PyIR."""
    eff_map = effects or {}
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef):
            eff = eff_map.get(stmt.name)
            if eff is not None and eff.is_oracle:
                continue
        for node in ast.walk(stmt):
            if isinstance(node, (ast.Name, ast.arg)):
                name = node.id if isinstance(node, ast.Name) else node.arg
                if re.fullmatch(r"_t[0-9]+", name) or name.startswith("__pyspec_"):
                    raise LowerError(f"Source name {name!r} is reserved for compiler temporaries.")
            if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name is not None:
                if re.fullmatch(r"_t[0-9]+", node.name) or node.name.startswith("__pyspec_"):
                    raise LowerError(f"Pattern name {node.name!r} is reserved for compiler temporaries.")
    return _Adapter(tree, eff_map, strict=True, emit_spec_suffix=emit_spec_suffix).lower(
        tree, module_name
    )


def lower_data_decls(source: str) -> list[PyDataDecl]:
    """Extract frozen record and tagged-sum `PyDataDecl`s from a `pyspec` Python source file."""
    tree = ast.parse(source)
    adapter = _Adapter(tree, {}, strict=False)
    data: list[PyDataDecl] = []
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and node.name not in adapter.variant_owner:
            fields = [
                PyParam(field, adapter._resolved(ty))
                for field, ty, _ in adapter._fields(node.name)
            ]
            data.append(
                PyDataDecl(
                    node.name,
                    False,
                    not adapter._needs_beq(PTNamed(node.name)),
                    [PyCtorDecl("mk", fields)],
                    ast.get_docstring(node) or "",
                )
            )
        elif (
            isinstance(node, ast.AnnAssign)
            and isinstance(node.target, ast.Name)
            and node.target.id in adapter.sums
            and _is_type_alias_ann(node.annotation)
        ):
            alias = node.target.id
            ctors = [
                PyCtorDecl(
                    cls,
                    [
                        PyParam(field, adapter._resolved(ty))
                        for field, ty, _ in adapter._fields(cls)
                    ],
                )
                for cls in adapter.sums[alias]
            ]
            data.append(PyDataDecl(alias, True, False, ctors))
    return data


def lower_source_to_pyir(source: str, module_name: str = "Main") -> PyModule:
    """Parse an IR test module, allowing calls supplied by the interpreter's function environment."""
    tree = ast.parse(source)
    _, effects = check_ast(source)
    return _Adapter(tree, effects, strict=False).lower(tree, module_name)
