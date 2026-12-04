"""Thin untrusted frontend adapter lowering CPython `ast.Module` into frozen `PyIR`.

Resolves names, annotations, and syntax into typed PyIR. The verified core consumes
that IR and performs effectful expression lowering.
"""

from __future__ import annotations

import ast
import re

from pyspec.checker import (
    FunctionEffects,
    _extract_union_variants,
    _is_frozen_dataclass_decorator,
    _is_type_alias_ann,
)

from pyspec.transpiler_core import (
    CmpEq,
    CmpGe,
    CmpGt,
    CmpLe,
    CmpLt,
    CmpNe,
    ErrIndex,
    ErrKey,
    ErrValue,
    ErrZeroDiv,
    OpAdd,
    OpAnd,
    OpFloorDiv,
    OpMod,
    OpMul,
    OpOr,
    OpSub,
    PEApply,
    PEAscribe,
    PEBinOp,
    PEBool,
    PECall,
    PECmp,
    PEGet,
    PEInt,
    PELen,
    PEList,
    PENone,
    PESlice,
    PEStr,
    PEUnOp,
    PEVar,
    PSAppend,
    PSForElem,
    PSForRange,
    PSIf,
    PSLet,
    PSMatch,
    PSRaise,
    PSReturn,
    PSSet,
    PSWhile,
    PTBool,
    PTInt,
    PTList,
    PTNamed,
    PTOption,
    PTPair,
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
    PrimField,
    PrimLiteralIndex,
    PrimSome,
    PrimStrBool,
    PrimStrInt,
    PrimTuple,
    PrimTupleGet,
    PrimUnit,
    PyBinOp,
    PyCtorDecl,
    PyDataDecl,
    PyPattern,
    PyCmpOp,
    PyErrKind,
    PyExpr,
    PyFunc,
    PyModule,
    PyParam,
    PyStmt,
    PyType,
    UnNeg,
    UnNot,
    expr_is_fallible,
)


class LowerError(Exception):
    """Raised when an AST construct lies outside the `PyIR` core subset."""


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
        if ann.id == "None":
            return PTUnit()
        return PTNamed(ann.id)
    if isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name):
        if ann.value.id in {"list", "Sequence", "Seq"}:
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
    if isinstance(op, ast.FloorDiv):
        return OpFloorDiv()
    if isinstance(op, ast.Mod):
        return OpMod()
    raise LowerError(f"Unsupported binary operator in PyIR: {type(op).__name__}")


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


def _lower_err(exc: ast.expr | None) -> PyErrKind:
    name = ""
    if isinstance(exc, ast.Call) and isinstance(exc.func, ast.Name):
        name = exc.func.id
    elif isinstance(exc, ast.Name):
        name = exc.id
    if name == "IndexError":
        return ErrIndex()
    if name == "ZeroDivisionError":
        return ErrZeroDiv()
    if name == "KeyError":
        return ErrKey()
    return ErrValue()


def _tuple_type(items: list[PyType]) -> PyType:
    if not items:
        return PTUnit()
    if len(items) == 1:
        return PTPair(items[0], PTUnit())
    tail = items[-1]
    for item in reversed(items[:-1]):
        tail = PTPair(item, tail)
    return tail


def _tuple_field(ty: PyType | None, index: int, arity: int) -> PyType | None:
    for _ in range(index):
        if not isinstance(ty, PTPair):
            return None
        ty = ty.right
    if index == arity - 1 and arity > 1:
        return ty
    return ty.left if isinstance(ty, PTPair) else None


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


class _Adapter:
    def __init__(
        self, tree: ast.Module, effects: dict[str, FunctionEffects], *, strict: bool
    ) -> None:
        self.effects = effects
        self.strict = strict
        self.classes: dict[str, list[tuple[str, PyType, ast.expr | None]]] = {}
        self.sums: dict[str, list[str]] = {}
        self.variant_owner: dict[str, str] = {}
        self.functions: dict[str, ast.FunctionDef] = {}
        self.locals: dict[str, PyType] = {}
        self.ret_ty: PyType = PTUnit()
        self.temp = 0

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
                return self.locals.get(name)
            case ast.List(elts=items):
                if items:
                    elem = self._type_of(items[0])
                    return PTList(elem) if elem is not None else None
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
                    return ty if isinstance(index, ast.Slice) else ty.elem
            case ast.BinOp(left=left, op=op, right=right):
                if isinstance(op, ast.Add):
                    return self._type_of(left) or self._type_of(right)
                return PTInt()
            case ast.UnaryOp(op=op):
                return PTBool() if isinstance(op, ast.Not) else PTInt()
            case ast.BoolOp() | ast.Compare():
                return PTBool()
            case ast.Call(func=ast.Attribute(value=base, attr="copy")):
                return self._type_of(base)
            case ast.Call(func=ast.Name(id=name)):
                if name == "len":
                    return PTInt()
                if name == "str":
                    return PTStr()
                if name in self.classes:
                    return PTNamed(name)
                if name in self.functions:
                    return lower_type_ast(self.functions[name].returns)
        return None

    def _constructor(
        self, name: str, args: list[ast.expr], keywords: list[ast.keyword]
    ) -> PyExpr:
        fields = self._fields(name)
        if len(args) > len(fields):
            raise LowerError(f"Too many positional arguments to {name!r}.")
        indices = {field: i for i, (field, _, _) in enumerate(fields[:len(args)])}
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
                and isinstance(default.func, ast.Name) and default.func.id == "field"
                and not default.args and len(default.keywords) == 1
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

    def expr(self, expr: ast.expr, expected: PyType | None = None) -> PyExpr:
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
                return PEVar(name)
            case ast.List(elts=items):
                elem = expected.elem if isinstance(expected, PTList) else None
                return PEList([self.expr(item, elem) for item in items])
            case ast.Tuple(elts=items):
                return PEApply(PrimTuple(), [
                    self.expr(item, _tuple_field(expected, i, len(items)))
                    for i, item in enumerate(items)
                ])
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
                arr = self.expr(base)
                if isinstance(index, ast.Slice):
                    if index.step is not None:
                        raise LowerError("Slice steps are outside the verified backend.")
                    lo = self.expr(index.lower) if index.lower is not None else PEInt(0)
                    hi = self.expr(index.upper) if index.upper is not None else PEInt(0)
                    return PESlice(arr, index.lower is not None, lo, index.upper is not None, hi)
                const = _int_literal(index)
                if isinstance(base, ast.List) and const is not None and -len(base.elts) <= const < len(base.elts):
                    norm = const if const >= 0 else const + len(base.elts)
                    return PEApply(PrimLiteralIndex(norm), [arr])
                return PEGet(arr, self.expr(index))
            case ast.Call(func=ast.Attribute(value=base, attr="copy"), args=[], keywords=[]):
                return self.expr(base, expected)
            case ast.Call(func=ast.Name(id=name), args=args, keywords=keywords):
                if name in self.classes:
                    return self._constructor(name, args, keywords)
                if keywords:
                    raise LowerError(f"Keyword arguments to {name!r} are outside the verified backend.")
                if name == "len" and len(args) == 1:
                    return PELen(self.expr(args[0]))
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
                    effect = self.effects.get(name)
                    if effect is not None and effect.is_fallible:
                        raise LowerError(f"Call to fallible function {name!r} is outside this slice.")
                    fn = self.functions[name]
                    params = fn.args.posonlyargs + fn.args.args
                    if len(args) != len(params):
                        raise LowerError(f"Mismatched argument count for {name!r}.")
                    return PECall(f"{name}_spec", [
                        self.expr(arg, lower_type_ast(param.annotation))
                        for arg, param in zip(args, params, strict=True)
                    ])
                if not self.strict:
                    return PECall(name, [self.expr(arg) for arg in args])
        raise LowerError(f"Unsupported expression in PyIR: {ast.dump(expr)}")

    def _pattern(self, pattern: ast.pattern, ty: PyType | None) -> PyPattern:
        match pattern:
            case ast.MatchAs(pattern=None, name=None):
                return PatWildcard()
            case ast.MatchAs(pattern=sub, name=name):
                if name is None:
                    assert sub is not None
                    return self._pattern(sub, ty)
                if ty is not None:
                    self.locals[name] = ty
                return PatCapture(name) if sub is None else PatAs(self._pattern(sub, ty), name)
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
                return PatOr([self._pattern(p, ty) for p in patterns])
            case ast.MatchClass(cls=ast.Name(id=name), patterns=pos, kwd_attrs=attrs, kwd_patterns=kw):
                fields = self._fields(name)
                if len(pos) > len(fields) or any(attr not in {f for f, _, _ in fields} for attr in attrs):
                    raise LowerError(f"Invalid pattern for class {name!r}.")
                kw_patterns = dict(zip(attrs, kw, strict=True))
                return PatCtor(self._ctor_name(name), [
                    self._pattern(pos[i], fty) if i < len(pos)
                    else self._pattern(kw_patterns[field], fty) if field in kw_patterns
                    else PatWildcard()
                    for i, (field, fty, _) in enumerate(fields)
                ])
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
        result = [PSLet(temp, self.expr(value))]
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
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str):
                continue
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
                call = stmt.value
                if isinstance(call.func, ast.Name) and call.func.id == "variant":
                    if len(call.args) != 1 or call.keywords or not isinstance(self._type_of(call.args[0]), PTInt):
                        raise LowerError("A variant requires one integer measure.")
                    measure = self.expr(call.args[0])
                    if expr_is_fallible(measure):
                        raise LowerError("A variant measure must be total.")
                    return measure, stmts[:i] + stmts[i + 1:]
            break
        return None, stmts

    def stmts(self, stmts: list[ast.stmt]) -> list[PyStmt]:
        out: list[PyStmt] = []
        for i, stmt in enumerate(stmts):
            match stmt:
                case ast.Pass() | ast.Expr(value=ast.Constant(value=str())):
                    continue
                case ast.Return(value=value):
                    out.append(PSReturn(self.expr(value, self.ret_ty) if value is not None
                                        else PEApply(PrimUnit(), [])))
                case ast.Raise(exc=exc, cause=None):
                    if exc is None:
                        raise LowerError("Bare raise is outside the verified backend.")
                    out.append(PSRaise(_lower_err(exc)))
                case ast.AnnAssign(target=ast.Name(id=name), annotation=ann, value=value) if value is not None:
                    out.append(self._let(name, value, lower_type_ast(ann)))
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    out.append(self._let(name, value))
                case ast.Assign(targets=[ast.Tuple() as target], value=value):
                    out.extend(self._unpack(target, value))
                case ast.Assign(targets=[ast.Subscript(value=ast.Name(id=name), slice=index)], value=value):
                    ty = self.locals.get(name)
                    elem = ty.elem if isinstance(ty, PTList) else None
                    out.append(PSSet(name, self.expr(index), self.expr(value, elem)))
                case ast.AugAssign(target=ast.Name(id=name), op=op, value=value):
                    out.append(self._let(name, ast.BinOp(left=ast.Name(id=name, ctx=ast.Load()), op=op, right=value)))
                case ast.Expr(value=ast.Call(func=ast.Attribute(value=ast.Name(id=name), attr="append"),
                                             args=[value], keywords=[])):
                    ty = self.locals.get(name)
                    elem = ty.elem if isinstance(ty, PTList) else None
                    out.append(PSAppend(name, self.expr(value, elem)))
                case ast.Expr(value=ast.Call(func=ast.Attribute(value=ast.Name(id=name), attr="extend"),
                                             args=[value], keywords=[])):
                    out.append(PSLet(name, PEApply(PrimConcat(), [PEVar(name), self.expr(value, self.locals.get(name))])))
                case ast.If(test=test, body=body, orelse=otherwise):
                    out.append(PSIf(self.expr(test), self._block(body, self.locals.copy()),
                                    self._block(otherwise, self.locals.copy())))
                case ast.For(target=ast.Name(id=name), iter=ast.Call(func=ast.Name(id="range"), args=args,
                                                                    keywords=[]), body=body, orelse=[]):
                    if len(args) == 1:
                        lo, hi = PEInt(0), self.expr(args[0])
                    elif len(args) == 2:
                        lo, hi = self.expr(args[0]), self.expr(args[1])
                    else:
                        raise LowerError("range() with step is outside the verified backend.")
                    out.append(PSForRange(name, lo, hi, self._block(body, self.locals | {name: PTInt()})))
                case ast.For(target=ast.Name(id=name), iter=items, body=body, orelse=[]):
                    ty = self._type_of(items)
                    if not isinstance(ty, PTList):
                        raise LowerError("Verified element iteration requires a list or sequence.")
                    if isinstance(items, ast.Name) and name == items.id:
                        raise LowerError("Iteration target cannot rebind the iterated container.")
                    if isinstance(items, ast.Name):
                        for node in ast.walk(ast.Module(body=body, type_ignores=[])):
                            if (
                                isinstance(node, ast.Subscript) and isinstance(node.ctx, ast.Store)
                                and isinstance(node.value, ast.Name) and node.value.id == items.id
                            ) or (
                                isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                                and node.func.attr in {"append", "extend", "pop"}
                                and isinstance(node.func.value, ast.Name) and node.func.value.id == items.id
                            ):
                                raise LowerError(f"Mutating {items.id!r} during iteration is outside this slice.")
                    out.append(PSForElem(name, self.expr(items), self._block(body, self.locals | {name: ty.elem})))
                case ast.While(test=test, body=body, orelse=[]):
                    cond = self.expr(test)
                    measure, body = self._variant(body)
                    if measure is None:
                        raise LowerError("A verified while loop requires a leading variant(...).")
                    if expr_is_fallible(cond):
                        raise LowerError("A verified while condition must be total.")
                    out.append(PSWhile(cond, measure, self._block(body, self.locals.copy())))
                case ast.Match(subject=subject, cases=cases):
                    start_locals = self.locals
                    arms: list[tuple[PyPattern, list[PyStmt]]] = []
                    ty = self._type_of(subject)
                    follow = stmts[i + 1:]
                    live_after = {
                        n.id for s in follow for n in ast.walk(s)
                        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)
                    }
                    patterns: list[tuple[PyPattern, dict[str, PyType], list[ast.stmt]]] = []
                    for case in cases:
                        if case.guard is not None:
                            raise LowerError("Case guards are outside the verified backend.")
                        self.locals = start_locals.copy()
                        pattern = self._pattern(case.pattern, ty)
                        patterns.append((pattern, self.locals, case.body))
                    self.locals = start_locals
                    move_tail = any((set(bindings) - start_locals.keys()) & live_after
                                    for _, bindings, _ in patterns)
                    for pattern, bindings, body in patterns:
                        arms.append((pattern, self._block(body + follow if move_tail else body, bindings)))
                    out.append(PSMatch(self.expr(subject), arms))
                    if move_tail:
                        return out
                case _:
                    raise LowerError(f"Unsupported statement in PyIR: {ast.dump(stmt)}")
        return out

    def lower(self, tree: ast.Module, name: str) -> PyModule:
        functions: list[PyFunc] = []
        data: list[PyDataDecl] = []
        for node in tree.body:
            match node:
                case ast.Import() | ast.ImportFrom() | ast.Expr(value=ast.Constant(value=str())):
                    continue
                case ast.ClassDef(name=cls) if cls not in self.variant_owner:
                    fields = [PyParam(field, self._resolved(ty)) for field, ty, _ in self._fields(cls)]
                    data.append(PyDataDecl(cls, False, not self._needs_beq(PTNamed(cls)),
                                           [PyCtorDecl("mk", fields)]))
                case ast.ClassDef():
                    continue
                case ast.AnnAssign(target=ast.Name(id=alias)) if alias in self.sums and _is_type_alias_ann(node.annotation):
                    ctors = [PyCtorDecl(cls, [
                        PyParam(field, self._resolved(ty)) for field, ty, _ in self._fields(cls)
                    ]) for cls in self.sums[alias]]
                    data.append(PyDataDecl(alias, True, False, ctors))
                case ast.FunctionDef() as fn:
                    if fn.decorator_list or fn.args.vararg or fn.args.kwarg or fn.args.kwonlyargs or fn.args.defaults:
                        raise LowerError(f"Unsupported declaration for verified executable function {fn.name!r}.")
                    parameters = fn.args.posonlyargs + fn.args.args
                    self.locals = {arg.arg: lower_type_ast(arg.annotation) for arg in parameters}
                    params = [PyParam(arg.arg, self._resolved(self.locals[arg.arg])) for arg in parameters]
                    self.ret_ty = lower_type_ast(fn.returns)
                    self.temp = 0
                    measure, suite = self._variant(fn.body)
                    body = self.stmts(suite)
                    if isinstance(self.ret_ty, PTUnit):
                        body.append(PSReturn(PEApply(PrimUnit(), [])))
                    variants = [measure] if measure is not None else []
                    functions.append(PyFunc(fn.name, params, self._resolved(self.ret_ty), body, variants))
                case _:
                    raise LowerError(f"Top-level {type(node).__name__} is outside the verified backend.")
        return PyModule(name, functions, data)


def lower_module_strict(
    tree: ast.Module, module_name: str = "Main", *, effects: dict[str, FunctionEffects] | None = None
) -> PyModule:
    """Resolve a checked module into executable PyIR."""
    for node in ast.walk(tree):
        if isinstance(node, (ast.Name, ast.arg)):
            name = node.id if isinstance(node, ast.Name) else node.arg
            if re.fullmatch(r"_t[0-9]+", name) or name.startswith("__pyspec_"):
                raise LowerError(f"Source name {name!r} is reserved for compiler temporaries.")
        if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name is not None:
            if re.fullmatch(r"_t[0-9]+", node.name) or node.name.startswith("__pyspec_"):
                raise LowerError(f"Pattern name {node.name!r} is reserved for compiler temporaries.")
    return _Adapter(tree, effects or {}, strict=True).lower(tree, module_name)


def lower_source_to_pyir(source: str, module_name: str = "Main") -> PyModule:
    """Parse an IR test module, allowing calls supplied by the interpreter's function environment."""
    tree = ast.parse(source)
    return _Adapter(tree, {}, strict=False).lower(tree, module_name)
