"""Self-hosted verified transpiler core (`PyIR -> LeanIR`) written inside the pure, total, immutable `pyspec` subset.

This module is simultaneously:
1. Executable Python used by the `py2lean` pipeline (`ast_lower -> transpiler_core -> lean_printer`),
2. Accepted by `pyspec.checker` (Stage 1 `ty` + Stage 2 pure/total/immutable AST checker), and
3. Self-transpiled by `py2lean` into `core/lean/TranspilerCore.lean`, where Lean 4
   mechanically proves big-step semantic preservation directly on the generated Lean definitions.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TypeAlias

# ============================================================================
# PyIR: Frozen algebraic data types representing the pure total Python subset
# ============================================================================


@dataclass(frozen=True)
class PTInt:
    """Python `int` type."""


@dataclass(frozen=True)
class PTBool:
    """Python `bool` type."""


@dataclass(frozen=True)
class PTStr:
    """Python `str` type."""


@dataclass(frozen=True)
class PTUnit:
    """Python `None` type."""


@dataclass(frozen=True)
class PTList:
    """Python `list[elem]` type."""

    elem: PyType


@dataclass(frozen=True)
class PTOption:
    """Python `Optional[elem]` type."""

    elem: PyType


@dataclass(frozen=True)
class PTNamed:
    """User-defined frozen dataclass or sum type."""

    name: str


@dataclass(frozen=True)
class PTPair:
    left: PyType
    right: PyType


@dataclass(frozen=True)
class PTProp:
    pass


PyType: TypeAlias = PTInt | PTBool | PTStr | PTUnit | PTList | PTOption | PTNamed | PTPair | PTProp


@dataclass(frozen=True)
class OpAdd:
    """Integer addition `+`."""


@dataclass(frozen=True)
class OpSub:
    """Integer subtraction `-`."""


@dataclass(frozen=True)
class OpMul:
    """Integer multiplication `*`."""


@dataclass(frozen=True)
class OpAnd:
    """Boolean conjunction `and`."""


@dataclass(frozen=True)
class OpOr:
    """Boolean disjunction `or`."""


PyBinOp: TypeAlias = OpAdd | OpSub | OpMul | OpAnd | OpOr


@dataclass(frozen=True)
class UnNeg:
    """Unary integer negation `-x`."""


@dataclass(frozen=True)
class UnNot:
    """Boolean negation `not x`."""


PyUnOp: TypeAlias = UnNeg | UnNot


@dataclass(frozen=True)
class CmpEq:
    """Equality `==`."""


@dataclass(frozen=True)
class CmpNe:
    """Inequality `!=`."""


@dataclass(frozen=True)
class CmpLt:
    """Strict less-than `<`."""


@dataclass(frozen=True)
class CmpLe:
    """Less-than-or-equal `<=`."""


@dataclass(frozen=True)
class CmpGt:
    """Strict greater-than `>`."""


@dataclass(frozen=True)
class CmpGe:
    """Greater-than-or-equal `>=`."""


PyCmpOp: TypeAlias = CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe


# Pure total operations whose Python and Lean stdlib evaluation agree on all arguments.
@dataclass(frozen=True)
class PrimTuple:
    pass


@dataclass(frozen=True)
class PrimTupleGet:
    index: int
    arity: int


@dataclass(frozen=True)
class PrimCtor:
    name: str
    field_order: list[int]


@dataclass(frozen=True)
class PrimField:
    name: str
    index: int


@dataclass(frozen=True)
class PrimConcat:
    pass


@dataclass(frozen=True)
class PrimStrInt:
    pass


@dataclass(frozen=True)
class PrimStrBool:
    pass


@dataclass(frozen=True)
class PrimSome:
    pass


@dataclass(frozen=True)
class PrimUnit:
    pass


@dataclass(frozen=True)
class PrimLiteralIndex:
    index: int


@dataclass(frozen=True)
class PrimToNat:
    pass


@dataclass(frozen=True)
class PrimOptionToInt:
    pass


@dataclass(frozen=True)
class PrimDecide:
    pass


@dataclass(frozen=True)
class PrimProvenIndex:
    pass


@dataclass(frozen=True)
class PrimSafeDiv:
    """Total floored division returning `Optional[int]` (`None` when `b == 0`)."""


@dataclass(frozen=True)
class PrimSafeMod:
    """Total floored modulo returning `Optional[int]` (`None` when `b == 0`)."""


@dataclass(frozen=True)
class PrimFDiv:
    """Total floored division matching Lean `Int.fdiv` (`0` when `b == 0`)."""


@dataclass(frozen=True)
class PrimFMod:
    """Total floored modulo matching Lean `Int.fmod` (`a` when `b == 0`)."""


@dataclass(frozen=True)
class PrimGetOpt:
    """Total 0-based sequence lookup returning `Optional[T]`."""


@dataclass(frozen=True)
class PrimGetOr:
    """Total 0-based sequence lookup returning a default when out of bounds."""


@dataclass(frozen=True)
class PrimSlice:
    """Total clamped 0-based slice matching Lean `Array.extract`."""


PurePrimitive: TypeAlias = (
    PrimTuple
    | PrimTupleGet
    | PrimCtor
    | PrimField
    | PrimConcat
    | PrimStrInt
    | PrimStrBool
    | PrimSome
    | PrimUnit
    | PrimLiteralIndex
    | PrimToNat
    | PrimOptionToInt
    | PrimDecide
    | PrimProvenIndex
    | PrimSafeDiv
    | PrimSafeMod
    | PrimFDiv
    | PrimFMod
    | PrimGetOpt
    | PrimGetOr
    | PrimSlice
)


@dataclass(frozen=True)
class PEInt:
    """Integer constant literal."""

    value: int


@dataclass(frozen=True)
class PEBool:
    """Boolean constant literal."""

    value: bool


@dataclass(frozen=True)
class PEStr:
    """String constant literal."""

    value: str


@dataclass(frozen=True)
class PENone:
    """`None` literal."""


@dataclass(frozen=True)
class PEVar:
    """Local variable or parameter reference."""

    name: str


@dataclass(frozen=True)
class PEBinOp:
    """Pure binary operation expression."""

    op: PyBinOp
    left: PyExpr
    right: PyExpr


@dataclass(frozen=True)
class PEUnOp:
    """Unary operation expression."""

    op: PyUnOp
    operand: PyExpr


@dataclass(frozen=True)
class PECmp:
    """Comparison expression."""

    op: PyCmpOp
    left: PyExpr
    right: PyExpr


@dataclass(frozen=True)
class PEIf:
    """Conditional expression `then_expr if cond else else_expr`."""

    cond: PyExpr
    then_expr: PyExpr
    else_expr: PyExpr


@dataclass(frozen=True)
class PELen:
    """`len(arr)` expression."""

    arr: PyExpr


@dataclass(frozen=True)
class PEList:
    """List literal `[e1, ..., ek]`."""

    elems: list[PyExpr]


@dataclass(frozen=True)
class PECompElem:
    """Pure element list comprehension `[body for var in items (if cond)]`."""

    var: str
    items: PyExpr
    body: PyExpr
    has_cond: bool
    cond: PyExpr


@dataclass(frozen=True)
class PECompRange:
    """Pure range list comprehension `[body for var in range(lo, hi) (if cond)]`."""

    var: str
    lo: PyExpr
    hi: PyExpr
    body: PyExpr
    has_cond: bool
    cond: PyExpr


@dataclass(frozen=True)
class PECall:
    """Direct function call `fn(args...)`."""

    fn: str
    args: list[PyExpr]


@dataclass(frozen=True)
class PEApply:
    op: PurePrimitive
    args: list[PyExpr]


@dataclass(frozen=True)
class PEAscribe:
    value: PyExpr
    ty: PyType


PyExpr: TypeAlias = (
    PEInt
    | PEBool
    | PEStr
    | PENone
    | PEVar
    | PEBinOp
    | PEUnOp
    | PECmp
    | PEIf
    | PELen
    | PEList
    | PECompElem
    | PECompRange
    | PECall
    | PEApply
    | PEAscribe
)


@dataclass(frozen=True)
class PatWildcard:
    pass


@dataclass(frozen=True)
class PatCapture:
    name: str


@dataclass(frozen=True)
class PatAs:
    pattern: PyPattern
    name: str


@dataclass(frozen=True)
class PatInt:
    value: int


@dataclass(frozen=True)
class PatBool:
    value: bool


@dataclass(frozen=True)
class PatStr:
    value: str


@dataclass(frozen=True)
class PatNone:
    pass


@dataclass(frozen=True)
class PatCtor:
    name: str
    patterns: list[PyPattern]


@dataclass(frozen=True)
class PatOr:
    patterns: list[PyPattern]


PyPattern: TypeAlias = (
    PatWildcard | PatCapture | PatAs | PatInt | PatBool | PatStr | PatNone | PatCtor | PatOr
)


@dataclass(frozen=True)
class PSLet:
    """Local variable binding or rebinding `name = val`."""

    name: str
    val: PyExpr


@dataclass(frozen=True)
class PSIf:
    """Conditional `if cond: then_body else: else_body`."""

    cond: PyExpr
    then_body: list[PyStmt]
    else_body: list[PyStmt]


@dataclass(frozen=True)
class PSForRange:
    """Counted loop `for var in range(lo, hi): body`."""

    var: str
    lo: PyExpr
    hi: PyExpr
    body: list[PyStmt]


@dataclass(frozen=True)
class PSForElem:
    var: str
    items: PyExpr
    body: list[PyStmt]


@dataclass(frozen=True)
class PSMatch:
    subject: PyExpr
    arms: list[tuple[PyPattern, list[PyStmt]]]


@dataclass(frozen=True)
class PSWhile:
    """`while cond:` loop; `variants` holds the optional `variant(...)` measure (a proof hint only)."""

    cond: PyExpr
    variants: list[PyExpr]
    body: list[PyStmt]


@dataclass(frozen=True)
class PSReturn:
    """Function return statement."""

    val: PyExpr


PyStmt: TypeAlias = PSLet | PSIf | PSForRange | PSForElem | PSMatch | PSWhile | PSReturn


@dataclass(frozen=True)
class PyParam:
    """Typed function parameter."""

    name: str
    ty: PyType


# Definitional logic in verleank is shared across the executable IR boundary.
# The same term tree describes the contract before and after parameter-type lowering.
@dataclass(frozen=True)
class LogicName:
    name: str


@dataclass(frozen=True)
class LogicInt:
    value: int


@dataclass(frozen=True)
class LogicBool:
    value: bool
    proposition: bool


@dataclass(frozen=True)
class LogicStr:
    value: str


@dataclass(frozen=True)
class LogicCall:
    name: str
    args: list[LogicExpr]


@dataclass(frozen=True)
class LogicOp:
    kind: str
    args: list[LogicExpr]


@dataclass(frozen=True)
class LogicBind:
    kind: str
    params: list[PyParam]
    typed: bool
    body: LogicExpr


@dataclass(frozen=True)
class LogicMatch:
    subject: LogicExpr
    arms: list[LogicExpr]


@dataclass(frozen=True)
class LogicArm:
    pattern: PyPattern
    body: LogicExpr


LogicExpr: TypeAlias = (
    LogicName
    | LogicInt
    | LogicBool
    | LogicStr
    | LogicCall
    | LogicOp
    | LogicBind
    | LogicMatch
    | LogicArm
)


@dataclass(frozen=True)
class PyFunc:
    """Single pure total function in `PyIR`."""

    name: str
    params: list[PyParam]
    ret_ty: PyType
    body: list[PyStmt]
    variants: list[PyExpr] = field(default_factory=list)
    emitted_name: str = ""
    doc: str = ""


@dataclass(frozen=True)
class PyCtorDecl:
    name: str
    fields: list[PyParam]


@dataclass(frozen=True)
class PyDataDecl:
    name: str
    is_sum: bool
    derives_decidable_eq: bool
    constructors: list[PyCtorDecl]
    doc: str = ""


@dataclass(frozen=True)
class PyLogicRule:
    name: str
    params: list[PyParam]
    premises: list[LogicExpr]
    conclusion: LogicExpr


@dataclass(frozen=True)
class PyLogicDecl:
    name: str
    before_func: int
    kind: str
    params: list[PyParam]
    ret_ty: PyType
    body: LogicExpr
    rules: list[PyLogicRule]
    doc: str


@dataclass(frozen=True)
class PyModule:
    """Top-level `PyIR` module."""

    name: str
    funcs: list[PyFunc]
    data: list[PyDataDecl] = field(default_factory=list)
    logic: list[PyLogicDecl] = field(default_factory=list)
    doc: str = ""


# ============================================================================
# LeanIR: Frozen algebraic data types representing pure total Lean 4.36.0 code
# ============================================================================


@dataclass(frozen=True)
class LTInt:
    """Lean `Int`."""


@dataclass(frozen=True)
class LTBool:
    """Lean `Bool`."""


@dataclass(frozen=True)
class LTStr:
    """Lean `String`."""


@dataclass(frozen=True)
class LTUnit:
    """Lean `Unit`."""


@dataclass(frozen=True)
class LTArray:
    """Lean `Array elem`."""

    elem: LeanType


@dataclass(frozen=True)
class LTOption:
    """Lean `Option elem`."""

    elem: LeanType


@dataclass(frozen=True)
class LTNamed:
    """Named Lean type."""

    name: str


@dataclass(frozen=True)
class LTPair:
    left: LeanType
    right: LeanType


@dataclass(frozen=True)
class LTProp:
    pass


LeanType: TypeAlias = LTInt | LTBool | LTStr | LTUnit | LTArray | LTOption | LTNamed | LTPair | LTProp


@dataclass(frozen=True)
class LEInt:
    """Lean integer literal."""

    value: int


@dataclass(frozen=True)
class LEBool:
    """Lean boolean literal."""

    value: bool


@dataclass(frozen=True)
class LEStr:
    """Lean string literal."""

    value: str


@dataclass(frozen=True)
class LENone:
    """Lean `none`."""


@dataclass(frozen=True)
class LEVar:
    """Lean variable reference."""

    name: str


@dataclass(frozen=True)
class LEBinOp:
    """Pure Lean binary operation (`+`, `-`, `*`, `&&`, `||`)."""

    op: PyBinOp
    left: LeanExpr
    right: LeanExpr


@dataclass(frozen=True)
class LEUnOp:
    """Pure Lean unary operation."""

    op: PyUnOp
    operand: LeanExpr


@dataclass(frozen=True)
class LECmp:
    """Pure Lean boolean comparison."""

    op: PyCmpOp
    left: LeanExpr
    right: LeanExpr


@dataclass(frozen=True)
class LEIf:
    """Pure Lean conditional expression `if cond then then_expr else else_expr`."""

    cond: LeanExpr
    then_expr: LeanExpr
    else_expr: LeanExpr


@dataclass(frozen=True)
class LESizeInt:
    """Lowered `(arr.size : Int)`."""

    arr: LeanExpr


@dataclass(frozen=True)
class LEArray:
    """Lean array literal `#[...]`."""

    elems: list[LeanExpr]


@dataclass(frozen=True)
class LECompElem:
    """Lowered pure element array comprehension (`attach.map` / `attach.filterMap`)."""

    var: str
    items: LeanExpr
    body: LeanExpr
    has_cond: bool
    cond: LeanExpr


@dataclass(frozen=True)
class LECompRange:
    """Lowered pure range array comprehension (`Array.ofFn` / `filterMap`)."""

    var: str
    lo: LeanExpr
    hi: LeanExpr
    body: LeanExpr
    has_cond: bool
    cond: LeanExpr


@dataclass(frozen=True)
class LECall:
    """Pure Lean function application."""

    fn: str
    args: list[LeanExpr]


@dataclass(frozen=True)
class LEApply:
    op: PurePrimitive
    args: list[LeanExpr]


@dataclass(frozen=True)
class LEAscribe:
    value: LeanExpr
    ty: LeanType


LeanExpr: TypeAlias = (
    LEInt
    | LEBool
    | LEStr
    | LENone
    | LEVar
    | LEBinOp
    | LEUnOp
    | LECmp
    | LEIf
    | LESizeInt
    | LEArray
    | LECompElem
    | LECompRange
    | LECall
    | LEApply
    | LEAscribe
)


@dataclass(frozen=True)
class LSAssign:
    """Local binding/rebinding `name := val`."""

    name: str
    val: LeanExpr


@dataclass(frozen=True)
class LSIf:
    """Conditional statement."""

    cond: LeanExpr
    then_body: list[LeanStmt]
    else_body: list[LeanStmt]


@dataclass(frozen=True)
class LSForRange:
    """Total counted `for` loop over `[0:Int.toNat (hi - lo)]`."""

    var: str
    lo: LeanExpr
    hi: LeanExpr
    body: list[LeanStmt]


@dataclass(frozen=True)
class LSForElem:
    var: str
    items: LeanExpr
    body: list[LeanStmt]


@dataclass(frozen=True)
class LSMatch:
    subject: LeanExpr
    arms: list[tuple[PyPattern, list[LeanStmt]]]


@dataclass(frozen=True)
class LSWhile:
    """`while cond do` loop; a present variant is printed as `decreasing` for `vcgen`."""

    cond: LeanExpr
    variants: list[LeanExpr]
    body: list[LeanStmt]


@dataclass(frozen=True)
class LSReturn:
    """Pure `return val` inside `Id.run do`."""

    val: LeanExpr


LeanStmt: TypeAlias = LSAssign | LSIf | LSForRange | LSForElem | LSMatch | LSWhile | LSReturn


@dataclass(frozen=True)
class LeanParam:
    """Typed Lean function parameter."""

    name: str
    ty: LeanType


@dataclass(frozen=True)
class LeanFunc:
    """Lowered pure total Lean function definition."""

    name: str
    params: list[LeanParam]
    ret_ty: LeanType
    body: list[LeanStmt]
    variants: list[LeanExpr] = field(default_factory=list)
    emitted_name: str = ""
    doc: str = ""


@dataclass(frozen=True)
class LeanCtorDecl:
    name: str
    fields: list[LeanParam]


@dataclass(frozen=True)
class LeanDataDecl:
    name: str
    is_sum: bool
    derives_decidable_eq: bool
    constructors: list[LeanCtorDecl]
    doc: str = ""


@dataclass(frozen=True)
class LeanLogicRule:
    name: str
    params: list[LeanParam]
    premises: list[LogicExpr]
    conclusion: LogicExpr


@dataclass(frozen=True)
class LeanLogicDecl:
    name: str
    before_func: int
    kind: str
    params: list[LeanParam]
    ret_ty: LeanType
    body: LogicExpr
    rules: list[LeanLogicRule]
    doc: str


@dataclass(frozen=True)
class LeanModule:
    """Lowered pure total Lean 4 module."""

    name: str
    funcs: list[LeanFunc]
    data: list[LeanDataDecl] = field(default_factory=list)
    logic: list[LeanLogicDecl] = field(default_factory=list)
    doc: str = ""


# ============================================================================
# Pure Total Lowering: PyIR -> LeanIR (direct structural homomorphism)
# ============================================================================


def lower_type(t: PyType) -> LeanType:
    """Translate a `PyType` into its `LeanType` representation."""
    match t:
        case PTProp():
            return LTProp()
        case PTInt():
            return LTInt()
        case PTBool():
            return LTBool()
        case PTStr():
            return LTStr()
        case PTUnit():
            return LTUnit()
        case PTList(elem):
            return LTArray(lower_type(elem))
        case PTOption(elem):
            return LTOption(lower_type(elem))
        case PTNamed(name):
            return LTNamed(name)
        case PTPair(left, right):
            return LTPair(lower_type(left), lower_type(right))


def lower_expr(e: PyExpr) -> LeanExpr:
    """Lower a pure total `PyExpr` directly into a `LeanExpr`."""
    match e:
        case PEInt(v):
            return LEInt(v)
        case PEBool(b):
            return LEBool(b)
        case PEStr(s):
            return LEStr(s)
        case PENone():
            return LENone()
        case PEVar(name):
            return LEVar(name)
        case PEBinOp(op, left, right):
            return LEBinOp(op, lower_expr(left), lower_expr(right))
        case PEUnOp(op, operand):
            return LEUnOp(op, lower_expr(operand))
        case PECmp(op, left, right):
            return LECmp(op, lower_expr(left), lower_expr(right))
        case PEIf(cond, then_expr, else_expr):
            return LEIf(lower_expr(cond), lower_expr(then_expr), lower_expr(else_expr))
        case PELen(arr):
            return LESizeInt(lower_expr(arr))
        case PEList(elems):
            return LEArray([lower_expr(elem) for elem in elems])
        case PECompElem(var, items, body, has_cond, cond):
            return LECompElem(var, lower_expr(items), lower_expr(body), has_cond, lower_expr(cond))
        case PECompRange(var, lo, hi, body, has_cond, cond):
            return LECompRange(
                var, lower_expr(lo), lower_expr(hi), lower_expr(body), has_cond, lower_expr(cond)
            )
        case PECall(fn, args):
            return LECall(fn, [lower_expr(arg) for arg in args])
        case PEAscribe(value, ty):
            return LEAscribe(lower_expr(value), lower_type(ty))
        case PEApply(op, args):
            return LEApply(op, [lower_expr(arg) for arg in args])


def lower_stmt(s: PyStmt) -> LeanStmt:
    """Lower a single pure total `PyStmt` into a `LeanStmt`."""
    match s:
        case PSLet(name, val):
            return LSAssign(name, lower_expr(val))
        case PSIf(cond, then_body, else_body):
            return LSIf(
                lower_expr(cond),
                [lower_stmt(ts) for ts in then_body],
                [lower_stmt(es) for es in else_body],
            )
        case PSForRange(var, lo, hi, body):
            return LSForRange(var, lower_expr(lo), lower_expr(hi), [lower_stmt(bs) for bs in body])
        case PSForElem(var, items, body):
            return LSForElem(var, lower_expr(items), [lower_stmt(bs) for bs in body])
        case PSMatch(subject, arms):
            return LSMatch(
                lower_expr(subject),
                [(arm[0], [lower_stmt(bs) for bs in arm[1]]) for arm in arms],
            )
        case PSWhile(cond, variants, body):
            return LSWhile(
                lower_expr(cond),
                [lower_expr(measure) for measure in variants],
                [lower_stmt(bs) for bs in body],
            )
        case PSReturn(val):
            return LSReturn(lower_expr(val))


def lower_stmts(stmts: list[PyStmt]) -> list[LeanStmt]:
    """Lower a statement block element-wise."""
    return [lower_stmt(s) for s in stmts]


def transpile_func(f: PyFunc) -> LeanFunc:
    """Lower a pure total `PyFunc` into a `LeanFunc`."""
    return LeanFunc(
        f.name,
        [LeanParam(p.name, lower_type(p.ty)) for p in f.params],
        lower_type(f.ret_ty),
        lower_stmts(f.body),
        [lower_expr(measure) for measure in f.variants],
        f.emitted_name,
        f.doc,
    )


def lower_data_decl(data: PyDataDecl) -> LeanDataDecl:
    return LeanDataDecl(
        data.name,
        data.is_sum,
        data.derives_decidable_eq,
        [LeanCtorDecl(c.name, [LeanParam(p.name, lower_type(p.ty)) for p in c.fields]) for c in data.constructors],
        data.doc,
    )


def lower_logic_rule(rule: PyLogicRule) -> LeanLogicRule:
    return LeanLogicRule(
        rule.name,
        [LeanParam(p.name, lower_type(p.ty)) for p in rule.params],
        rule.premises,
        rule.conclusion,
    )


def lower_logic_decl(decl: PyLogicDecl) -> LeanLogicDecl:
    return LeanLogicDecl(
        decl.name,
        decl.before_func,
        decl.kind,
        [LeanParam(p.name, lower_type(p.ty)) for p in decl.params],
        lower_type(decl.ret_ty),
        decl.body,
        [lower_logic_rule(rule) for rule in decl.rules],
        decl.doc,
    )


def transpile_module(m: PyModule) -> LeanModule:
    """Lower an entire pure total `PyModule` into a `LeanModule`."""
    return LeanModule(
        m.name,
        [transpile_func(f) for f in m.funcs],
        [lower_data_decl(decl) for decl in m.data],
        [lower_logic_decl(ld) for ld in m.logic],
        m.doc,
    )
