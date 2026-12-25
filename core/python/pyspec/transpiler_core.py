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


@dataclass(frozen=True)
class PrimAll:
    """`all(flags)`"""


@dataclass(frozen=True)
class PrimAny:
    """`any(flags)`"""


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
    | PrimAll
    | PrimAny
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


# ============================================================================
# PyForm: contract formulas as written in Python, with names and `+` resolved
# ============================================================================


@dataclass(frozen=True)
class FName:
    name: str


@dataclass(frozen=True)
class FInt:
    value: int


@dataclass(frozen=True)
class FBool:
    value: bool


@dataclass(frozen=True)
class FStr:
    value: str


@dataclass(frozen=True)
class FNone:
    pass


@dataclass(frozen=True)
class FSome:
    """A value that is not `None`, where Lean expects an `Option`."""

    item: PyForm


@dataclass(frozen=True)
class FField:
    base: PyForm
    attr: str


@dataclass(frozen=True)
class FList:
    items: list[PyForm]


@dataclass(frozen=True)
class FTuple:
    items: list[PyForm]


@dataclass(frozen=True)
class FTupleGet:
    """`base[index]` on a tuple with `arity` elements."""

    base: PyForm
    index: int
    arity: int


@dataclass(frozen=True)
class FCompare:
    """One comparison; `op` is `eq`, `ne`, `lt`, `le`, `gt`, `ge`, `mem` or `not_mem`."""

    op: str
    left: PyForm
    right: PyForm


@dataclass(frozen=True)
class FAnd:
    items: list[PyForm]


@dataclass(frozen=True)
class FOr:
    items: list[PyForm]


@dataclass(frozen=True)
class FNot:
    item: PyForm


@dataclass(frozen=True)
class FImplies:
    left: PyForm
    right: PyForm


@dataclass(frozen=True)
class FIff:
    left: PyForm
    right: PyForm


@dataclass(frozen=True)
class FIf:
    test: PyForm
    yes: PyForm
    no: PyForm


@dataclass(frozen=True)
class FTotal:
    """A built-in total function: an operator such as `add` or `concat` (both `+`), `len`, `get_opt`, ..."""

    name: str
    args: list[PyForm]


@dataclass(frozen=True)
class FCall:
    """A call; `result` is `bool`, `prop` (a `SpecCore` predicate) or `value`."""

    name: str
    args: list[PyForm]
    result: str


@dataclass(frozen=True)
class FRange:
    """`all(body for var in range(lo, hi) if guards)`, or `any(...)`."""

    every: bool
    var: str
    lo: PyForm
    hi: PyForm
    guards: list[PyForm]
    body: PyForm


@dataclass(frozen=True)
class FEach:
    """`all(body for var in items if guards)`, or `any(...)`."""

    every: bool
    var: str
    items: PyForm
    guards: list[PyForm]
    body: PyForm


@dataclass(frozen=True)
class FComp:
    """`[body for var in items if guards]`; `typed` tells whether the type of `var` is known."""

    var: PyParam
    typed: bool
    items: PyForm
    guards: list[PyForm]
    body: PyForm


@dataclass(frozen=True)
class FSpan:
    """`forall_in_range(items, lo, hi, lambda var: body)`; `name` may also be `exists_in_range` or `count_p`.

    `typed` tells whether the type of `var` is printed."""

    name: str
    items: PyForm
    lo: PyForm
    hi: PyForm
    var: PyParam
    typed: bool
    body: PyForm


@dataclass(frozen=True)
class FQuant:
    """`forall(types, lambda params: body)`, or `exists(...)`."""

    every: bool
    params: list[PyParam]
    body: PyForm


@dataclass(frozen=True)
class FMatch:
    subject: PyForm
    arms: list[PyForm]


@dataclass(frozen=True)
class FArm:
    pattern: PyPattern
    body: PyForm


PyForm: TypeAlias = (
    FName
    | FInt
    | FBool
    | FStr
    | FNone
    | FSome
    | FField
    | FList
    | FTuple
    | FTupleGet
    | FCompare
    | FAnd
    | FOr
    | FNot
    | FImplies
    | FIff
    | FIf
    | FTotal
    | FCall
    | FRange
    | FEach
    | FComp
    | FSpan
    | FQuant
    | FMatch
    | FArm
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
    premises: list[PyForm]
    conclusion: PyForm


@dataclass(frozen=True)
class PyLogicDecl:
    name: str
    before_func: int
    kind: str
    params: list[PyParam]
    ret_ty: PyType
    body: PyForm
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


def is_prop_type(t: PyType) -> bool:
    match t:
        case PTProp():
            return True
        case _:
            return False


def is_prop_form(f: PyForm) -> bool:
    """Whether `f` becomes a Lean `Prop` although Python sees a `bool`."""
    match f:
        case (
            FCompare(_, _, _)
            | FAnd(_)
            | FOr(_)
            | FImplies(_, _)
            | FIff(_, _)
            | FRange(_, _, _, _, _, _)
            | FEach(_, _, _, _, _)
            | FQuant(_, _, _)
            | FMatch(_, _)
            | FArm(_, _)
        ):
            return True
        case FIf(_, yes, no):
            return is_prop_form(yes) or is_prop_form(no)
        case _:
            return False


def lower_total(name: str, args: list[LogicExpr]) -> LogicExpr:
    """Lower a call to a built-in total function."""
    if name == "abs":
        return LogicOp("int_cast", [LogicCall("Int.natAbs", args)])
    if name == "fdiv":
        return LogicCall("Int.fdiv", args)
    if name == "fmod":
        return LogicCall("Int.fmod", args)
    if name == "to_nat":
        return LogicCall("Int.toNat", args)
    if name == "str_len":
        return LogicOp("int_cast", [LogicCall("String.length", args)])
    if name == "str":
        return LogicCall("toString", args)
    if name == "min" or name == "max":
        return LogicCall(name, args)
    if name == "add" or name == "sub" or name == "mul" or name == "neg" or name == "concat":
        return LogicOp(name, args)
    if name == "len" or name == "index" or name == "get_opt" or name == "get_or" or name == "slice_list":
        return LogicOp(name, args)
    if name == "safe_div" or name == "safe_mod" or name == "int_cast" or name == "option_int":
        return LogicOp(name, args)
    if name == "range":
        return LogicOp(name, args)
    return LogicCall(name, args)


def lower_call(name: str, args: list[LogicExpr], result: str, prop: bool) -> LogicExpr:
    if result == "bool" and prop:
        return LogicOp("eq", [LogicCall(name, args), LogicBool(True, False)])
    if result == "prop" and not prop:
        return LogicCall("decide", [LogicCall(name, args)])
    return LogicCall(name, args)


def lower_span(name: str, items: LogicExpr, lo: LogicExpr, hi: LogicExpr, fn: LogicExpr, prop: bool) -> LogicExpr:
    start = LogicCall("Int.toNat", [lo])
    stop = LogicCall("Int.toNat", [hi])
    if name == "count_p":
        return LogicOp("int_cast", [LogicCall("SpecCore.CountP", [fn, items, start, stop])])
    if name == "exists_in_range":
        return lower_call("SpecCore.ExistsInRange", [items, start, stop, fn], "prop", prop)
    return lower_call("SpecCore.ForallInRange", [items, start, stop, fn], "prop", prop)


def lower_region(every: bool, bounds: list[LogicExpr], guards: list[LogicExpr], body: LogicExpr) -> LogicExpr:
    """`bounds -> guards -> body` below a universal quantifier, a conjunction below an existential one."""
    connect = "implies" if every else "and"
    return LogicOp(connect, bounds + [LogicOp(connect, guards + [body])])


def lower_comp(var: PyParam, typed: bool, items: LogicExpr, guards: list[LogicExpr], body: LogicExpr) -> LogicExpr:
    """`body` for every `var` in `items` that satisfies all `guards`."""
    element = LogicBind("lambda", [var], typed, body)
    if len(guards) > 0:
        keep = LogicBind("lambda", [var], typed, LogicCall("decide", [LogicOp("and", guards)]))
        return LogicCall("Array.map", [element, LogicCall("Array.filter", [keep, items])])
    return LogicCall("Array.map", [element, items])


def lower_form(f: PyForm, prop: bool) -> LogicExpr:
    """Lower a contract formula; `prop` tells whether Lean expects a `Prop` here."""
    match f:
        case FName(name):
            return LogicName(name)
        case FInt(v):
            return LogicInt(v)
        case FBool(b):
            return LogicBool(b, prop)
        case FStr(s):
            return LogicStr(s)
        case FNone():
            return LogicOp("none", [])
        case FSome(item):
            return LogicOp(
                "some",
                [LogicCall("decide", [lower_form(item, False)]) if is_prop_form(item) else lower_form(item, False)],
            )
        case FField(base, attr):
            return LogicOp("field", [lower_form(base, False), LogicName(attr)])
        case FList(items):
            return LogicOp(
                "array",
                [
                    LogicCall("decide", [lower_form(item, False)])
                    if is_prop_form(item)
                    else lower_form(item, False)
                    for item in items
                ],
            )
        case FTuple(items):
            return LogicOp(
                "tuple",
                [
                    LogicCall("decide", [lower_form(item, False)])
                    if is_prop_form(item)
                    else lower_form(item, False)
                    for item in items
                ],
            )
        case FTupleGet(base, index, arity):
            return LogicOp("tuple_get", [lower_form(base, False), LogicInt(index), LogicInt(arity)])
        case FCompare(op, left, right):
            if (op == "mem" or op == "not_mem") and is_prop_form(left):
                return LogicOp(op, [LogicCall("decide", [lower_form(left, False)]), lower_form(right, False)])
            return LogicOp(op, [lower_form(left, False), lower_form(right, False)])
        case FAnd(items):
            return LogicOp("and", [lower_form(item, True) for item in items])
        case FOr(items):
            return LogicOp("or", [lower_form(item, True) for item in items])
        case FNot(item):
            return LogicOp("not" if prop else "bool_not", [lower_form(item, prop)])
        case FImplies(left, right):
            return LogicOp("implies", [lower_form(left, True), lower_form(right, True)])
        case FIff(left, right):
            return LogicOp("iff", [lower_form(left, True), lower_form(right, True)])
        case FIf(test, yes, no):
            return LogicOp("if", [lower_form(test, True), lower_form(yes, prop), lower_form(no, prop)])
        case FTotal(name, args):
            return lower_total(name, [lower_form(arg, False) for arg in args])
        case FCall(name, args, result):
            return lower_call(name, [lower_form(arg, False) for arg in args], result, prop)
        case FRange(every, var, lo, hi, guards, body):
            return LogicBind(
                "forall" if every else "exists",
                [PyParam(var, PTInt())],
                True,
                lower_region(
                    every,
                    [
                        LogicOp("le", [lower_form(lo, False), LogicName(var)]),
                        LogicOp("lt", [LogicName(var), lower_form(hi, False)]),
                    ],
                    [lower_form(guard, True) for guard in guards],
                    lower_form(body, True),
                ),
            )
        case FEach(every, var, items, guards, body):
            return LogicBind(
                "forall" if every else "exists",
                [PyParam(var, PTInt())],
                False,
                lower_region(
                    every,
                    [LogicOp("mem", [LogicName(var), lower_form(items, False)])],
                    [lower_form(guard, True) for guard in guards],
                    lower_form(body, True),
                ),
            )
        case FComp(var, typed, items, guards, body):
            return lower_comp(
                var,
                typed,
                lower_form(items, False),
                [lower_form(guard, True) for guard in guards],
                LogicCall("decide", [lower_form(body, False)]) if is_prop_form(body) else lower_form(body, False),
            )
        case FSpan(name, items, lo, hi, var, typed, body):
            return lower_span(
                name,
                lower_form(items, False),
                lower_form(lo, False),
                lower_form(hi, False),
                LogicBind("lambda", [var], typed, lower_form(body, name != "count_p")),
                prop,
            )
        case FQuant(every, params, body):
            return LogicBind("forall" if every else "exists", params, True, lower_form(body, True))
        case FMatch(subject, arms):
            return LogicMatch(lower_form(subject, False), [lower_form(arm, prop) for arm in arms])
        case FArm(pattern, body):
            return LogicArm(pattern, lower_form(body, prop))


def lower_logic_rule(rule: PyLogicRule) -> LeanLogicRule:
    return LeanLogicRule(
        rule.name,
        [LeanParam(p.name, lower_type(p.ty)) for p in rule.params],
        [lower_form(premise, True) for premise in rule.premises],
        lower_form(rule.conclusion, True),
    )


def lower_logic_decl(decl: PyLogicDecl) -> LeanLogicDecl:
    return LeanLogicDecl(
        decl.name,
        decl.before_func,
        decl.kind,
        [LeanParam(p.name, lower_type(p.ty)) for p in decl.params],
        lower_type(decl.ret_ty),
        lower_form(decl.body, is_prop_type(decl.ret_ty)),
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
