"""Self-hosted verified transpiler core (`PyIR -> LeanIR`) written inside the strict `pyspec` subset.

This module is simultaneously:
1. Executable Python used by the `py2lean` pipeline (`ast_lower -> transpiler_core -> lean_printer`),
2. Accepted by `pyspec.checker` (Stage 1 `ty` + Stage 2 AST single-ownership/soundness checker), and
3. Self-transpiled by `py2lean` into `lean/GeneratedSpecs/TranspilerCore.lean`, where Lean 4
   mechanically proves import-boundary soundness, floored-division soundness, and big-step
   semantic preservation directly on the generated Lean definitions.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TypeAlias

# ============================================================================
# PyIR: Frozen algebraic data types representing the strict Python subset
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
class OpFloorDiv:
    """Python floored integer division `//`."""


@dataclass(frozen=True)
class OpMod:
    """Python floored integer modulo `%`."""


@dataclass(frozen=True)
class OpAnd:
    """Boolean conjunction `and`."""


@dataclass(frozen=True)
class OpOr:
    """Boolean disjunction `or`."""


PyBinOp: TypeAlias = OpAdd | OpSub | OpMul | OpFloorDiv | OpMod | OpAnd | OpOr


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


@dataclass(frozen=True)
class ErrIndex:
    """Python `IndexError`."""


@dataclass(frozen=True)
class ErrZeroDiv:
    """Python `ZeroDivisionError`."""


@dataclass(frozen=True)
class ErrValue:
    """Python `ValueError`."""


@dataclass(frozen=True)
class ErrKey:
    """Python `KeyError`."""


PyErrKind: TypeAlias = ErrIndex | ErrZeroDiv | ErrValue | ErrKey


# Pure operations whose Python and Lean evaluation agree on their arguments.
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


PurePrimitive: TypeAlias = (
    PrimTuple | PrimTupleGet | PrimCtor | PrimField | PrimConcat | PrimStrInt
    | PrimStrBool | PrimSome | PrimUnit | PrimLiteralIndex
    | PrimToNat | PrimOptionToInt | PrimDecide | PrimProvenIndex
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
    """Binary operation expression."""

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
class PEGet:
    """Checked Python indexing `arr[index]` (supports negative indices)."""

    arr: PyExpr
    index: PyExpr


@dataclass(frozen=True)
class PESlice:
    """Python slice `arr[lo:hi]` with optional bounds."""

    arr: PyExpr
    has_lo: bool
    lo: PyExpr
    has_hi: bool
    hi: PyExpr


@dataclass(frozen=True)
class PELen:
    """`len(arr)` expression."""

    arr: PyExpr


@dataclass(frozen=True)
class PEList:
    """List literal `[e1, ..., ek]`."""

    elems: list[PyExpr]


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
    | PEGet
    | PESlice
    | PELen
    | PEList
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
    """Local variable binding or update `name = val`."""

    name: str
    val: PyExpr


@dataclass(frozen=True)
class PSSet:
    """Checked list element update `arr[index] = val`."""

    arr: str
    index: PyExpr
    val: PyExpr


@dataclass(frozen=True)
class PSAppend:
    """List append `arr.append(val)`."""

    arr: str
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
    cond: PyExpr
    measure: PyExpr
    body: list[PyStmt]


@dataclass(frozen=True)
class PSReturn:
    """Function return statement."""

    val: PyExpr


@dataclass(frozen=True)
class PSRaise:
    """Explicit exception raise."""

    err: PyErrKind


PyStmt: TypeAlias = PSLet | PSSet | PSAppend | PSIf | PSForRange | PSForElem | PSMatch | PSWhile | PSReturn | PSRaise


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
    LogicName | LogicInt | LogicBool | LogicStr | LogicCall | LogicOp
    | LogicBind | LogicMatch | LogicArm
)


@dataclass(frozen=True)
class PyFunc:
    """Single function in `PyIR`."""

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
# LeanIR: Frozen algebraic data types representing lowered Lean 4.36.0 code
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
class LTExcept:
    """Lean `Except PyError elem`."""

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


LeanType: TypeAlias = LTInt | LTBool | LTStr | LTUnit | LTArray | LTOption | LTExcept | LTNamed | LTPair | LTProp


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
    """Pure Lean binary operation (`+`, `-`, `*`, `&&`, `||`; never `//` or `%`)."""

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
class LEPySlice:
    """Lowered `PyCompat.pySlice` call."""

    arr: LeanExpr
    has_lo: bool
    lo: LeanExpr
    has_hi: bool
    hi: LeanExpr


@dataclass(frozen=True)
class LESizeInt:
    """Lowered `(arr.size : Int)`."""

    arr: LeanExpr


@dataclass(frozen=True)
class LEArray:
    """Lean array literal `#[...]`."""

    elems: list[LeanExpr]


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
    | LEPySlice
    | LESizeInt
    | LEArray
    | LECall
    | LEApply
    | LEAscribe
)


@dataclass(frozen=True)
class MOPyDiv:
    """`PyCompat.pyDiv left right`."""

    left: LeanExpr
    right: LeanExpr


@dataclass(frozen=True)
class MOPyMod:
    """`PyCompat.pyMod left right`."""

    left: LeanExpr
    right: LeanExpr


@dataclass(frozen=True)
class MOPyGet:
    """`PyCompat.pyGet arr index`."""

    arr: LeanExpr
    index: LeanExpr


@dataclass(frozen=True)
class MOPySet:
    """`PyCompat.pySet arr index val`."""

    arr: str
    index: LeanExpr
    val: LeanExpr


LeanMonadicOp: TypeAlias = MOPyDiv | MOPyMod | MOPyGet | MOPySet


@dataclass(frozen=True)
class LSBind:
    """Monadic `Except PyError` bind `let target ← op`."""

    target: str
    op: LeanMonadicOp


@dataclass(frozen=True)
class LSAssign:
    """Mutable binding/update `name := val`."""

    name: str
    val: LeanExpr


@dataclass(frozen=True)
class LSPush:
    """In-place array push `arr := arr.push val`."""

    arr: str
    val: LeanExpr


@dataclass(frozen=True)
class LSIf:
    """Conditional statement."""

    cond: LeanExpr
    then_body: list[LeanStmt]
    else_body: list[LeanStmt]


@dataclass(frozen=True)
class LSBool:
    """Bind the result of a short-circuiting Boolean operation."""

    target: str
    skip_value: bool
    left: LeanExpr
    right_stmts: list[LeanStmt]
    right: LeanExpr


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
    check_stmts: list[LeanStmt]
    cond: LeanExpr
    measure_stmts: list[LeanStmt]
    measure: LeanExpr
    body: list[LeanStmt]


@dataclass(frozen=True)
class LSReturn:
    """Monadic `return val`."""

    val: LeanExpr


@dataclass(frozen=True)
class LSThrow:
    """`throw PyError.*`."""

    err: PyErrKind


LeanStmt: TypeAlias = LSBind | LSAssign | LSPush | LSIf | LSBool | LSForRange | LSForElem | LSMatch | LSWhile | LSReturn | LSThrow


@dataclass(frozen=True)
class LeanParam:
    """Typed Lean function parameter."""

    name: str
    ty: LeanType


@dataclass(frozen=True)
class LeanFunc:
    """Lowered Lean function definition."""

    name: str
    params: list[LeanParam]
    ret_ty: LeanType
    is_fallible: bool
    body: list[LeanStmt]
    variants: list[tuple[list[LeanStmt], LeanExpr]] = field(default_factory=list)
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
    """Lowered Lean 4 module."""

    name: str
    imports_pycompat: bool
    funcs: list[LeanFunc]
    data: list[LeanDataDecl] = field(default_factory=list)
    logic: list[LeanLogicDecl] = field(default_factory=list)
    doc: str = ""


# ============================================================================
# Pass 1: Effect & PyCompat Boundary Analysis
# ============================================================================


def binop_is_fallible(op: PyBinOp) -> bool:
    """True iff `op` can raise a Python exception (`//` or `%`)."""
    match op:
        case OpFloorDiv() | OpMod():
            return True
        case _:
            return False


def expr_is_fallible(e: PyExpr) -> bool:
    """True iff evaluating `e` can raise `PyError` (requires `Except PyError`)."""
    match e:
        case PEInt(_) | PEBool(_) | PEStr(_) | PENone() | PEVar(_):
            return False
        case PEBinOp(op, left, right):
            return binop_is_fallible(op) or expr_is_fallible(left) or expr_is_fallible(right)
        case PEUnOp(_, operand):
            return expr_is_fallible(operand)
        case PECmp(_, left, right):
            return expr_is_fallible(left) or expr_is_fallible(right)
        case PEGet(_, _):
            return True
        case PESlice(arr, has_lo, lo, has_hi, hi):
            res: bool = expr_is_fallible(arr)
            if has_lo:
                res = res or expr_is_fallible(lo)
            if has_hi:
                res = res or expr_is_fallible(hi)
            return res
        case PELen(arr):
            return expr_is_fallible(arr)
        case PEAscribe(value, _):
            return expr_is_fallible(value)
        case PEList(elems) | PECall(_, elems) | PEApply(_, elems):
            found: bool = False
            for elem in elems:
                if expr_is_fallible(elem):
                    found = True
            return found


def expr_uses_pycompat(e: PyExpr) -> bool:
    """True iff lowering `e` references any `PyCompat` helper (`pyDiv`/`pyMod`/`pyGet`/`pySlice`)."""
    match e:
        case PEInt(_) | PEBool(_) | PEStr(_) | PENone() | PEVar(_):
            return False
        case PEBinOp(op, left, right):
            return binop_is_fallible(op) or expr_uses_pycompat(left) or expr_uses_pycompat(right)
        case PEUnOp(_, operand):
            return expr_uses_pycompat(operand)
        case PECmp(_, left, right):
            return expr_uses_pycompat(left) or expr_uses_pycompat(right)
        case PEGet(_, _):
            return True
        case PESlice(_, _, _, _, _):
            return True
        case PELen(arr):
            return expr_uses_pycompat(arr)
        case PEAscribe(value, _):
            return expr_uses_pycompat(value)
        case PEList(elems) | PECall(_, elems) | PEApply(_, elems):
            found: bool = False
            for elem in elems:
                if expr_uses_pycompat(elem):
                    found = True
            return found


def stmt_is_fallible(s: PyStmt) -> bool:
    """True iff executing `s` can raise `PyError`."""
    match s:
        case PSLet(_, val):
            return expr_is_fallible(val)
        case PSSet(_, _, _):
            return True
        case PSAppend(_, val):
            return expr_is_fallible(val)
        case PSIf(cond, then_body, else_body):
            res: bool = expr_is_fallible(cond)
            for ts in then_body:
                if stmt_is_fallible(ts):
                    res = True
            for es in else_body:
                if stmt_is_fallible(es):
                    res = True
            return res
        case PSForRange(_, lo, hi, body):
            res_loop: bool = expr_is_fallible(lo) or expr_is_fallible(hi)
            for bs in body:
                if stmt_is_fallible(bs):
                    res_loop = True
            return res_loop
        case PSForElem(_, items, body):
            res_elems: bool = expr_is_fallible(items)
            for child in body:
                if stmt_is_fallible(child):
                    res_elems = True
            return res_elems
        case PSMatch(subject, arms):
            res_match: bool = expr_is_fallible(subject)
            for arm in arms:
                _, body = arm
                for child in body:
                    if stmt_is_fallible(child):
                        res_match = True
            return res_match
        case PSWhile(cond, measure, body):
            res_while: bool = expr_is_fallible(cond) or expr_is_fallible(measure)
            for child in body:
                if stmt_is_fallible(child):
                    res_while = True
            return res_while
        case PSReturn(val):
            return expr_is_fallible(val)
        case PSRaise(_):
            return True


def stmt_uses_pycompat(s: PyStmt) -> bool:
    """True iff lowering `s` requires `import PyCompat`."""
    match s:
        case PSLet(_, val):
            return expr_uses_pycompat(val)
        case PSSet(_, _, _):
            return True
        case PSAppend(_, val):
            return expr_uses_pycompat(val)
        case PSIf(cond, then_body, else_body):
            res: bool = expr_uses_pycompat(cond)
            for ts in then_body:
                if stmt_uses_pycompat(ts):
                    res = True
            for es in else_body:
                if stmt_uses_pycompat(es):
                    res = True
            return res
        case PSForRange(_, lo, hi, body):
            res_loop: bool = expr_uses_pycompat(lo) or expr_uses_pycompat(hi)
            for bs in body:
                if stmt_uses_pycompat(bs):
                    res_loop = True
            return res_loop
        case PSForElem(_, items, body):
            res_elems: bool = expr_uses_pycompat(items)
            for child in body:
                if stmt_uses_pycompat(child):
                    res_elems = True
            return res_elems
        case PSMatch(subject, arms):
            res_match: bool = expr_uses_pycompat(subject)
            for arm in arms:
                _, body = arm
                for child in body:
                    if stmt_uses_pycompat(child):
                        res_match = True
            return res_match
        case PSWhile(cond, measure, body):
            res_while: bool = expr_uses_pycompat(cond) or expr_uses_pycompat(measure)
            for child in body:
                if stmt_uses_pycompat(child):
                    res_while = True
            return res_while
        case PSReturn(val):
            return expr_uses_pycompat(val)
        case PSRaise(_):
            return True


def func_is_fallible(f: PyFunc) -> bool:
    """True iff any statement in `f` can raise `PyError`."""
    res: bool = False
    for measure in f.variants:
        if expr_is_fallible(measure):
            res = True
    for s in f.body:
        if stmt_is_fallible(s):
            res = True
    return res


def func_uses_pycompat(f: PyFunc) -> bool:
    """True iff lowering `f` requires `PyCompat`."""
    res: bool = False
    for measure in f.variants:
        if expr_uses_pycompat(measure):
            res = True
    for s in f.body:
        if stmt_uses_pycompat(s):
            res = True
    return res


def logic_uses_pycompat(expr: LogicExpr) -> bool:
    match expr:
        case LogicName(_) | LogicInt(_) | LogicBool(_, _) | LogicStr(_):
            return False
        case LogicBind(_, _, _, body) | LogicArm(_, body):
            return logic_uses_pycompat(body)
        case LogicCall(_, args):
            for arg in args:
                if logic_uses_pycompat(arg):
                    return True
            return False
        case LogicOp(kind, args):
            if kind == "slice":
                return True
            for arg in args:
                if logic_uses_pycompat(arg):
                    return True
            return False
        case LogicMatch(subj, arms):
            if logic_uses_pycompat(subj):
                return True
            for arm in arms:
                if logic_uses_pycompat(arm):
                    return True
            return False


def logic_decl_uses_pycompat(decl: PyLogicDecl) -> bool:
    res: bool = logic_uses_pycompat(decl.body)
    for rule in decl.rules:
        res = res or logic_uses_pycompat(rule.conclusion)
        for premise in rule.premises:
            if logic_uses_pycompat(premise):
                res = True
    return res


def module_uses_pycompat(m: PyModule) -> bool:
    """True iff any function in `m` requires `PyCompat`."""
    res: bool = False
    for decl in m.logic:
        if logic_decl_uses_pycompat(decl):
            res = True
    for f in m.funcs:
        if func_uses_pycompat(f):
            res = True
    return res


# ============================================================================
# Pass 2: Type, Expression (ANF Monadic Lifting), Statement & Module Lowering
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


def tmp_name(idx: int) -> str:
    """Deterministic temporary variable name `_t<idx>` for lifted monadic binds."""
    return "_t" + str(idx)



def lower_bool_binop(
    op: PyBinOp,
    skip_value: bool,
    next_tmp: int,
    left_stmts: list[LeanStmt],
    left: LeanExpr,
    right_stmts: list[LeanStmt],
    right: LeanExpr,
) -> tuple[int, list[LeanStmt], LeanExpr]:
    """Evaluate the right operand's binds only if the left operand requires it."""
    if len(right_stmts) == 0:
        return (next_tmp, left_stmts.copy(), LEBinOp(op, left, right))
    target: str = tmp_name(next_tmp)
    out: list[LeanStmt] = []
    out.extend(left_stmts)
    out.append(LSBool(target, skip_value, left, right_stmts, right))
    return (next_tmp + 1, out, LEVar(target))


def lower_expr(e: PyExpr, next_tmp: int) -> tuple[int, list[LeanStmt], LeanExpr]:
    """Lower `PyExpr` left-to-right into `(next_tmp', lifted_stmts, pure_lean_expr)`.

    Every `OpFloorDiv`, `OpMod`, and `PEGet` is lifted into an `LSBind` executing
    `pyDiv`, `pyMod`, or `pyGet` in strict left-to-right Python evaluation order.
    """
    match e:
        case PEInt(v):
            empty0: list[LeanStmt] = []
            return (next_tmp, empty0, LEInt(v))
        case PEBool(b):
            empty1: list[LeanStmt] = []
            return (next_tmp, empty1, LEBool(b))
        case PEStr(s):
            empty2: list[LeanStmt] = []
            return (next_tmp, empty2, LEStr(s))
        case PENone():
            empty3: list[LeanStmt] = []
            return (next_tmp, empty3, LENone())
        case PEVar(name):
            empty4: list[LeanStmt] = []
            return (next_tmp, empty4, LEVar(name))
        case PEBinOp(op, left, right):
            nt1, stmts1, l_expr = lower_expr(left, next_tmp)
            nt2, stmts2, r_expr = lower_expr(right, nt1)
            stmts: list[LeanStmt] = []
            stmts.extend(stmts1)
            match op:
                case OpAnd():
                    return lower_bool_binop(op, False, nt2, stmts1, l_expr, stmts2, r_expr)
                case OpOr():
                    return lower_bool_binop(op, True, nt2, stmts1, l_expr, stmts2, r_expr)
                case OpFloorDiv():
                    stmts.extend(stmts2)
                    tname: str = tmp_name(nt2)
                    stmts.append(LSBind(tname, MOPyDiv(l_expr, r_expr)))
                    return (nt2 + 1, stmts, LEVar(tname))
                case OpMod():
                    stmts.extend(stmts2)
                    tname_m: str = tmp_name(nt2)
                    stmts.append(LSBind(tname_m, MOPyMod(l_expr, r_expr)))
                    return (nt2 + 1, stmts, LEVar(tname_m))
                case _:
                    stmts.extend(stmts2)
                    return (nt2, stmts, LEBinOp(op, l_expr, r_expr))
        case PEUnOp(op, operand):
            nt1, stmts1, o_expr = lower_expr(operand, next_tmp)
            return (nt1, stmts1, LEUnOp(op, o_expr))
        case PECmp(op, left, right):
            nt1, stmts1, l_expr = lower_expr(left, next_tmp)
            nt2, stmts2, r_expr = lower_expr(right, nt1)
            stmts_c: list[LeanStmt] = []
            stmts_c.extend(stmts1)
            stmts_c.extend(stmts2)
            return (nt2, stmts_c, LECmp(op, l_expr, r_expr))
        case PEGet(arr, index):
            nt1, stmts1, a_expr = lower_expr(arr, next_tmp)
            nt2, stmts2, i_expr = lower_expr(index, nt1)
            stmts_g: list[LeanStmt] = []
            stmts_g.extend(stmts1)
            stmts_g.extend(stmts2)
            tname_g: str = tmp_name(nt2)
            stmts_g.append(LSBind(tname_g, MOPyGet(a_expr, i_expr)))
            return (nt2 + 1, stmts_g, LEVar(tname_g))
        case PESlice(arr, has_lo, lo, has_hi, hi):
            nt1, stmts1, a_expr = lower_expr(arr, next_tmp)
            cur_nt: int = nt1
            stmts_s: list[LeanStmt] = []
            stmts_s.extend(stmts1)
            lo_expr: LeanExpr = LEInt(0)
            if has_lo:
                nt2, stmts2, lo_l = lower_expr(lo, cur_nt)
                cur_nt = nt2
                stmts_s.extend(stmts2)
                lo_expr = lo_l
            hi_expr: LeanExpr = LEInt(0)
            if has_hi:
                nt3, stmts3, hi_l = lower_expr(hi, cur_nt)
                cur_nt = nt3
                stmts_s.extend(stmts3)
                hi_expr = hi_l
            return (cur_nt, stmts_s, LEPySlice(a_expr, has_lo, lo_expr, has_hi, hi_expr))
        case PELen(arr):
            nt1, stmts1, a_expr = lower_expr(arr, next_tmp)
            return (nt1, stmts1, LESizeInt(a_expr))
        case PEList(elems):
            cur_nt_l: int = next_tmp
            stmts_l: list[LeanStmt] = []
            out_elems: list[LeanExpr] = []
            for elem in elems:
                nt_e, st_e, e_l = lower_expr(elem, cur_nt_l)
                cur_nt_l = nt_e
                stmts_l.extend(st_e)
                out_elems.append(e_l)
            return (cur_nt_l, stmts_l, LEArray(out_elems))
        case PECall(fn, args):
            cur_nt_k: int = next_tmp
            stmts_k: list[LeanStmt] = []
            out_args: list[LeanExpr] = []
            for arg in args:
                nt_a, st_a, a_l = lower_expr(arg, cur_nt_k)
                cur_nt_k = nt_a
                stmts_k.extend(st_a)
                out_args.append(a_l)
            return (cur_nt_k, stmts_k, LECall(fn, out_args))

        case PEAscribe(value, ty):
            nt_t, st_t, v_l = lower_expr(value, next_tmp)
            return (nt_t, st_t, LEAscribe(v_l, lower_type(ty)))
        case PEApply(op, args):
            cur_nt_p: int = next_tmp
            stmts_p: list[LeanStmt] = []
            out_args_p: list[LeanExpr] = []
            for arg in args:
                nt_a, st_a, a_l = lower_expr(arg, cur_nt_p)
                cur_nt_p = nt_a
                stmts_p.extend(st_a)
                out_args_p.append(a_l)
            return (cur_nt_p, stmts_p, LEApply(op, out_args_p))


def lower_stmt(s: PyStmt, next_tmp: int) -> tuple[int, list[LeanStmt]]:
    """Lower a single `PyStmt` into a sequence of `LeanStmt`s."""
    match s:
        case PSLet(name, val):
            nt1, stmts1, v_expr = lower_expr(val, next_tmp)
            out: list[LeanStmt] = []
            out.extend(stmts1)
            out.append(LSAssign(name, v_expr))
            return (nt1, out)
        case PSSet(arr, index, val):
            # CPython evaluates RHS `val` before subscript `index` in `arr[index] = val`.
            nt1, stmts1, v_expr = lower_expr(val, next_tmp)
            nt2, stmts2, i_expr = lower_expr(index, nt1)
            out_s: list[LeanStmt] = []
            out_s.extend(stmts1)
            out_s.extend(stmts2)
            out_s.append(LSBind(arr, MOPySet(arr, i_expr, v_expr)))
            return (nt2, out_s)
        case PSAppend(arr, val):
            nt1, stmts1, v_expr = lower_expr(val, next_tmp)
            out_a: list[LeanStmt] = []
            out_a.extend(stmts1)
            out_a.append(LSPush(arr, v_expr))
            return (nt1, out_a)
        case PSIf(cond, then_body, else_body):
            nt1, stmts1, c_expr = lower_expr(cond, next_tmp)
            cur_nt_t: int = nt1
            then_l: list[LeanStmt] = []
            for ts in then_body:
                nt_t, st_t = lower_stmt(ts, cur_nt_t)
                cur_nt_t = nt_t
                then_l.extend(st_t)
            cur_nt_e: int = cur_nt_t
            else_l: list[LeanStmt] = []
            for es in else_body:
                nt_e, st_e = lower_stmt(es, cur_nt_e)
                cur_nt_e = nt_e
                else_l.extend(st_e)
            out_i: list[LeanStmt] = []
            out_i.extend(stmts1)
            out_i.append(LSIf(c_expr, then_l, else_l))
            return (cur_nt_e, out_i)
        case PSForRange(var, lo, hi, body):
            nt1, stmts1, lo_expr = lower_expr(lo, next_tmp)
            nt2, stmts2, hi_expr = lower_expr(hi, nt1)
            cur_nt_b: int = nt2
            body_l: list[LeanStmt] = []
            for bs in body:
                nt_b, st_b = lower_stmt(bs, cur_nt_b)
                cur_nt_b = nt_b
                body_l.extend(st_b)
            out_f: list[LeanStmt] = []
            out_f.extend(stmts1)
            out_f.extend(stmts2)
            out_f.append(LSForRange(var, lo_expr, hi_expr, body_l))
            return (cur_nt_b, out_f)
        case PSForElem(var, items, body):
            cur_nt_elems, st_elems, items_l = lower_expr(items, next_tmp)
            body_elems: list[LeanStmt] = []
            for bs in body:
                nt_b, st_b = lower_stmt(bs, cur_nt_elems)
                cur_nt_elems = nt_b
                body_elems.extend(st_b)
            out_elems: list[LeanStmt] = []
            out_elems.extend(st_elems)
            out_elems.append(LSForElem(var, items_l, body_elems))
            return (cur_nt_elems, out_elems)
        case PSMatch(subject, arms):
            cur_nt_match, st_match, subject_l = lower_expr(subject, next_tmp)
            arms_l: list[tuple[PyPattern, list[LeanStmt]]] = []
            for arm in arms:
                pat, body = arm
                body_arm: list[LeanStmt] = []
                for bs in body:
                    nt_b, st_b = lower_stmt(bs, cur_nt_match)
                    cur_nt_match = nt_b
                    body_arm.extend(st_b)
                arms_l.append((pat, body_arm))
            out_match: list[LeanStmt] = []
            out_match.extend(st_match)
            out_match.append(LSMatch(subject_l, arms_l))
            return (cur_nt_match, out_match)
        case PSWhile(cond, measure, body):
            nt_cond, check_stmts, cond_l = lower_expr(cond, next_tmp)
            cur_nt_while, measure_stmts, measure_l = lower_expr(measure, nt_cond)
            body_while: list[LeanStmt] = []
            for bs in body:
                nt_b, st_b = lower_stmt(bs, cur_nt_while)
                cur_nt_while = nt_b
                body_while.extend(st_b)
            out_while: list[LeanStmt] = [LSWhile(check_stmts, cond_l, measure_stmts, measure_l, body_while)]
            return (cur_nt_while, out_while)
        case PSReturn(val):
            nt1, stmts1, v_expr = lower_expr(val, next_tmp)
            out_r: list[LeanStmt] = []
            out_r.extend(stmts1)
            out_r.append(LSReturn(v_expr))
            return (nt1, out_r)
        case PSRaise(err):
            out_e: list[LeanStmt] = [LSThrow(err)]
            return (next_tmp, out_e)


def lower_stmts(stmts: list[PyStmt], next_tmp: int) -> tuple[int, list[LeanStmt]]:
    """Lower a statement block sequentially."""
    cur_nt: int = next_tmp
    out: list[LeanStmt] = []
    for s in stmts:
        nt1, st1 = lower_stmt(s, cur_nt)
        cur_nt = nt1
        out.extend(st1)
    return (cur_nt, out)


def transpile_func(f: PyFunc) -> LeanFunc:
    """Lower a `PyFunc` into a `LeanFunc`, wrapping return type in `Except PyError` iff fallible."""
    fallible: bool = func_is_fallible(f)
    l_params: list[LeanParam] = []
    for p in f.params:
        l_params.append(LeanParam(p.name, lower_type(p.ty)))
    base_ret: LeanType = lower_type(f.ret_ty)
    ret_ty: LeanType = base_ret
    if fallible:
        ret_ty = LTExcept(base_ret)
    _body_tmp, body_l = lower_stmts(f.body, 0)
    variants_l: list[tuple[list[LeanStmt], LeanExpr]] = []
    for measure in f.variants:
        _measure_tmp, measure_stmts, measure_l = lower_expr(measure, 0)
        variants_l.append((measure_stmts, measure_l))
    return LeanFunc(f.name, l_params, ret_ty, fallible, body_l, variants_l, f.emitted_name, f.doc)


def lower_data_decl(data: PyDataDecl) -> LeanDataDecl:
    constructors: list[LeanCtorDecl] = []
    for c in data.constructors:
        fields: list[LeanParam] = []
        for p in c.fields:
            fields.append(LeanParam(p.name, lower_type(p.ty)))
        constructors.append(LeanCtorDecl(c.name, fields))
    return LeanDataDecl(data.name, data.is_sum, data.derives_decidable_eq, constructors, data.doc)


def lower_logic_rule(rule: PyLogicRule) -> LeanLogicRule:
    params: list[LeanParam] = []
    for p in rule.params:
        params.append(LeanParam(p.name, lower_type(p.ty)))
    return LeanLogicRule(rule.name, params, rule.premises, rule.conclusion)


def lower_logic_decl(decl: PyLogicDecl) -> LeanLogicDecl:
    params: list[LeanParam] = []
    for p in decl.params:
        params.append(LeanParam(p.name, lower_type(p.ty)))
    rules: list[LeanLogicRule] = []
    for rule in decl.rules:
        rules.append(lower_logic_rule(rule))
    return LeanLogicDecl(decl.name, decl.before_func, decl.kind, params,
                         lower_type(decl.ret_ty), decl.body, rules, decl.doc)


def transpile_module(m: PyModule) -> LeanModule:
    """Lower an entire `PyModule` into a `LeanModule` with exact `PyCompat` import tracking."""
    uses_pc: bool = module_uses_pycompat(m)
    l_funcs: list[LeanFunc] = []
    for f in m.funcs:
        l_funcs.append(transpile_func(f))
    l_data: list[LeanDataDecl] = []
    for decl in m.data:
        l_data.append(lower_data_decl(decl))
    l_logic: list[LeanLogicDecl] = []
    for ld in m.logic:
        l_logic.append(lower_logic_decl(ld))
    return LeanModule(m.name, uses_pc, l_funcs, l_data, l_logic, m.doc)
