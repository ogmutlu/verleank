"""Self-hosted verified transpiler core (`PyIR -> LeanIR`) written inside the strict `pyspec` subset.

This module is simultaneously:
1. Executable Python used by the `py2lean` pipeline (`ast_lower -> transpiler_core -> lean_printer`),
2. Accepted by `pyspec.checker` (Stage 1 `ty` + Stage 2 AST single-ownership/soundness checker), and
3. Self-transpiled by `py2lean` into `lean/GeneratedSpecs/TranspilerCore.lean`, where Lean 4
   mechanically proves import-boundary soundness, floored-division soundness, and big-step
   semantic preservation directly on the generated Lean definitions.
"""

from __future__ import annotations

from dataclasses import dataclass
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


PyType: TypeAlias = PTInt | PTBool | PTStr | PTUnit | PTList | PTOption | PTNamed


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
class PSReturn:
    """Function return statement."""

    val: PyExpr


@dataclass(frozen=True)
class PSRaise:
    """Explicit exception raise."""

    err: PyErrKind


PyStmt: TypeAlias = PSLet | PSSet | PSAppend | PSIf | PSForRange | PSReturn | PSRaise


@dataclass(frozen=True)
class PyParam:
    """Typed function parameter."""

    name: str
    ty: PyType


@dataclass(frozen=True)
class PyFunc:
    """Single function in `PyIR`."""

    name: str
    params: list[PyParam]
    ret_ty: PyType
    body: list[PyStmt]


@dataclass(frozen=True)
class PyModule:
    """Top-level `PyIR` module."""

    name: str
    funcs: list[PyFunc]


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


LeanType: TypeAlias = LTInt | LTBool | LTStr | LTUnit | LTArray | LTOption | LTExcept | LTNamed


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
class LSForRange:
    """Total counted `for` loop over `[0:Int.toNat (hi - lo)]`."""

    var: str
    lo: LeanExpr
    hi: LeanExpr
    body: list[LeanStmt]


@dataclass(frozen=True)
class LSReturn:
    """Monadic `return val`."""

    val: LeanExpr


@dataclass(frozen=True)
class LSThrow:
    """`throw PyError.*`."""

    err: PyErrKind


LeanStmt: TypeAlias = LSBind | LSAssign | LSPush | LSIf | LSForRange | LSReturn | LSThrow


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


@dataclass(frozen=True)
class LeanModule:
    """Lowered Lean 4 module."""

    name: str
    imports_pycompat: bool
    funcs: list[LeanFunc]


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
        case PEList(elems):
            found: bool = False
            for elem in elems:
                if expr_is_fallible(elem):
                    found = True
            return found
        case PECall(_, args):
            found_arg: bool = False
            for arg in args:
                if expr_is_fallible(arg):
                    found_arg = True
            return found_arg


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
        case PEList(elems):
            found: bool = False
            for elem in elems:
                if expr_uses_pycompat(elem):
                    found = True
            return found
        case PECall(_, args):
            found_arg: bool = False
            for arg in args:
                if expr_uses_pycompat(arg):
                    found_arg = True
            return found_arg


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
        case PSReturn(val):
            return expr_uses_pycompat(val)
        case PSRaise(_):
            return True


def func_is_fallible(f: PyFunc) -> bool:
    """True iff any statement in `f` can raise `PyError`."""
    res: bool = False
    for s in f.body:
        if stmt_is_fallible(s):
            res = True
    return res


def func_uses_pycompat(f: PyFunc) -> bool:
    """True iff lowering `f` requires `PyCompat`."""
    res: bool = False
    for s in f.body:
        if stmt_uses_pycompat(s):
            res = True
    return res


def module_uses_pycompat(m: PyModule) -> bool:
    """True iff any function in `m` requires `PyCompat`."""
    res: bool = False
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


def tmp_name(idx: int) -> str:
    """Deterministic temporary variable name `_t<idx>` for lifted monadic binds."""
    return "_t" + str(idx)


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
            stmts.extend(stmts2)
            match op:
                case OpFloorDiv():
                    tname: str = tmp_name(nt2)
                    stmts.append(LSBind(tname, MOPyDiv(l_expr, r_expr)))
                    return (nt2 + 1, stmts, LEVar(tname))
                case OpMod():
                    tname_m: str = tmp_name(nt2)
                    stmts.append(LSBind(tname_m, MOPyMod(l_expr, r_expr)))
                    return (nt2 + 1, stmts, LEVar(tname_m))
                case _:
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
    ret_ty: LeanType = LTExcept(base_ret) if fallible else base_ret
    _, body_l = lower_stmts(f.body, 0)
    return LeanFunc(f.name, l_params, ret_ty, fallible, body_l)


def transpile_module(m: PyModule) -> LeanModule:
    """Lower an entire `PyModule` into a `LeanModule` with exact `PyCompat` import tracking."""
    uses_pc: bool = module_uses_pycompat(m)
    l_funcs: list[LeanFunc] = []
    for f in m.funcs:
        l_funcs.append(transpile_func(f))
    return LeanModule(m.name, uses_pc, l_funcs)
