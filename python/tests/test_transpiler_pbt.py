"""Step 0: Python Hypothesis PBT & differential tests for the self-hosted transpiler pipeline.

Tests `ast_lower -> transpiler_core -> lean_printer` before and after Lean formal verification:
1. Full Python big-step reference interpreters for `PyIR` (exact CPython semantics, including
   floored `//`/`%`, negative indexing, slicing, and RHS-first `a[i] = v` evaluation order)
   and `LeanIR` (`LSAssign`, `LSBind`, `LSPush`, `LSIf`, `LSForRange`, `LSReturn`, `LSThrow`).
2. Hypothesis PBT over 250 generated multi-statement `PyFunc` programs verifying:
   - Exact big-step semantic preservation (identical value OR identical `PyError` kind).
   - Structural safety (zero raw `OpFloorDiv`/`OpMod` in `LeanIR`, strict `PyCompat` boundary).
3. Hypothesis PBT over 150 generated strict-Python source functions verifying:
   - CPython execution == `eval_py_func(lower_source_to_pyir(...))` == `eval_lean_func(transpile_module(...))`.
   - `transpiler_core` `PyCompat` inference agrees with `pyspec.checker`.
4. Targeted compiler semantic regression tests (RHS-first `a[i] = v`, `for range(lo, hi)`
   capturing `lo` once when `lo` is mutated inside the loop) and negative mutation tests.
"""

from __future__ import annotations

import copy
import shutil
import subprocess
import tempfile
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy

from pyspec.ast_lower import lower_source_to_pyir
from pyspec.checker import check_ast
from pyspec.decorators import get_metadata
from pyspec.lean_printer import print_module
from pyspec.transpiler import TranspileBackend, TranspileError, transpile_source, transpile_verified_source
from pyspec.transpiler_core import (
    LEApply,
    LEAscribe,
    LSForElem,
    LSMatch,
    PEApply,
    PEAscribe,
    PSForElem,
    PSMatch,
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
    PrimDecide,
    PrimOptionToInt,
    PrimProvenIndex,
    PrimToNat,
    PrimCtor,
    PrimField,
    PrimLiteralIndex,
    PrimSome,
    PrimStrBool,
    PrimStrInt,
    PrimTuple,
    PrimTupleGet,
    PrimUnit,
    PurePrimitive,
    PyPattern,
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
    LEArray,
    LEBinOp,
    LEBool,
    LECall,
    LECmp,
    LEInt,
    LENone,
    LEPySlice,
    LESizeInt,
    LEStr,
    LEUnOp,
    LEVar,
    LSAssign,
    LSBind,
    LSBool,
    LSForRange,
    LSIf,
    LSPush,
    LSReturn,
    LSThrow,
    LSWhile,
    LTExcept,
    LeanExpr,
    LeanFunc,
    LeanModule,
    LeanMonadicOp,
    LeanStmt,
    MOPyDiv,
    MOPyGet,
    MOPyMod,
    MOPySet,
    OpAdd,
    OpAnd,
    OpFloorDiv,
    OpMod,
    OpMul,
    OpOr,
    OpSub,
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
    PSForRange,
    PSIf,
    PSLet,
    PSRaise,
    PSReturn,
    PSSet,
    PSWhile,
    PTBool,
    PTInt,
    PTList,
    PyBinOp,
    PyCmpOp,
    PyErrKind,
    PyExpr,
    PyFunc,
    PyModule,
    PyParam,
    PyStmt,
    UnNeg,
    UnNot,
    func_uses_pycompat,
    transpile_func,
    transpile_module,
)

# ---------------------------------------------------------------------------
# 1. Big-step reference interpreters for `PyIR` and `LeanIR`
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OkVal:
    val: Any


@dataclass(frozen=True)
class ErrVal:
    err: str  # "ZeroDivisionError" | "IndexError" | "ValueError" | "KeyError"


EvalRes = OkVal | ErrVal


@dataclass(frozen=True)
class ContOut:
    env: dict[str, Any]


@dataclass(frozen=True)
class RetOut:
    val: Any


StmtOut = ContOut | RetOut | ErrVal


def _err_name(err: PyErrKind) -> str:
    match err:
        case ErrZeroDiv():
            return "ZeroDivisionError"
        case ErrIndex():
            return "IndexError"
        case ErrKey():
            return "KeyError"
        case ErrValue():
            return "ValueError"


def _py_div(a: int, b: int) -> EvalRes:
    if b == 0:
        return ErrVal("ZeroDivisionError")
    return OkVal(a // b)


def _py_mod(a: int, b: int) -> EvalRes:
    if b == 0:
        return ErrVal("ZeroDivisionError")
    return OkVal(a % b)


def _py_get(xs: list[Any], idx: int) -> EvalRes:
    n = len(xs)
    norm = idx + n if idx < 0 else idx
    if norm < 0 or norm >= n:
        return ErrVal("IndexError")
    return OkVal(copy.deepcopy(xs[norm]))


def _py_set(xs: list[Any], idx: int, val: Any) -> EvalRes:
    n = len(xs)
    norm = idx + n if idx < 0 else idx
    if norm < 0 or norm >= n:
        return ErrVal("IndexError")
    out = copy.deepcopy(xs)
    out[norm] = copy.deepcopy(val)
    return OkVal(out)


def _py_slice(xs: list[Any], lo: int | None, hi: int | None) -> list[Any]:
    return copy.deepcopy(xs[lo:hi])


def _apply_pure_binop(op: PyBinOp, v1: Any, v2: Any) -> Any:
    match op:
        case OpAdd():
            return v1 + v2
        case OpSub():
            return v1 - v2
        case OpMul():
            return v1 * v2
        case OpAnd():
            return bool(v1) and bool(v2)
        case OpOr():
            return bool(v1) or bool(v2)
        case OpFloorDiv() | OpMod():
            raise AssertionError("Raw OpFloorDiv/OpMod reached pure evaluator!")


def _apply_cmp(op: PyCmpOp, v1: Any, v2: Any) -> bool:
    match op:
        case CmpEq():
            return bool(v1 == v2)
        case CmpNe():
            return bool(v1 != v2)
        case CmpLt():
            return bool(v1 < v2)
        case CmpLe():
            return bool(v1 <= v2)
        case CmpGt():
            return bool(v1 > v2)
        case CmpGe():
            return bool(v1 >= v2)


@dataclass(frozen=True)
class RecordVal:
    tag: str
    fields: tuple[Any, ...]


def _primitive(op: PurePrimitive, values: list[Any]) -> Any:
    match op:
        case PrimTuple():
            return tuple(values)
        case PrimTupleGet(index, _):
            return values[0][index]
        case PrimCtor(name, order):
            return RecordVal(name, tuple(values[i] for i in order))
        case PrimField(_, index):
            return values[0].fields[index]
        case PrimConcat():
            return values[0] + values[1]
        case PrimStrInt() | PrimStrBool():
            return str(values[0])
        case PrimSome():
            return values[0]
        case PrimUnit():
            return None
        case PrimLiteralIndex(index):
            return values[0][index]
        case PrimToNat():
            return max(values[0], 0)
        case PrimDecide() | PrimOptionToInt():
            return values[0]
        case PrimProvenIndex():
            return values[0][values[1]]


def _match(pat: PyPattern, v: Any) -> dict[str, Any] | None:
    match pat:
        case PatWildcard():
            return {}
        case PatCapture(name):
            return {name: v}
        case PatAs(pattern, name):
            hit = _match(pattern, v)
            return {name: v} | hit if hit is not None else None
        case PatBool(value) | PatInt(value) | PatStr(value):
            return {} if type(value) is type(v) and value == v else None
        case PatNone():
            return {} if v is None else None
        case PatCtor(tag, patterns):
            if not isinstance(v, RecordVal) or tag != v.tag or len(patterns) != len(v.fields):
                return None
            bindings: dict[str, Any] = {}
            for child, field in zip(patterns, v.fields, strict=True):
                hit = _match(child, field)
                if hit is None:
                    return None
                bindings.update(hit)
            return bindings
        case PatOr(patterns):
            for child in patterns:
                hit = _match(child, v)
                if hit is not None:
                    return hit
            return None


def eval_py_expr(env: dict[str, Any], e: PyExpr) -> EvalRes:
    """Big-step evaluator for `PyExpr` matching CPython semantics."""
    match e:
        case PEInt(v):
            return OkVal(v)
        case PEBool(b):
            return OkVal(b)
        case PEStr(s):
            return OkVal(s)
        case PENone():
            return OkVal(None)
        case PEVar(name):
            return OkVal(copy.deepcopy(env.get(name, None)))
        case PEBinOp(op, left, right):
            r1 = eval_py_expr(env, left)
            if isinstance(r1, ErrVal):
                return r1
            if isinstance(op, OpAnd) and not r1.val:
                return OkVal(False)
            if isinstance(op, OpOr) and r1.val:
                return OkVal(True)
            r2 = eval_py_expr(env, right)
            if isinstance(r2, ErrVal):
                return r2
            match op:
                case OpFloorDiv():
                    return _py_div(r1.val, r2.val)
                case OpMod():
                    return _py_mod(r1.val, r2.val)
                case _:
                    return OkVal(_apply_pure_binop(op, r1.val, r2.val))
        case PEUnOp(op, operand):
            r = eval_py_expr(env, operand)
            if isinstance(r, ErrVal):
                return r
            match op:
                case UnNeg():
                    return OkVal(-r.val)
                case UnNot():
                    return OkVal(not r.val)
        case PECmp(op, left, right):
            r1 = eval_py_expr(env, left)
            if isinstance(r1, ErrVal):
                return r1
            r2 = eval_py_expr(env, right)
            if isinstance(r2, ErrVal):
                return r2
            return OkVal(_apply_cmp(op, r1.val, r2.val))
        case PEGet(arr, idx):
            ra = eval_py_expr(env, arr)
            if isinstance(ra, ErrVal):
                return ra
            ri = eval_py_expr(env, idx)
            if isinstance(ri, ErrVal):
                return ri
            return _py_get(ra.val, ri.val)
        case PESlice(arr, has_lo, lo, has_hi, hi):
            ra = eval_py_expr(env, arr)
            if isinstance(ra, ErrVal):
                return ra
            vlo: int | None = None
            if has_lo:
                rl = eval_py_expr(env, lo)
                if isinstance(rl, ErrVal):
                    return rl
                vlo = rl.val
            vhi: int | None = None
            if has_hi:
                rh = eval_py_expr(env, hi)
                if isinstance(rh, ErrVal):
                    return rh
                vhi = rh.val
            return OkVal(_py_slice(ra.val, vlo, vhi))
        case PELen(arr):
            ra = eval_py_expr(env, arr)
            if isinstance(ra, ErrVal):
                return ra
            return OkVal(len(ra.val))
        case PEList(elems):
            out: list[Any] = []
            for el in elems:
                re_ = eval_py_expr(env, el)
                if isinstance(re_, ErrVal):
                    return re_
                out.append(re_.val)
            return OkVal(out)
        case PEApply(op, args):
            values: list[Any] = []
            for arg in args:
                r = eval_py_expr(env, arg)
                if isinstance(r, ErrVal):
                    return r
                values.append(r.val)
            return OkVal(_primitive(op, values))
        case PEAscribe(value, _):
            return eval_py_expr(env, value)
        case PECall(_, _):
            return ErrVal("ValueError")


def eval_py_stmts(env: dict[str, Any], stmts: list[PyStmt]) -> StmtOut:
    """Big-step evaluator for `PyStmt` matching CPython semantics (including RHS-first `a[i] = v`)."""
    cur = copy.deepcopy(env)
    for s in stmts:
        match s:
            case PSLet(name, val):
                rv = eval_py_expr(cur, val)
                if isinstance(rv, ErrVal):
                    return rv
                cur[name] = rv.val
            case PSSet(arr, index, val):
                # CPython evaluates RHS `val` FIRST, then subscript `index`!
                rv = eval_py_expr(cur, val)
                if isinstance(rv, ErrVal):
                    return rv
                ri = eval_py_expr(cur, index)
                if isinstance(ri, ErrVal):
                    return ri
                updated = _py_set(cur[arr], ri.val, rv.val)
                if isinstance(updated, ErrVal):
                    return updated
                cur[arr] = updated.val
            case PSAppend(arr, val):
                rv = eval_py_expr(cur, val)
                if isinstance(rv, ErrVal):
                    return rv
                xs = copy.deepcopy(cur[arr])
                xs.append(rv.val)
                cur[arr] = xs
            case PSIf(cond, then_body, else_body):
                rc = eval_py_expr(cur, cond)
                if isinstance(rc, ErrVal):
                    return rc
                branch = then_body if rc.val else else_body
                out = eval_py_stmts(cur, branch)
                if not isinstance(out, ContOut):
                    return out
                cur = out.env
            case PSForRange(var, lo, hi, body):
                rlo = eval_py_expr(cur, lo)
                if isinstance(rlo, ErrVal):
                    return rlo
                rhi = eval_py_expr(cur, hi)
                if isinstance(rhi, ErrVal):
                    return rhi
                for iv in range(rlo.val, rhi.val):
                    cur[var] = iv
                    out = eval_py_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case PSForElem(var, items, body):
                value = eval_py_expr(cur, items)
                if isinstance(value, ErrVal):
                    return value
                elements = value.val
                for element in elements:
                    cur[var] = element
                    out = eval_py_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case PSMatch(subject, arms):
                value = eval_py_expr(cur, subject)
                if isinstance(value, ErrVal):
                    return value
                subject_val = value.val
                for pattern, body in arms:
                    hit = _match(pattern, subject_val)
                    if hit is None:
                        continue
                    out = eval_py_stmts(cur | hit, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
                    break
            case PSWhile(cond, _, body):
                while True:
                    check = eval_py_expr(cur, cond)
                    if isinstance(check, ErrVal):
                        return check
                    if not check.val:
                        break
                    out = eval_py_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case PSReturn(val):
                rv = eval_py_expr(cur, val)
                if isinstance(rv, ErrVal):
                    return rv
                return RetOut(rv.val)
            case PSRaise(err):
                return ErrVal(_err_name(err))
    return ContOut(cur)


def eval_py_func(f: PyFunc, args: list[Any]) -> EvalRes:
    env = {p.name: copy.deepcopy(a) for p, a in zip(f.params, args)}
    out = eval_py_stmts(env, f.body)
    match out:
        case RetOut(v):
            return OkVal(v)
        case ContOut(_):
            return OkVal(None)
        case ErrVal(e):
            return ErrVal(e)


def eval_lean_expr(env: dict[str, Any], e: LeanExpr) -> Any:
    """Total pure big-step evaluator for lowered `LeanExpr`."""
    match e:
        case LEInt(v):
            return v
        case LEBool(b):
            return b
        case LEStr(s):
            return s
        case LENone():
            return None
        case LEVar(name):
            return copy.deepcopy(env.get(name, None))
        case LEBinOp(op, left, right):
            return _apply_pure_binop(op, eval_lean_expr(env, left), eval_lean_expr(env, right))
        case LEUnOp(op, operand):
            v = eval_lean_expr(env, operand)
            return -v if isinstance(op, UnNeg) else (not v)
        case LECmp(op, left, right):
            return _apply_cmp(op, eval_lean_expr(env, left), eval_lean_expr(env, right))
        case LEPySlice(arr, has_lo, lo, has_hi, hi):
            va = eval_lean_expr(env, arr)
            vlo = eval_lean_expr(env, lo) if has_lo else None
            vhi = eval_lean_expr(env, hi) if has_hi else None
            return _py_slice(va, vlo, vhi)
        case LESizeInt(arr):
            return len(eval_lean_expr(env, arr))
        case LEArray(elems):
            return [eval_lean_expr(env, el) for el in elems]
        case LEApply(op, args):
            return _primitive(op, [eval_lean_expr(env, arg) for arg in args])
        case LEAscribe(value, _):
            return eval_lean_expr(env, value)
        case LECall(_, _):
            raise AssertionError("Unexpected LECall in closed expression test")


def eval_lean_monadic_op(env: dict[str, Any], op: LeanMonadicOp) -> EvalRes:
    match op:
        case MOPyDiv(l, r):
            return _py_div(eval_lean_expr(env, l), eval_lean_expr(env, r))
        case MOPyMod(l, r):
            return _py_mod(eval_lean_expr(env, l), eval_lean_expr(env, r))
        case MOPyGet(a, i):
            return _py_get(eval_lean_expr(env, a), eval_lean_expr(env, i))
        case MOPySet(arr, i, v):
            return _py_set(env[arr], eval_lean_expr(env, i), eval_lean_expr(env, v))


def eval_lean_stmts(env: dict[str, Any], stmts: list[LeanStmt]) -> StmtOut:
    """Big-step evaluator for lowered `LeanStmt`s."""
    cur = copy.deepcopy(env)
    for s in stmts:
        match s:
            case LSAssign(name, val):
                cur[name] = eval_lean_expr(cur, val)
            case LSBind(target, op):
                r = eval_lean_monadic_op(cur, op)
                if isinstance(r, ErrVal):
                    return r
                cur[target] = r.val
            case LSPush(arr, val):
                xs = copy.deepcopy(cur[arr])
                xs.append(eval_lean_expr(cur, val))
                cur[arr] = xs
            case LSBool(target, skip_value, left, right_stmts, right):
                if eval_lean_expr(cur, left) == skip_value:
                    cur[target] = skip_value
                    continue
                out = eval_lean_stmts(cur, right_stmts)
                if not isinstance(out, ContOut):
                    return out
                cur = out.env
                cur[target] = eval_lean_expr(cur, right)
            case LSIf(cond, then_body, else_body):
                branch = then_body if eval_lean_expr(cur, cond) else else_body
                out = eval_lean_stmts(cur, branch)
                if not isinstance(out, ContOut):
                    return out
                cur = out.env
            case LSForRange(var, lo, hi, body):
                vlo = eval_lean_expr(cur, lo)
                vhi = eval_lean_expr(cur, hi)
                for iv in range(vlo, vhi):
                    cur[var] = iv
                    out = eval_lean_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case LSForElem(var, items, body):
                elements = eval_lean_expr(cur, items)
                for element in elements:
                    cur[var] = element
                    out = eval_lean_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case LSMatch(subject, arms):
                subject_val = eval_lean_expr(cur, subject)
                for pattern, body in arms:
                    hit = _match(pattern, subject_val)
                    if hit is None:
                        continue
                    out = eval_lean_stmts(cur | hit, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
                    break
            case LSWhile(checks, cond, ranks, measure, body):
                assert not checks and not ranks, "Source tests use total condition and measure"
                while eval_lean_expr(cur, cond):
                    rank = max(eval_lean_expr(cur, measure), 0)
                    out = eval_lean_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
                    if max(eval_lean_expr(cur, measure), 0) >= rank:
                        return ErrVal("ValueError")
            case LSReturn(val):
                return RetOut(eval_lean_expr(cur, val))
            case LSThrow(err):
                return ErrVal(_err_name(err))
    return ContOut(cur)


def eval_lean_func(f: LeanFunc, args: list[Any]) -> EvalRes:
    env = {p.name: copy.deepcopy(a) for p, a in zip(f.params, args)}
    out = eval_lean_stmts(env, f.body)
    match out:
        case RetOut(v):
            return OkVal(v)
        case ContOut(_):
            return OkVal(None)
        case ErrVal(e):
            return ErrVal(e)


# ---------------------------------------------------------------------------
# 2. Structural invariant checkers on `LeanIR`
# ---------------------------------------------------------------------------


def _lean_expr_has_raw_divmod(e: LeanExpr) -> bool:
    match e:
        case LEAscribe(value, _):
            return _lean_expr_has_raw_divmod(value)
        case LEApply(_, args):
            return any(_lean_expr_has_raw_divmod(arg) for arg in args)
        case LEBinOp(op, l, r):
            if isinstance(op, (OpFloorDiv, OpMod)):
                return True
            return _lean_expr_has_raw_divmod(l) or _lean_expr_has_raw_divmod(r)
        case LEUnOp(_, o) | LESizeInt(o):
            return _lean_expr_has_raw_divmod(o)
        case LECmp(_, l, r):
            return _lean_expr_has_raw_divmod(l) or _lean_expr_has_raw_divmod(r)
        case LEPySlice(a, hl, lo, hh, hi):
            return (
                _lean_expr_has_raw_divmod(a)
                or (hl and _lean_expr_has_raw_divmod(lo))
                or (hh and _lean_expr_has_raw_divmod(hi))
            )
        case LEArray(elems) | LECall(_, elems):
            return any(_lean_expr_has_raw_divmod(el) for el in elems)
        case _:
            return False


def _lean_stmts_has_raw_divmod(stmts: list[LeanStmt]) -> bool:
    for s in stmts:
        match s:
            case LSWhile(checks, cond, ranks, measure, body):
                if (_lean_expr_has_raw_divmod(cond) or _lean_expr_has_raw_divmod(measure)
                        or any(_lean_stmts_has_raw_divmod(block) for block in (checks, ranks, body))):
                    return True
            case LSForElem(_, items, body):
                if _lean_expr_has_raw_divmod(items) or _lean_stmts_has_raw_divmod(body):
                    return True
            case LSMatch(subject, arms):
                if _lean_expr_has_raw_divmod(subject) or any(_lean_stmts_has_raw_divmod(body) for _, body in arms):
                    return True
            case LSBool(_, _, left, right_stmts, right):
                if (_lean_expr_has_raw_divmod(left) or _lean_expr_has_raw_divmod(right)
                        or _lean_stmts_has_raw_divmod(right_stmts)):
                    return True
            case LSAssign(_, v) | LSPush(_, v) | LSReturn(v):
                if _lean_expr_has_raw_divmod(v):
                    return True
            case LSBind(_, op):
                match op:
                    case MOPyDiv(l, r) | MOPyMod(l, r) | MOPyGet(l, r):
                        if _lean_expr_has_raw_divmod(l) or _lean_expr_has_raw_divmod(r):
                            return True
                    case MOPySet(_, i, v):
                        if _lean_expr_has_raw_divmod(i) or _lean_expr_has_raw_divmod(v):
                            return True
            case LSIf(c, tb, eb):
                if (
                    _lean_expr_has_raw_divmod(c)
                    or _lean_stmts_has_raw_divmod(tb)
                    or _lean_stmts_has_raw_divmod(eb)
                ):
                    return True
            case LSForRange(_, lo, hi, body):
                if (
                    _lean_expr_has_raw_divmod(lo)
                    or _lean_expr_has_raw_divmod(hi)
                    or _lean_stmts_has_raw_divmod(body)
                ):
                    return True
            case LSThrow(_):
                pass
    return False


def _lean_expr_has_pyslice(e: LeanExpr) -> bool:
    match e:
        case LEAscribe(value, _):
            return _lean_expr_has_pyslice(value)
        case LEApply(_, args):
            return any(_lean_expr_has_pyslice(arg) for arg in args)
        case LEPySlice(_, _, _, _, _):
            return True
        case LEBinOp(_, l, r) | LECmp(_, l, r):
            return _lean_expr_has_pyslice(l) or _lean_expr_has_pyslice(r)
        case LEUnOp(_, o) | LESizeInt(o):
            return _lean_expr_has_pyslice(o)
        case LEArray(elems) | LECall(_, elems):
            return any(_lean_expr_has_pyslice(el) for el in elems)
        case _:
            return False


def _lean_stmts_has_pycompat(stmts: list[LeanStmt]) -> bool:
    for s in stmts:
        match s:
            case LSWhile(checks, cond, ranks, measure, body):
                if (_lean_expr_has_pyslice(cond) or _lean_expr_has_pyslice(measure)
                        or any(_lean_stmts_has_pycompat(block) for block in (checks, ranks, body))):
                    return True
            case LSForElem(_, items, body):
                if _lean_expr_has_pyslice(items) or _lean_stmts_has_pycompat(body):
                    return True
            case LSMatch(subject, arms):
                if _lean_expr_has_pyslice(subject) or any(_lean_stmts_has_pycompat(body) for _, body in arms):
                    return True
            case LSBool(_, _, left, right_stmts, right):
                if (_lean_expr_has_pyslice(left) or _lean_expr_has_pyslice(right)
                        or _lean_stmts_has_pycompat(right_stmts)):
                    return True
            case LSBind(_, _) | LSThrow(_):
                return True
            case LSAssign(_, v) | LSPush(_, v) | LSReturn(v):
                if _lean_expr_has_pyslice(v):
                    return True
            case LSIf(c, tb, eb):
                if (
                    _lean_expr_has_pyslice(c)
                    or _lean_stmts_has_pycompat(tb)
                    or _lean_stmts_has_pycompat(eb)
                ):
                    return True
            case LSForRange(_, lo, hi, body):
                if (
                    _lean_expr_has_pyslice(lo)
                    or _lean_expr_has_pyslice(hi)
                    or _lean_stmts_has_pycompat(body)
                ):
                    return True
    return False


# ---------------------------------------------------------------------------
# 3. Hypothesis strategies for well-typed `PyIR` programs & strict Python source
# ---------------------------------------------------------------------------


def _int_expr_strat(int_vars: list[str], arr_vars: list[str], depth: int) -> SearchStrategy[PyExpr]:
    leaves: list[SearchStrategy[PyExpr]] = [
        st.integers(-8, 8).map(PEInt),
        st.sampled_from(int_vars).map(PEVar),
        st.sampled_from(arr_vars).map(lambda a: PELen(PEVar(a))),
    ]
    if depth <= 0:
        return st.one_of(*leaves)

    sub = _int_expr_strat(int_vars, arr_vars, depth - 1)
    binops: list[PyBinOp] = [OpAdd(), OpSub(), OpMul(), OpFloorDiv(), OpMod()]
    return st.one_of(
        *leaves,
        st.builds(PEBinOp, st.sampled_from(binops), sub, sub),
        st.builds(lambda o: PEUnOp(UnNeg(), o), sub),
        st.builds(lambda a, i: PEGet(PEVar(a), i), st.sampled_from(arr_vars), sub),
        st.builds(
            lambda a, hl, lo, hh, hi: PELen(PESlice(PEVar(a), hl, lo, hh, hi)),
            st.sampled_from(arr_vars),
            st.booleans(),
            sub,
            st.booleans(),
            sub,
        ),
    )


def _bool_expr_strat(int_vars: list[str], arr_vars: list[str], depth: int) -> SearchStrategy[PyExpr]:
    ie = _int_expr_strat(int_vars, arr_vars, max(0, depth - 1))
    cmps: list[PyCmpOp] = [CmpEq(), CmpNe(), CmpLt(), CmpLe(), CmpGt(), CmpGe()]
    base = st.one_of(
        st.booleans().map(PEBool),
        st.builds(PECmp, st.sampled_from(cmps), ie, ie),
    )
    if depth <= 0:
        return base
    return st.one_of(
        base,
        st.builds(lambda o: PEUnOp(UnNot(), o), base),
        st.builds(PEBinOp, st.sampled_from([OpAnd(), OpOr()]), base, base),
    )


def _stmt_strat(int_vars: list[str], arr_vars: list[str], depth: int) -> SearchStrategy[PyStmt]:
    ie = _int_expr_strat(int_vars, arr_vars, 1)
    be = _bool_expr_strat(int_vars, arr_vars, 1)
    errs: list[PyErrKind] = [ErrZeroDiv(), ErrIndex(), ErrValue(), ErrKey()]
    simple = st.one_of(
        st.builds(PSLet, st.sampled_from(int_vars), ie),
        st.builds(PSSet, st.sampled_from(arr_vars), ie, ie),
        st.builds(PSAppend, st.sampled_from(arr_vars), ie),
        st.builds(PSReturn, ie),
        st.builds(PSRaise, st.sampled_from(errs)),
    )
    if depth <= 0:
        return simple
    sub_block = st.lists(_stmt_strat(int_vars, arr_vars, depth - 1), min_size=1, max_size=2)
    return st.one_of(
        simple,
        st.builds(PSIf, be, sub_block, sub_block),
        st.builds(
            lambda lo, delta, body: PSForRange(
                "k", lo, PEBinOp(OpAdd(), lo, PEInt(delta)), body
            ),
            st.one_of(st.integers(-3, 3).map(PEInt), st.sampled_from(int_vars).map(PEVar)),
            st.integers(0, 4),
            sub_block,
        ),
    )


@st.composite
def pyfunc_and_inputs_strategy(draw: st.DrawFn) -> tuple[PyFunc, list[Any]]:
    """Generate a closed well-typed `PyFunc(x, y, xs)` and concrete runtime arguments."""
    int_vars = ["x", "y", "acc"]
    arr_vars = ["xs"]
    body_prefix = [PSLet("acc", PEInt(0))]
    body_mid = draw(st.lists(_stmt_strat(int_vars, arr_vars, depth=1), min_size=1, max_size=4))
    body_end = [PSReturn(PEBinOp(OpAdd(), PEVar("acc"), PELen(PEVar("xs"))))]
    fn = PyFunc(
        name="fuzz_fn",
        params=[
            PyParam("x", PTInt()),
            PyParam("y", PTInt()),
            PyParam("xs", PTList(PTInt())),
        ],
        ret_ty=PTInt(),
        body=body_prefix + body_mid + body_end,
    )
    x = draw(st.integers(-10, 10))
    y = draw(st.integers(-10, 10))
    xs = draw(st.lists(st.integers(-10, 10), min_size=0, max_size=6))
    return fn, [x, y, xs]


def _render_py_expr_src(e: PyExpr) -> str:
    """Render a `PyExpr` back to strict Python source syntax (for CPython differential fuzzing)."""
    match e:
        case PEInt(v):
            return f"({v})" if v < 0 else str(v)
        case PEBool(b):
            return "True" if b else "False"
        case PEStr(s):
            return repr(s)
        case PENone():
            return "None"
        case PEVar(name):
            return name
        case PEBinOp(op, l, r):
            ls = _render_py_expr_src(l)
            rs = _render_py_expr_src(r)
            match op:
                case OpAdd():
                    return f"({ls} + {rs})"
                case OpSub():
                    return f"({ls} - {rs})"
                case OpMul():
                    return f"({ls} * {rs})"
                case OpFloorDiv():
                    return f"({ls} // {rs})"
                case OpMod():
                    return f"({ls} % {rs})"
                case OpAnd():
                    return f"({ls} and {rs})"
                case OpOr():
                    return f"({ls} or {rs})"
        case PEUnOp(op, o):
            os_ = _render_py_expr_src(o)
            return f"(-{os_})" if isinstance(op, UnNeg) else f"(not {os_})"
        case PECmp(op, l, r):
            ls = _render_py_expr_src(l)
            rs = _render_py_expr_src(r)
            match op:
                case CmpEq():
                    sym = "=="
                case CmpNe():
                    sym = "!="
                case CmpLt():
                    sym = "<"
                case CmpLe():
                    sym = "<="
                case CmpGt():
                    sym = ">"
                case CmpGe():
                    sym = ">="
            return f"({ls} {sym} {rs})"
        case PEGet(a, i):
            return f"({_render_py_expr_src(a)}[{_render_py_expr_src(i)}])"
        case PESlice(a, hl, lo, hh, hi):
            ls = _render_py_expr_src(lo) if hl else ""
            hs = _render_py_expr_src(hi) if hh else ""
            return f"({_render_py_expr_src(a)}[{ls}:{hs}])"
        case PELen(a):
            return f"len({_render_py_expr_src(a)})"
        case PEList(elems):
            return "[" + ", ".join(_render_py_expr_src(x) for x in elems) + "]"
        case PECall(fn, args):
            return f"{fn}(" + ", ".join(_render_py_expr_src(a) for a in args) + ")"

        case PEApply() | PEAscribe():
            raise AssertionError("The Slice 1 source generator only produces its original IR")


def _render_py_stmts_src(stmts: list[PyStmt], indent: int = 4) -> list[str]:
    pad = " " * indent
    out: list[str] = []
    for s in stmts:
        match s:
            case PSLet(name, val):
                out.append(f"{pad}{name} = {_render_py_expr_src(val)}")
            case PSSet(arr, idx, val):
                out.append(f"{pad}{arr}[{_render_py_expr_src(idx)}] = {_render_py_expr_src(val)}")
            case PSAppend(arr, val):
                out.append(f"{pad}{arr}.append({_render_py_expr_src(val)})")
            case PSIf(cond, tb, eb):
                out.append(f"{pad}if {_render_py_expr_src(cond)}:")
                out.extend(_render_py_stmts_src(tb, indent + 4))
                if eb:
                    out.append(f"{pad}else:")
                    out.extend(_render_py_stmts_src(eb, indent + 4))
            case PSForRange(var, lo, hi, body):
                out.append(
                    f"{pad}for {var} in range({_render_py_expr_src(lo)}, {_render_py_expr_src(hi)}):"
                )
                out.extend(_render_py_stmts_src(body, indent + 4))
            case PSReturn(val):
                out.append(f"{pad}return {_render_py_expr_src(val)}")
            case PSRaise(err):
                out.append(f"{pad}raise {_err_name(err)}()")
    return out


def _render_pyfunc_src(f: PyFunc) -> str:
    lines = ["def fuzz_fn(x: int, y: int, xs: list[int]) -> int:"]
    lines.append("    acc: int = 0")
    # Skip initial PSLet("acc", PEInt(0)) already emitted with type annotation
    lines.extend(_render_py_stmts_src(f.body[1:], indent=4))
    return "\n".join(lines) + "\n"


def _exec_cpython_func(src: str, args: list[Any]) -> EvalRes:
    ns: dict[str, Any] = {}
    exec(src, ns)  # noqa: S102
    fn = ns["fuzz_fn"]
    try:
        return OkVal(fn(*copy.deepcopy(args)))
    except ZeroDivisionError:
        return ErrVal("ZeroDivisionError")
    except IndexError:
        return ErrVal("IndexError")
    except KeyError:
        return ErrVal("KeyError")
    except ValueError:
        return ErrVal("ValueError")


# ---------------------------------------------------------------------------
# 4. Step 0 PBT & Regression Test Suite
# ---------------------------------------------------------------------------


def test_pbt_pyir_vs_leanir_bigstep_preservation(
    lower_transpiler_module: Callable[[PyModule], LeanModule],
) -> None:
    """250 fuzzed multi-statement `PyFunc`s: exact big-step value + PyError + boundary preservation."""
    ok_seen = 0
    err_seen = 0
    pure_seen = 0

    @settings(
        max_examples=250,
        derandomize=True,
        database=None,
        suppress_health_check=[HealthCheck.too_slow],
    )
    @given(data=pyfunc_and_inputs_strategy())
    def _run(data: tuple[PyFunc, list[Any]]) -> None:
        nonlocal ok_seen, err_seen, pure_seen
        fn, args = data
        lfn = lower_transpiler_module(PyModule("FuzzMod", [fn])).funcs[0]

        # Structural safety: zero raw OpFloorDiv / OpMod in LeanIR
        assert not _lean_stmts_has_raw_divmod(lfn.body)

        # Strict PyCompat boundary
        if not func_uses_pycompat(fn):
            pure_seen += 1
            assert not lfn.is_fallible
            assert not isinstance(lfn.ret_ty, LTExcept)
            assert not _lean_stmts_has_pycompat(lfn.body)

        py_res = eval_py_func(fn, args)
        lean_res = eval_lean_func(lfn, args)
        assert lean_res == py_res, (
            f"Semantic mismatch!\nPyFunc: {fn!r}\nLeanFunc: {lfn!r}\n"
            f"Args: {args!r}\nPyIR={py_res!r} vs LeanIR={lean_res!r}"
        )
        if isinstance(py_res, OkVal):
            ok_seen += 1
        else:
            err_seen += 1

    _run()
    assert ok_seen >= 40, f"Expected >= 40 normal outcomes, saw {ok_seen}"
    assert err_seen >= 40, f"Expected >= 40 PyError outcomes, saw {err_seen}"
    assert pure_seen >= 5, f"Expected >= 5 pure functions, saw {pure_seen}"


def test_pbt_cpython_vs_ast_lower_and_transpiler_core(
    lower_transpiler_module: Callable[[PyModule], LeanModule],
) -> None:
    """150 fuzzed strict Python programs: CPython == PyIR == LeanIR + checker effect agreement."""
    checked = 0

    @settings(
        max_examples=150,
        derandomize=True,
        database=None,
        suppress_health_check=[HealthCheck.too_slow],
    )
    @given(data=pyfunc_and_inputs_strategy())
    def _run(data: tuple[PyFunc, list[Any]]) -> None:
        nonlocal checked
        fn, args = data
        src = _render_pyfunc_src(fn)
        errs, effects = check_ast(src)
        assert not errs, f"Generated Python failed Stage 2 checker: {errs}\n{src}"

        py_mod = lower_source_to_pyir(src, module_name="FuzzMod")
        lean_mod = lower_transpiler_module(py_mod)
        assert lean_mod == transpile_module(py_mod)

        # Verify Lean printer succeeds cleanly
        lean_code = print_module(lean_mod)
        assert "def fuzz_fn_spec" in lean_code

        # Verify PyCompat boundary agrees with checker effect inference
        assert lean_mod.imports_pycompat == effects["fuzz_fn"].uses_pycompat

        cp_res = _exec_cpython_func(src, args)
        pyir_res = eval_py_func(py_mod.funcs[0], args)
        leanir_res = eval_lean_func(lean_mod.funcs[0], args)
        assert pyir_res == cp_res, f"PyIR diverged from CPython:\n{src}\nargs={args}"
        assert leanir_res == cp_res, f"LeanIR diverged from CPython:\n{src}\nargs={args}"
        checked += 1

    _run()
    assert checked >= 60


@settings(max_examples=40, derandomize=True, database=None)
@given(
    use_and=st.booleans(),
    flag=st.booleans(),
    xs=st.lists(st.integers(-10, 10), max_size=3),
    divisor=st.integers(-1, 1),
)
def test_fallible_boolean_rhs_is_short_circuited(
    use_and: bool, flag: bool, xs: list[int], divisor: int
) -> None:
    operator = "and" if use_and else "or"
    src = f"""
def fuzz_fn(flag: bool, xs: list[int], divisor: int) -> bool:
    return flag {operator} xs[0] // divisor == 0
"""
    args = [flag, xs, divisor]
    py_func = lower_source_to_pyir(src).funcs[0]
    expected = _exec_cpython_func(src, args)
    assert eval_py_func(py_func, args) == expected
    assert eval_lean_func(transpile_func(py_func), args) == expected


@settings(max_examples=40, derandomize=True, database=None)
@given(
    low=st.integers(-10, 10),
    high=st.integers(-10, 10),
    xs=st.lists(st.integers(-10, 10), max_size=5),
)
def test_step0_tuple_and_element_iteration(low: int, high: int, xs: list[int]) -> None:
    src = """
def fuzz_fn(low: int, high: int, xs: list[int]) -> str:
    end: int = low
    low, high, end = high, low, end
    rest: list[int] = [high] + xs
    rest.extend([low])
    for end in rest:
        low = low + end
    return str(low) + ":" + str(end)
"""
    args = [low, high, xs]
    py_func = lower_source_to_pyir(src).funcs[-1]
    expected = _exec_cpython_func(src, args)
    assert eval_py_func(py_func, args) == expected
    assert eval_lean_func(transpile_func(py_func), args) == expected


@settings(max_examples=30, derandomize=True, database=None)
@given(
    xs=st.lists(st.integers(-10, 10), max_size=3),
    index=st.integers(-4, 4),
    divisor=st.integers(-1, 1),
)
def test_step0_constructor_keyword_order(xs: list[int], index: int, divisor: int) -> None:
    src = """
from dataclasses import dataclass

@dataclass(frozen=True)
class Pair:
    left: int
    right: int

def fuzz_fn(xs: list[int], index: int, divisor: int) -> int:
    pair: Pair = Pair(right=xs[index], left=1 // divisor)
    return pair.left * 10 + pair.right
"""
    args = [xs, index, divisor]
    py_func = lower_source_to_pyir(src).funcs[-1]
    expected = _exec_cpython_func(src, args)
    assert eval_py_func(py_func, args) == expected
    assert eval_lean_func(transpile_func(py_func), args) == expected


@settings(max_examples=30, derandomize=True, database=None)
@given(value=st.integers(-10, 10), index=st.integers(-3, 3))
def test_step0_indexed_match_binding_and_errors(value: int, index: int) -> None:
    src = """
from dataclasses import dataclass
from typing import TypeAlias

@dataclass(frozen=True)
class Some:
    value: int

@dataclass(frozen=True)
class Empty:
    pass

Tagged: TypeAlias = Some | Empty

def fuzz_fn(value: int, index: int) -> int:
    xs: list[Tagged] = [Some(value), Empty()]
    found: int = 0
    match xs[index]:
        case Some(found):
            pass
        case Empty():
            found = -1
    return found
"""
    args = [value, index]
    py_func = lower_source_to_pyir(src).funcs[-1]
    expected = _exec_cpython_func(src, args)
    assert eval_py_func(py_func, args) == expected
    assert eval_lean_func(transpile_func(py_func), args) == expected


@settings(max_examples=30, derandomize=True, database=None)
@given(n=st.integers(-4, 8), xs=st.lists(st.integers(-10, 10), max_size=3))
def test_step0_measured_while_retests_the_condition(n: int, xs: list[int]) -> None:
    src = """
from pyspec import variant

def fuzz_fn(n: int, xs: list[int]) -> int:
    result: int = 0
    while n > 0:
        variant(n)
        result = result + xs[-1] + n
        n = n - 1
    return result
"""
    args = [n, xs]
    py_func = lower_source_to_pyir(src).funcs[-1]
    expected = _exec_cpython_func(src, args)
    assert eval_py_func(py_func, args) == expected
    assert eval_lean_func(transpile_func(py_func), args) == expected


def test_regression_pss_set_rhs_evaluated_before_index() -> None:
    """CPython evaluates RHS `val` before subscript `idx` in `xs[idx] = val`."""
    src = """
def rhs_first(xs: list[int]) -> int:
    xs[1 // 0] = xs[99]
    return 0
"""
    # CPython raises IndexError (xs[99]) BEFORE ZeroDivisionError (1 // 0)
    ns: dict[str, Any] = {}
    exec(src, ns)  # noqa: S102
    with pytest.raises(IndexError):
        ns["rhs_first"]([0])

    py_mod = lower_source_to_pyir(src, module_name="RhsFirst")
    lean_mod = transpile_module(py_mod)
    assert eval_py_func(py_mod.funcs[0], [[0]]) == ErrVal("IndexError")
    assert eval_lean_func(lean_mod.funcs[0], [[0]]) == ErrVal("IndexError")


def test_regression_for_range_captures_lo_before_loop_mutation() -> None:
    """`for i in range(x, x + 3): x = x + 10` must bind `lo` once before entering the loop."""
    src = """
def loop_capture(x: int) -> int:
    total: int = 0
    for i in range(x, x + 3):
        total = total + i
        x = x + 10
    return total
"""
    py_mod = lower_source_to_pyir(src, module_name="LoopCapture")
    lean_mod = transpile_module(py_mod)
    lean_code = print_module(lean_mod)

    # CPython: x=1 -> i in (1, 2, 3) -> total = 6
    assert eval_py_func(py_mod.funcs[0], [1]) == OkVal(6)
    assert eval_lean_func(lean_mod.funcs[0], [1]) == OkVal(6)
    # Emitted Lean code must bind `_i_lo` before `for _i_off` so mutating `x` doesn't corrupt `i`!
    assert "let _i_lo : Int :=" in lean_code
    assert "let i : Int := _i_lo + (_i_off : Int)" in lean_code


def test_oracle_catches_buggy_lowering_mutation() -> None:
    """Negative mutation check: verify our big-step oracle rejects a buggy LeanIR lowering."""
    fn = PyFunc(
        name="add_fn",
        params=[PyParam("x", PTInt()), PyParam("y", PTInt())],
        ret_ty=PTInt(),
        body=[PSReturn(PEBinOp(OpAdd(), PEVar("x"), PEVar("y")))],
    )
    good = transpile_func(fn)
    assert eval_lean_func(good, [3, 5]) == eval_py_func(fn, [3, 5]) == OkVal(8)

    # Mutant: accidentally lowered OpAdd into OpSub!
    buggy = LeanFunc(
        name=good.name,
        params=good.params,
        ret_ty=good.ret_ty,
        is_fallible=good.is_fallible,
        body=[LSReturn(LEBinOp(OpSub(), LEVar("x"), LEVar("y")))],
    )
    assert eval_lean_func(buggy, [3, 5]) != eval_py_func(fn, [3, 5])


# ---------------------------------------------------------------------------
# 5. Step 2: Ported-Back Verified Backend Integration & Real Lean 4 Execution
# ---------------------------------------------------------------------------

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
LEAN_DIR = REPO_ROOT / "lean"


def _fmt_lean_int(n: int) -> str:
    return f"({n} : Int)" if n < 0 else f"({n} : Int)"


def _fmt_lean_int_arr(xs: list[int]) -> str:
    return "(#[" + ", ".join(_fmt_lean_int(x) for x in xs) + "] : Array Int)"


def _expected_lean_repr(res: EvalRes, *, fallible: bool) -> str:
    if isinstance(res, ErrVal):
        mapping = {
            "ZeroDivisionError": "Except.error (PyCompat.PyError.zeroDivisionError)",
            "IndexError": "Except.error (PyCompat.PyError.indexError)",
            "ValueError": "Except.error (PyCompat.PyError.valueError)",
            "KeyError": "Except.error (PyCompat.PyError.keyError)",
        }
        return mapping[res.err]
    if fallible:
        val = f"({res.val})" if isinstance(res.val, int) and res.val < 0 else str(res.val)
        return f"Except.ok {val}"
    return str(res.val)


def test_step0_declarative_contracts_match_python(transpiler_backend: TranspileBackend) -> None:
    src = """
from pyspec import ensures, iff, requires
from pyspec.predicates import forall_in_range, sorted_list

@requires(lambda items, bound: sorted_list(items) and 0 <= bound)
@ensures(lambda items, bound, result:
    iff(result, forall_in_range(items, 0, len(items), lambda item: item <= bound)))
def bounded(xs: list[int], limit: int) -> bool:
    for x in xs:
        if x > limit:
            return False
    return True
"""
    if shutil.which("lake") is None:
        pytest.skip("lake not available in current PATH")
    compiled = transpile_source(src, namespace="ContractPbt", backend=transpiler_backend)
    ns: dict[str, Any] = {}
    exec(src, ns)
    metadata = get_metadata(ns["bounded"])
    rows: list[tuple[list[int], int, bool, bool, bool]] = []

    @settings(max_examples=35, derandomize=True, database=None)
    @given(
        xs=st.lists(st.integers(-8, 8), max_size=6),
        limit=st.integers(-8, 8),
        answer=st.booleans(),
    )
    def gather(xs: list[int], limit: int, answer: bool) -> None:
        pre = metadata.requires[0].predicate(xs, limit)
        post = metadata.ensures[0].predicate(xs, limit, answer)
        assert isinstance(pre, bool) and isinstance(post, bool)
        rows.append((xs, limit, answer, pre, post))

    gather()
    examples = []
    for xs, limit, answer, pre, post in rows:
        args = f"{_fmt_lean_int_arr(xs)} {_fmt_lean_int(limit)}"
        p, q = ("" if pre else "¬ "), ("" if post else "¬ ")
        examples.extend([
            f"example : {p}(ContractPbt.bounded_pre {args}) := by unfold ContractPbt.bounded_pre; decide",
            f"example : {q}(ContractPbt.bounded_post {args} {str(answer).lower()}) := "
            f"by unfold ContractPbt.bounded_post; decide",
        ])
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", encoding="utf-8") as file:
        file.write(compiled + "\n".join(examples) + "\n")
        file.flush()
        run = subprocess.run(
            ["lake", "env", "lean", file.name], cwd=LEAN_DIR, check=False,
            capture_output=True, text=True, timeout=120,
        )
    assert run.returncode == 0, run.stdout + run.stderr


def test_step2_transpiler_verified_and_auto_backends() -> None:
    """`transpile_verified_source` & `backend='auto'` route code and contracts through the same verified IR."""
    pure_src = """
def sum_range_lo(x: int) -> int:
    total: int = 0
    for i in range(x, x + 3):
        total = total + i
        x = x + 10
    return total
"""
    lean_verified = transpile_verified_source(pure_src, namespace="VerifiedDemo", run_stage1=True)
    lean_auto = transpile_source(
        pure_src, namespace="VerifiedDemo", run_stage1=True, backend="auto"
    )
    assert lean_verified == lean_auto
    assert "import SpecCore" in lean_verified
    assert "import PyCompat" not in lean_verified
    assert "let _i_lo : Int :=" in lean_verified

    contract_src = """
from pyspec import requires

@requires(lambda x: x >= 0)
def id_nonneg(x: int) -> int:
    return x
"""
    strict = transpile_verified_source(contract_src, namespace="ContractDemo", run_stage1=True)
    default = transpile_source(contract_src, namespace="ContractDemo", run_stage1=True)
    assert strict == default
    assert "def id_nonneg_pre" in strict
    assert "def id_nonneg_spec" in strict


def test_verified_emitter_rejects_mutation_during_element_iteration() -> None:
    src = '''
def mutate(xs: list[int]) -> int:
    for x in xs:
        xs.append(x)
    return 0
'''
    with pytest.raises(TranspileError, match="during iteration"):
        transpile_source(src)


def test_step2_end_to_end_verified_backend_vs_cpython_in_lean4(
    transpiler_backend: TranspileBackend,
    lower_transpiler_module: Callable[[PyModule], LeanModule],
) -> None:
    """Compile each backend's output in real Lean 4.36.0 and verify CPython parity."""
    if shutil.which("lake") is None:
        pytest.skip("lake not available in current PATH (run outside sandbox)")

    # 1. Include both Step 0 regression functions + 10 fuzzed multi-statement programs
    cases: list[tuple[str, str, list[list[Any]]]] = [
        (
            "rhs_first",
            """
def rhs_first(xs: list[int]) -> int:
    xs[1 // 0] = xs[99]
    return 0
""",
            [[[0]], [[]]],
        ),
        (
            "loop_capture",
            """
def loop_capture(x: int) -> int:
    total: int = 0
    for i in range(x, x + 3):
        total = total + i
        x = x + 10
    return total
""",
            [[1], [-5], [10]],
        ),
        (
            "data_and_loops",
            """
from dataclasses import dataclass
from typing import TypeAlias

@dataclass(frozen=True)
class WithValue:
    end: int

@dataclass(frozen=True)
class Empty:
    pass

Tagged: TypeAlias = WithValue | Empty

def data_and_loops(value: int, index: int, rest: list[int]) -> int:
    left, right = value, 0
    left, right = right, left
    cases: list[Tagged] = [WithValue(end=right), Empty()]
    match cases[index]:
        case WithValue(end=left):
            pass
        case Empty():
            left = -1
    items: list[int] = [left] + rest
    items.extend([right])
    for end in items:
        left = left + end
    return left
""",
            [[2, 0, [3, 5]], [2, -1, []], [2, 4, []], [2, -4, []]],
        ),
        (
            "pure_indexed_match",
            """
from dataclasses import dataclass
from typing import TypeAlias

@dataclass(frozen=True)
class Item:
    value: int

@dataclass(frozen=True)
class Empty:
    pass

Choice: TypeAlias = Item | Empty

def pure_indexed_match(x: int) -> int:
    match [Empty(), Item(x)][-1]:
        case Item(n):
            return n
        case Empty():
            return 0
""",
            [[12], [-9]],
        ),
        (
            "guarded_match",
            """
from dataclasses import dataclass
from typing import TypeAlias

@dataclass(frozen=True)
class A:
    value: int

@dataclass(frozen=True)
class B:
    pass

Choice: TypeAlias = A | B

def guarded_match(n: int, index: int) -> int:
    xs: list[Choice] = [A(n), B()]
    if index < 0 or index >= len(xs):
        return -10
    match xs[index]:
        case A(value):
            return value
        case B():
            return 0
""",
            [[2, 0], [2, 1], [2, 2], [2, -1]],
        ),
        (
            "while_sum",
            """
from pyspec import variant

def while_sum(n: int, xs: list[int]) -> int:
    result: int = 0
    while n > 0:
        variant(n)
        result = result + xs[-1] + n
        n = n - 1
    return result
""",
            [[4, [2]], [5, []], [-2, []]],
        ),
    ]

    # Deterministically collect 10 diverse valid multi-statement Hypothesis programs
    collected_src: set[str] = set()

    @settings(
        max_examples=80,
        derandomize=True,
        database=None,
        suppress_health_check=[HealthCheck.too_slow],
    )
    @given(data=pyfunc_and_inputs_strategy())
    def _gather(data: tuple[PyFunc, list[Any]]) -> None:
        if len(cases) >= 16:
            return
        fn, args = data
        src = _render_pyfunc_src(fn)
        if src in collected_src:
            return
        errs, _ = check_ast(src)
        if errs:
            return
        collected_src.add(src)
        fname = f"fuzz_{len(cases)}"
        renamed_src = src.replace("def fuzz_fn(", f"def {fname}(", 1)
        cases.append((fname, renamed_src, [args, [0, 0, []], [3, -2, [4, -1, 7]]]))

    _gather()
    assert len(cases) >= 10

    # 2. Emit every function via the wired verified backend and build a single Lean 4 runner script
    lean_blocks: list[str] = [
        "import Std.WP",
        "import SpecCore",
        "import PyCompat",
        "open SpecCore PyCompat",
        "set_option linter.unusedVariables false",
        "",
    ]
    expected_lines: list[str] = []
    eval_lines: list[str] = []

    for fname, src, arg_sets in cases:
        emitted = transpile_source(
            src, namespace=f"Mod_{fname}", run_stage1=False, backend=transpiler_backend,
        )
        if fname in {"pure_indexed_match", "guarded_match"}:
            assert "import PyCompat" not in emitted
        # Strip top-level imports (hoisted once at top of scratch file)
        body_lines = [
            ln
            for ln in emitted.splitlines()
            if not ln.startswith("import ") and not ln.startswith("open ")
        ]
        lean_blocks.extend(body_lines)
        lean_blocks.append("")

        py_mod = lower_source_to_pyir(src, module_name=f"Mod_{fname}")
        lean_mod = lower_transpiler_module(py_mod)
        is_fallible = lean_mod.funcs[0].is_fallible

        ns: dict[str, Any] = {}
        exec(src, ns)  # noqa: S102
        py_fn = ns[fname]

        for idx, args in enumerate(arg_sets):
            try:
                cp_res: EvalRes = OkVal(py_fn(*copy.deepcopy(args)))
            except ZeroDivisionError:
                cp_res = ErrVal("ZeroDivisionError")
            except IndexError:
                cp_res = ErrVal("IndexError")
            except KeyError:
                cp_res = ErrVal("KeyError")
            except ValueError:
                cp_res = ErrVal("ValueError")

            # Also assert LeanIR interpreter agrees with CPython
            assert eval_lean_func(lean_mod.funcs[0], args) == cp_res

            lean_args = " ".join(
                _fmt_lean_int_arr(a) if isinstance(a, list) else _fmt_lean_int(a) for a in args
            )
            call_expr = f"Mod_{fname}.{fname}_spec {lean_args}"
            expected_lines.append(
                f"RESULT:{fname}[{idx}]={_expected_lean_repr(cp_res, fallible=is_fallible)}"
            )
            eval_lines.append(f'  IO.println s!"RESULT:{fname}[{idx}]={{repr ({call_expr})}}"')

    lean_blocks.append("def main : IO Unit := do")
    lean_blocks.extend(eval_lines)
    lean_blocks.append("")
    lean_blocks.append("#eval main")

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", encoding="utf-8", delete=True
    ) as tmp:
        tmp.write("\n".join(lean_blocks) + "\n")
        tmp.flush()
        proc = subprocess.run(
            ["lake", "env", "lean", tmp.name],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        assert proc.returncode == 0, f"Lean 4 compilation/eval failed:\n{proc.stdout}\n{proc.stderr}"
        actual_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.startswith("RESULT:")]
        assert actual_lines == expected_lines

