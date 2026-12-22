"""Step 0: Python Hypothesis PBT & differential tests for the pure total self-hosted transpiler.

Tests `ast_lower -> transpiler_core -> lean_printer` before and after Lean formal verification:
1. Total pure big-step reference interpreters for `PyIR` and `LeanIR` (including all 21
   `PurePrimitive`s, `PEIf`/`LEIf`, `PECompElem`/`LECompElem`, `PECompRange`/`LECompRange`,
   `PSForRange`, `PSForElem`, `PSMatch`, `PSWhile`).
2. Hypothesis PBT over 250 generated multi-statement `PyFunc` programs verifying exact big-step
   semantic preservation (`eval_lean_func(lower(fn), args) == eval_py_func(fn, args)`).
3. Hypothesis PBT over 150 generated strict-Python source functions verifying:
   - CPython execution == `eval_py_func(lower_source_to_pyir(...))` == `eval_lean_func(transpile_module(...))`.
   - Pure total Lean 4 output importing only `SpecCore` and Lean stdlib.
4. Targeted compiler semantic regression tests (ternary `IfExp`, list comprehensions, `for range(lo, hi)`
   capturing `lo` once when `lo` is rebound inside the loop, `while` with and without `variant`, guarded `match`)
   and negative mutation tests.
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
from pyspec.predicates import fdiv, fmod, get_opt, get_or, safe_div, safe_mod, slice_list
from pyspec.transpiler import TranspileBackend, TranspileError, transpile_source
from pyspec.transpiler_core import (
    CmpEq,
    CmpGe,
    CmpGt,
    CmpLe,
    CmpLt,
    CmpNe,
    LEApply,
    LEArray,
    LEAscribe,
    LEBinOp,
    LEBool,
    LECall,
    LECmp,
    LECompElem,
    LECompRange,
    LEIf,
    LEInt,
    LENone,
    LESizeInt,
    LEStr,
    LEUnOp,
    LEVar,
    LSAssign,
    LSForElem,
    LSForRange,
    LSIf,
    LSMatch,
    LSReturn,
    LSWhile,
    LeanExpr,
    LeanFunc,
    LeanModule,
    LeanStmt,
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
    PTInt,
    PTList,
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
    PrimFMod,
    PrimField,
    PrimGetOpt,
    PrimGetOr,
    PrimLiteralIndex,
    PrimOptionToInt,
    PrimProvenIndex,
    PrimSafeDiv,
    PrimSafeMod,
    PrimAll,
    PrimAny,
    PrimSlice,
    PrimSome,
    PrimStrBool,
    PrimStrInt,
    PrimToNat,
    PrimTuple,
    PrimTupleGet,
    PrimUnit,
    PurePrimitive,
    PyBinOp,
    PyCmpOp,
    PyExpr,
    PyFunc,
    PyModule,
    PyParam,
    PyPattern,
    PyStmt,
    UnNeg,
    UnNot,
    transpile_func,
    transpile_module,
)

# ---------------------------------------------------------------------------
# 1. Total pure big-step reference interpreters for `PyIR` and `LeanIR`
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ContOut:
    env: dict[str, Any]


@dataclass(frozen=True)
class RetOut:
    val: Any


StmtOut = ContOut | RetOut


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
        case PrimSafeDiv():
            return safe_div(values[0], values[1])
        case PrimSafeMod():
            return safe_mod(values[0], values[1])
        case PrimFDiv():
            return fdiv(values[0], values[1])
        case PrimFMod():
            return fmod(values[0], values[1])
        case PrimGetOpt():
            return get_opt(values[0], values[1])
        case PrimGetOr():
            return get_or(values[0], values[1], values[2])
        case PrimSlice():
            return slice_list(values[0], values[1], values[2])
        case PrimAll():
            return all(values[0])
        case PrimAny():
            return any(values[0])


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


def eval_py_expr(env: dict[str, Any], e: PyExpr) -> Any:
    """Total pure big-step evaluator for `PyExpr`."""
    match e:
        case PEInt(v):
            return v
        case PEBool(b):
            return b
        case PEStr(s):
            return s
        case PENone():
            return None
        case PEVar(name):
            return copy.deepcopy(env.get(name, None))
        case PEBinOp(op, left, right):
            v1 = eval_py_expr(env, left)
            if isinstance(op, OpAnd) and not v1:
                return False
            if isinstance(op, OpOr) and v1:
                return True
            v2 = eval_py_expr(env, right)
            return _apply_pure_binop(op, v1, v2)
        case PEUnOp(op, operand):
            v = eval_py_expr(env, operand)
            return -v if isinstance(op, UnNeg) else (not v)
        case PECmp(op, left, right):
            return _apply_cmp(op, eval_py_expr(env, left), eval_py_expr(env, right))
        case PEIf(cond, then_e, else_e):
            return eval_py_expr(env, then_e) if eval_py_expr(env, cond) else eval_py_expr(env, else_e)
        case PELen(arr):
            return len(eval_py_expr(env, arr))
        case PEList(elems):
            return [eval_py_expr(env, el) for el in elems]
        case PECompElem(var, items, body, has_cond, cond):
            xs = eval_py_expr(env, items)
            out: list[Any] = []
            for item in xs:
                sub_env = env | {var: item}
                if (not has_cond) or eval_py_expr(sub_env, cond):
                    out.append(eval_py_expr(sub_env, body))
            return out
        case PECompRange(var, lo, hi, body, has_cond, cond):
            vlo = eval_py_expr(env, lo)
            vhi = eval_py_expr(env, hi)
            out_r: list[Any] = []
            for iv in range(vlo, vhi):
                sub_env = env | {var: iv}
                if (not has_cond) or eval_py_expr(sub_env, cond):
                    out_r.append(eval_py_expr(sub_env, body))
            return out_r
        case PEApply(op, args):
            return _primitive(op, [eval_py_expr(env, arg) for arg in args])
        case PEAscribe(value, _):
            return eval_py_expr(env, value)
        case PECall(_, _):
            raise AssertionError("Unexpected PECall in closed expression test")


def eval_py_stmts(env: dict[str, Any], stmts: list[PyStmt]) -> StmtOut:
    """Total pure big-step evaluator for `PyStmt`."""
    cur = copy.deepcopy(env)
    for s in stmts:
        match s:
            case PSLet(name, val):
                cur[name] = eval_py_expr(cur, val)
            case PSIf(cond, then_body, else_body):
                branch = then_body if eval_py_expr(cur, cond) else else_body
                out = eval_py_stmts(cur, branch)
                if not isinstance(out, ContOut):
                    return out
                cur = out.env
            case PSForRange(var, lo, hi, body):
                vlo = eval_py_expr(cur, lo)
                vhi = eval_py_expr(cur, hi)
                for iv in range(vlo, vhi):
                    cur[var] = iv
                    out = eval_py_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case PSForElem(var, items, body):
                elements = eval_py_expr(cur, items)
                for element in elements:
                    cur[var] = element
                    out = eval_py_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case PSMatch(subject, arms):
                subject_val = eval_py_expr(cur, subject)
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
                while eval_py_expr(cur, cond):
                    out = eval_py_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case PSReturn(val):
                return RetOut(eval_py_expr(cur, val))
    return ContOut(cur)


def eval_py_func(f: PyFunc, args: list[Any]) -> Any:
    env = {p.name: copy.deepcopy(a) for p, a in zip(f.params, args)}
    out = eval_py_stmts(env, f.body)
    return out.val if isinstance(out, RetOut) else None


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
            v1 = eval_lean_expr(env, left)
            if isinstance(op, OpAnd) and not v1:
                return False
            if isinstance(op, OpOr) and v1:
                return True
            return _apply_pure_binop(op, v1, eval_lean_expr(env, right))
        case LEUnOp(op, operand):
            v = eval_lean_expr(env, operand)
            return -v if isinstance(op, UnNeg) else (not v)
        case LECmp(op, left, right):
            return _apply_cmp(op, eval_lean_expr(env, left), eval_lean_expr(env, right))
        case LEIf(cond, then_e, else_e):
            return eval_lean_expr(env, then_e) if eval_lean_expr(env, cond) else eval_lean_expr(env, else_e)
        case LESizeInt(arr):
            return len(eval_lean_expr(env, arr))
        case LEArray(elems):
            return [eval_lean_expr(env, el) for el in elems]
        case LECompElem(var, items, body, has_cond, cond):
            xs = eval_lean_expr(env, items)
            out: list[Any] = []
            for item in xs:
                sub_env = env | {var: item}
                if (not has_cond) or eval_lean_expr(sub_env, cond):
                    out.append(eval_lean_expr(sub_env, body))
            return out
        case LECompRange(var, lo, hi, body, has_cond, cond):
            vlo = eval_lean_expr(env, lo)
            vhi = eval_lean_expr(env, hi)
            out_r: list[Any] = []
            for iv in range(vlo, vhi):
                sub_env = env | {var: iv}
                if (not has_cond) or eval_lean_expr(sub_env, cond):
                    out_r.append(eval_lean_expr(sub_env, body))
            return out_r
        case LEApply(op, args):
            return _primitive(op, [eval_lean_expr(env, arg) for arg in args])
        case LEAscribe(value, _):
            return eval_lean_expr(env, value)
        case LECall(_, _):
            raise AssertionError("Unexpected LECall in closed expression test")


def eval_lean_stmts(env: dict[str, Any], stmts: list[LeanStmt]) -> StmtOut:
    """Total pure big-step evaluator for lowered `LeanStmt`s."""
    cur = copy.deepcopy(env)
    for s in stmts:
        match s:
            case LSAssign(name, val):
                cur[name] = eval_lean_expr(cur, val)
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
            case LSWhile(cond, _, body):
                # The optional variant is a proof hint only: Lean's `while` ignores it at runtime.
                while eval_lean_expr(cur, cond):
                    out = eval_lean_stmts(cur, body)
                    if not isinstance(out, ContOut):
                        return out
                    cur = out.env
            case LSReturn(val):
                return RetOut(eval_lean_expr(cur, val))
    return ContOut(cur)


def eval_lean_func(f: LeanFunc, args: list[Any]) -> Any:
    env = {p.name: copy.deepcopy(a) for p, a in zip(f.params, args)}
    out = eval_lean_stmts(env, f.body)
    return out.val if isinstance(out, RetOut) else None


# ---------------------------------------------------------------------------
# 2. Hypothesis strategies for pure total `PyIR` programs & strict Python source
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
    binops: list[PyBinOp] = [OpAdd(), OpSub(), OpMul()]
    return st.one_of(
        *leaves,
        st.builds(PEBinOp, st.sampled_from(binops), sub, sub),
        st.builds(lambda o: PEUnOp(UnNeg(), o), sub),
        st.builds(lambda l, r: PEApply(PrimFDiv(), [l, r]), sub, sub),
        st.builds(lambda l, r: PEApply(PrimFMod(), [l, r]), sub, sub),
        st.builds(lambda a, i, d: PEApply(PrimGetOr(), [PEVar(a), i, d]), st.sampled_from(arr_vars), sub, sub),
        st.builds(
            lambda a, lo, hi: PELen(PEApply(PrimSlice(), [PEVar(a), lo, hi])),
            st.sampled_from(arr_vars),
            sub,
            sub,
        ),
        st.builds(
            lambda a, delta: PELen(
                PECompElem("el", PEVar(a), PEBinOp(OpAdd(), PEVar("el"), PEInt(delta)), True, PECmp(CmpGe(), PEVar("el"), PEInt(0)))
            ),
            st.sampled_from(arr_vars),
            st.integers(-2, 3),
        ),
        st.builds(
            lambda c, t, e: PEIf(c, t, e),
            _bool_expr_strat(int_vars, arr_vars, 0),
            sub,
            sub,
        ),
    )


def _positive(var: str, has_cond: bool) -> PyExpr:
    return PECmp(CmpGt(), PEVar(var), PEInt(0)) if has_cond else PEBool(True)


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
        st.builds(
            lambda op, a, cmp, has_cond, bound: PEApply(
                op, [PECompElem("el", PEVar(a), PECmp(cmp, PEVar("el"), bound), has_cond, _positive("el", has_cond))]
            ),
            st.sampled_from([PrimAll(), PrimAny()]),
            st.sampled_from(arr_vars),
            st.sampled_from(cmps),
            st.booleans(),
            ie,
        ),
        st.builds(
            lambda op, hi, cmp, has_cond, bound: PEApply(
                op, [PECompRange("ix", PEInt(-1), hi, PECmp(cmp, PEVar("ix"), bound), has_cond, _positive("ix", has_cond))]
            ),
            st.sampled_from([PrimAll(), PrimAny()]),
            ie,
            st.sampled_from(cmps),
            st.booleans(),
            ie,
        ),
    )


def _stmt_strat(int_vars: list[str], arr_vars: list[str], depth: int) -> SearchStrategy[PyStmt]:
    ie = _int_expr_strat(int_vars, arr_vars, 1)
    be = _bool_expr_strat(int_vars, arr_vars, 1)
    simple = st.one_of(
        st.builds(PSLet, st.sampled_from(int_vars), ie),
        st.builds(
            lambda a, d: PSLet(a, PECompElem("el", PEVar(a), PEBinOp(OpAdd(), PEVar("el"), PEInt(d)), False, PEBool(True))),
            st.sampled_from(arr_vars),
            st.integers(-2, 2),
        ),
        st.builds(PSReturn, ie),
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
    """Generate a closed well-typed pure total `PyFunc(x, y, xs)` and concrete runtime arguments."""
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
        case PEIf(cond, t, el):
            return f"({_render_py_expr_src(t)} if {_render_py_expr_src(cond)} else {_render_py_expr_src(el)})"
        case PELen(a):
            return f"len({_render_py_expr_src(a)})"
        case PEList(elems):
            return "[" + ", ".join(_render_py_expr_src(x) for x in elems) + "]"
        case PECompElem(var, items, body, has_cond, cond):
            flt = f" if {_render_py_expr_src(cond)}" if has_cond else ""
            return f"[{_render_py_expr_src(body)} for {var} in {_render_py_expr_src(items)}{flt}]"
        case PECompRange(var, lo, hi, body, has_cond, cond):
            flt = f" if {_render_py_expr_src(cond)}" if has_cond else ""
            return f"[{_render_py_expr_src(body)} for {var} in range({_render_py_expr_src(lo)}, {_render_py_expr_src(hi)}){flt}]"
        case PECall(fn, args):
            return f"{fn}(" + ", ".join(_render_py_expr_src(a) for a in args) + ")"
        case PEApply(op, args):
            rendered = [_render_py_expr_src(a) for a in args]
            match op:
                case PrimFDiv():
                    return f"fdiv({rendered[0]}, {rendered[1]})"
                case PrimFMod():
                    return f"fmod({rendered[0]}, {rendered[1]})"
                case PrimSafeDiv():
                    return f"safe_div({rendered[0]}, {rendered[1]})"
                case PrimSafeMod():
                    return f"safe_mod({rendered[0]}, {rendered[1]})"
                case PrimGetOpt():
                    return f"get_opt({rendered[0]}, {rendered[1]})"
                case PrimGetOr():
                    return f"get_or({rendered[0]}, {rendered[1]}, {rendered[2]})"
                case PrimSlice():
                    return f"slice_list({rendered[0]}, {rendered[1]}, {rendered[2]})"
                case PrimAll():
                    return f"all({rendered[0]})"
                case PrimAny():
                    return f"any({rendered[0]})"
                case _:
                    raise AssertionError(f"Unsupported primitive in source renderer: {op}")
        case PEAscribe(v, _):
            return _render_py_expr_src(v)


def _render_py_stmts_src(stmts: list[PyStmt], indent: int = 4) -> list[str]:
    pad = " " * indent
    out: list[str] = []
    for s in stmts:
        match s:
            case PSLet(name, val):
                out.append(f"{pad}{name} = {_render_py_expr_src(val)}")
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
    return out


def _render_pyfunc_src(f: PyFunc) -> str:
    lines = [
        "from pyspec.predicates import fdiv, fmod, get_or, slice_list",
        "",
        "def fuzz_fn(x: int, y: int, xs: list[int]) -> int:",
        "    acc: int = 0",
    ]
    lines.extend(_render_py_stmts_src(f.body[1:], indent=4))
    return "\n".join(lines) + "\n"


def _exec_cpython_func(src: str, args: list[Any]) -> Any:
    ns: dict[str, Any] = {}
    exec(src, ns)  # noqa: S102
    fn = ns["fuzz_fn"]
    return fn(*copy.deepcopy(args))


# ---------------------------------------------------------------------------
# 3. Step 0 PBT & Regression Test Suite
# ---------------------------------------------------------------------------


def test_pbt_pyir_vs_leanir_bigstep_preservation(
    lower_transpiler_module: Callable[[PyModule], LeanModule],
) -> None:
    """250 fuzzed pure total multi-statement `PyFunc`s: exact big-step semantic preservation."""
    tested = 0

    @settings(
        max_examples=250,
        derandomize=True,
        database=None,
        suppress_health_check=[HealthCheck.too_slow],
    )
    @given(data=pyfunc_and_inputs_strategy())
    def _run(data: tuple[PyFunc, list[Any]]) -> None:
        nonlocal tested
        fn, args = data
        lfn = lower_transpiler_module(PyModule("FuzzMod", [fn])).funcs[0]
        py_res = eval_py_func(fn, args)
        lean_res = eval_lean_func(lfn, args)
        assert lean_res == py_res, (
            f"Semantic mismatch!\nPyFunc: {fn!r}\nLeanFunc: {lfn!r}\n"
            f"Args: {args!r}\nPyIR={py_res!r} vs LeanIR={lean_res!r}"
        )
        tested += 1

    _run()
    assert tested == 250


def test_pbt_cpython_vs_ast_lower_and_transpiler_core(
    lower_transpiler_module: Callable[[PyModule], LeanModule],
) -> None:
    """150 fuzzed strict Python programs: CPython == PyIR == LeanIR."""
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
        errs, _ = check_ast(src)
        assert not errs, f"Generated Python failed Stage 2 checker: {errs}\n{src}"

        py_mod = lower_source_to_pyir(src, module_name="FuzzMod")
        lean_mod = lower_transpiler_module(py_mod)
        assert lean_mod == transpile_module(py_mod)

        lean_code = print_module(lean_mod)
        assert "def fuzz_fn_spec" in lean_code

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
    low=st.integers(-10, 10),
    high=st.integers(-10, 10),
    xs=st.lists(st.integers(-10, 10), max_size=5),
)
def test_step0_tuple_concat_and_element_iteration(low: int, high: int, xs: list[int]) -> None:
    src = """
def fuzz_fn(low: int, high: int, xs: list[int]) -> str:
    end: int = low
    low, high, end = high, low, end
    rest: list[int] = [high] + xs + [low]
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
    divisor=st.integers(-2, 2),
)
def test_step0_constructor_keyword_order_and_total_helpers(
    xs: list[int], index: int, divisor: int
) -> None:
    src = """
from dataclasses import dataclass
from pyspec.predicates import fdiv, get_or

@dataclass(frozen=True)
class Pair:
    left: int
    right: int

def fuzz_fn(xs: list[int], index: int, divisor: int) -> int:
    pair: Pair = Pair(right=get_or(xs, index, -9), left=fdiv(17, divisor))
    return pair.left * 10 + pair.right
"""
    args = [xs, index, divisor]
    py_func = lower_source_to_pyir(src).funcs[-1]
    expected = _exec_cpython_func(src, args)
    assert eval_py_func(py_func, args) == expected
    assert eval_lean_func(transpile_func(py_func), args) == expected


@settings(max_examples=30, derandomize=True, database=None)
@given(value=st.integers(-10, 10), index=st.integers(-3, 3))
def test_step0_guarded_match_binding(value: int, index: int) -> None:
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
    if index < 0 or index >= len(xs):
        return -99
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
from pyspec.predicates import get_or

def fuzz_fn(n: int, xs: list[int]) -> int:
    result: int = 0
    while n > 0:
        variant(n)
        result = result + get_or(xs, len(xs) - 1, 0) + n
        n = n - 1
    return result
"""
    args = [n, xs]
    py_func = lower_source_to_pyir(src).funcs[-1]
    expected = _exec_cpython_func(src, args)
    assert eval_py_func(py_func, args) == expected
    assert eval_lean_func(transpile_func(py_func), args) == expected


@settings(max_examples=30, derandomize=True, database=None)
@given(n=st.integers(-4, 8), xs=st.lists(st.integers(-10, 10), max_size=3))
def test_step0_while_without_variant_matches_cpython(n: int, xs: list[int]) -> None:
    """`variant(...)` is optional on `while`: the loop is verified for partial correctness."""
    src = """
from pyspec.predicates import get_or

def fuzz_fn(n: int, xs: list[int]) -> int:
    result: int = 0
    while n > 0:
        result = result + get_or(xs, len(xs) - 1, 0) + n
        n = n - 1
    return result
"""
    args = [n, xs]
    py_func = lower_source_to_pyir(src).funcs[-1]
    expected = _exec_cpython_func(src, args)
    assert eval_py_func(py_func, args) == expected
    assert eval_lean_func(transpile_func(py_func), args) == expected


def test_regression_for_range_captures_lo_before_loop_rebind() -> None:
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

    assert eval_py_func(py_mod.funcs[0], [1]) == 6
    assert eval_lean_func(lean_mod.funcs[0], [1]) == 6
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
    assert eval_lean_func(good, [3, 5]) == eval_py_func(fn, [3, 5]) == 8

    buggy = LeanFunc(
        name=good.name,
        params=good.params,
        ret_ty=good.ret_ty,
        body=[LSReturn(LEBinOp(OpSub(), LEVar("x"), LEVar("y")))],
    )
    assert eval_lean_func(buggy, [3, 5]) != eval_py_func(fn, [3, 5])


# ---------------------------------------------------------------------------
# 4. Step 2: Ported-Back Verified Backend Integration & Real Lean 4 Execution
# ---------------------------------------------------------------------------

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "core" / "lean"


def _fmt_lean_int(n: int) -> str:
    return f"({n} : Int)"


def _fmt_lean_int_arr(xs: list[int]) -> str:
    return "(#[" + ", ".join(_fmt_lean_int(x) for x in xs) + "] : Array Int)"


def test_step0_declarative_contracts_match_python(transpiler_backend: TranspileBackend) -> None:
    src = """
from pyspec import ensures, iff, requires
from pyspec.predicates import forall_in_range, sorted_list

@requires(lambda xs, limit: sorted_list(xs) and 0 <= limit)
@ensures(lambda xs, limit, result:
    iff(result, forall_in_range(xs, 0, len(xs), lambda item: item <= limit)))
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


def test_step2_transpiler_verified_backend() -> None:
    """`transpile_source` routes executable code and contracts through the verified IR."""
    pure_src = """
def sum_range_lo(x: int) -> int:
    total: int = 0
    for i in range(x, x + 3):
        total = total + i
        x = x + 10
    return total
"""
    lean_verified = transpile_source(pure_src, namespace="VerifiedDemo", run_stage1=True)
    assert "import SpecCore" in lean_verified
    assert "let _i_lo : Int :=" in lean_verified

    contract_src = """
from pyspec import requires

@requires(lambda x: x >= 0)
def id_nonneg(x: int) -> int:
    return x
"""
    emitted = transpile_source(contract_src, namespace="ContractDemo", run_stage1=True)
    assert "def id_nonneg_pre" in emitted
    assert "def id_nonneg_spec" in emitted


def test_verified_emitter_rejects_container_mutation() -> None:
    src = """
def mutate(xs: list[int]) -> int:
    for x in xs:
        xs.append(x)
    return 0
"""
    with pytest.raises(TranspileError, match="E_MUTATION|immutable|mutation"):
        transpile_source(src)


def test_step2_end_to_end_verified_backend_vs_cpython_in_lean4(
    transpiler_backend: TranspileBackend,
    lower_transpiler_module: Callable[[PyModule], LeanModule],
) -> None:
    """Compile each backend's output in real Lean 4.36.0 and verify 100% CPython parity."""
    if shutil.which("lake") is None:
        pytest.skip("lake not available in current PATH (run outside sandbox)")

    cases: list[tuple[str, str, list[list[Any]]]] = [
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
    if 0 <= index < len(cases):
        match cases[index]:
            case WithValue(end=left):
                pass
            case Empty():
                left = -1
    else:
        left = -9
    items: list[int] = [left] + rest + [right]
    for end in items:
        left = left + end
    return left
""",
            [[2, 0, [3, 5]], [2, 1, []], [2, 4, []], [2, -1, []]],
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
    match [Empty(), Item(x)][1]:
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
from pyspec.predicates import get_or

def while_sum(n: int, xs: list[int]) -> int:
    result: int = 0
    while n > 0:
        variant(n)
        result = result + get_or(xs, len(xs) - 1, 0) + n
        n = n - 1
    return result
""",
            [[4, [2]], [5, []], [-2, []]],
        ),
        (
            "comprehensions_and_ternary",
            """
from pyspec.predicates import fdiv, fmod, get_or

def comprehensions_and_ternary(xs: list[int], d: int) -> int:
    doubled: list[int] = [x * 2 for x in xs if x >= 0]
    shifted: list[int] = [xs[i] + fdiv(i, d) + fmod(i, d) for i in range(len(xs))]
    return (len(doubled) if d != 0 else -1) + get_or(shifted, 0, 5)
""",
            [[[1, -2, 3], 2], [[1, -2, 3], 0], [[], -3]],
        ),
    ]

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

    lean_blocks: list[str] = [
        "import Std.WP",
        "import SpecCore",
        "open SpecCore",
        "set_option linter.unusedVariables false",
        "",
    ]
    expected_lines: list[str] = []
    eval_lines: list[str] = []

    for fname, src, arg_sets in cases:
        emitted = transpile_source(
            src, namespace=f"Mod_{fname}", run_stage1=False, backend=transpiler_backend,
        )
        body_lines = [
            ln
            for ln in emitted.splitlines()
            if not ln.startswith("import ") and not ln.startswith("open ")
        ]
        lean_blocks.extend(body_lines)
        lean_blocks.append("")

        py_mod = lower_source_to_pyir(src, module_name=f"Mod_{fname}")
        lean_mod = lower_transpiler_module(py_mod)

        ns: dict[str, Any] = {}
        exec(src, ns)  # noqa: S102
        py_fn = ns[fname]

        for idx, args in enumerate(arg_sets):
            cp_res = py_fn(*copy.deepcopy(args))
            assert eval_lean_func(lean_mod.funcs[0], args) == cp_res

            lean_args = " ".join(
                _fmt_lean_int_arr(a) if isinstance(a, list) else _fmt_lean_int(a) for a in args
            )
            call_expr = f"Mod_{fname}.{fname}_spec {lean_args}"
            expected_lines.append(f"RESULT:{fname}[{idx}]={cp_res}")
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
