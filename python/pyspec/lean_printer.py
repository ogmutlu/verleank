"""Thin mechanical pretty-printer rendering verified `LeanIR` into Lean 4.36.0 source code."""

from __future__ import annotations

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
    LSForRange,
    LSIf,
    LSPush,
    LSReturn,
    LSThrow,
    LTArray,
    LTBool,
    LTExcept,
    LTInt,
    LTNamed,
    LTOption,
    LTStr,
    LTUnit,
    LeanExpr,
    LeanFunc,
    LeanModule,
    LeanMonadicOp,
    LeanStmt,
    LeanType,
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
    PyBinOp,
    PyCmpOp,
    PyErrKind,
    UnNeg,
    UnNot,
)


def print_type(t: LeanType) -> str:
    match t:
        case LTInt():
            return "Int"
        case LTBool():
            return "Bool"
        case LTStr():
            return "String"
        case LTUnit():
            return "Unit"
        case LTArray(elem):
            return f"Array ({print_type(elem)})"
        case LTOption(elem):
            return f"Option ({print_type(elem)})"
        case LTExcept(elem):
            return f"Except PyError ({print_type(elem)})"
        case LTNamed(name):
            return name


def _print_binop(op: PyBinOp) -> str:
    match op:
        case OpAdd():
            return "+"
        case OpSub():
            return "-"
        case OpMul():
            return "*"
        case OpAnd():
            return "&&"
        case OpOr():
            return "||"
        case OpFloorDiv() | OpMod():
            raise ValueError("Fallible OpFloorDiv/OpMod must be lowered via MOPyDiv/MOPyMod.")


def _print_err(err: PyErrKind) -> str:
    match err:
        case ErrIndex():
            return "PyError.indexError"
        case ErrZeroDiv():
            return "PyError.zeroDivisionError"
        case ErrValue():
            return "PyError.valueError"
        case ErrKey():
            return "PyError.keyError"


def print_expr(e: LeanExpr) -> str:
    match e:
        case LEInt(v):
            return f"({v} : Int)" if v < 0 else str(v)
        case LEBool(b):
            return "true" if b else "false"
        case LEStr(s):
            escaped = s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
            return f'"{escaped}"'
        case LENone():
            return "none"
        case LEVar(name):
            return name
        case LEBinOp(op, left, right):
            return f"({print_expr(left)} {_print_binop(op)} {print_expr(right)})"
        case LEUnOp(op, operand):
            match op:
                case UnNeg():
                    return f"(-({print_expr(operand)}))"
                case UnNot():
                    return f"(!({print_expr(operand)}))"
        case LECmp(op, left, right):
            ls = print_expr(left)
            rs = print_expr(right)
            match op:
                case CmpEq():
                    return f"(({ls}) == ({rs}))"
                case CmpNe():
                    return f"(({ls}) != ({rs}))"
                case CmpLt():
                    return f"(decide (({ls}) < ({rs})))"
                case CmpLe():
                    return f"(decide (({ls}) ≤ ({rs})))"
                case CmpGt():
                    return f"(decide (({ls}) > ({rs})))"
                case CmpGe():
                    return f"(decide (({ls}) ≥ ({rs})))"
        case LEPySlice(arr, has_lo, lo, has_hi, hi):
            lo_s = f"(some ({print_expr(lo)}))" if has_lo else "none"
            hi_s = f"(some ({print_expr(hi)}))" if has_hi else "none"
            return f"(pySlice ({print_expr(arr)}) {lo_s} {hi_s})"
        case LESizeInt(arr):
            return f"(({print_expr(arr)}).size : Int)"
        case LEArray(elems):
            return "#[" + ", ".join(print_expr(x) for x in elems) + "]"
        case LECall(fn, args):
            if not args:
                return fn
            return f"({fn} " + " ".join(f"({print_expr(a)})" for a in args) + ")"


def _print_monadic_op(op: LeanMonadicOp) -> str:
    match op:
        case MOPyDiv(left, right):
            return f"pyDiv ({print_expr(left)}) ({print_expr(right)})"
        case MOPyMod(left, right):
            return f"pyMod ({print_expr(left)}) ({print_expr(right)})"
        case MOPyGet(arr, index):
            return f"pyGet ({print_expr(arr)}) ({print_expr(index)})"
        case MOPySet(arr, index, val):
            return f"pySet {arr} ({print_expr(index)}) ({print_expr(val)})"


def _print_stmts(stmts: list[LeanStmt], indent: int, defined: set[str]) -> list[str]:
    pad = " " * indent
    out: list[str] = []
    for s in stmts:
        match s:
            case LSBind(target, op):
                if isinstance(op, MOPySet):
                    out.append(f"{pad}{target} ← {_print_monadic_op(op)}")
                else:
                    defined.add(target)
                    out.append(f"{pad}let {target} ← {_print_monadic_op(op)}")
            case LSAssign(name, val):
                if name in defined:
                    out.append(f"{pad}{name} := {print_expr(val)}")
                else:
                    defined.add(name)
                    out.append(f"{pad}let mut {name} := {print_expr(val)}")
            case LSPush(arr, val):
                out.append(f"{pad}{arr} := {arr}.push ({print_expr(val)})")
            case LSIf(cond, then_body, else_body):
                out.append(f"{pad}if {print_expr(cond)} then")
                out.extend(_print_stmts(then_body, indent + 2, set(defined)) or [f"{pad}  pure ()"])
                if else_body:
                    out.append(f"{pad}else")
                    out.extend(
                        _print_stmts(else_body, indent + 2, set(defined)) or [f"{pad}  pure ()"]
                    )
            case LSForRange(var, lo, hi, body):
                lo_var = f"_{var}_lo"
                off = f"_{var}_off"
                out.append(f"{pad}let {lo_var} : Int := ({print_expr(lo)})")
                out.append(
                    f"{pad}for {off} in [0:Int.toNat (({print_expr(hi)}) - {lo_var})] do"
                )
                out.append(f"{pad}  let {var} : Int := {lo_var} + ({off} : Int)")
                out.extend(_print_stmts(body, indent + 2, set(defined) | {var}) or [f"{pad}  pure ()"])
            case LSReturn(val):
                out.append(f"{pad}return {print_expr(val)}")
            case LSThrow(err):
                out.append(f"{pad}throw {_print_err(err)}")
    return out


def _mutated_vars(stmts: list[LeanStmt]) -> set[str]:
    mutated: set[str] = set()
    for s in stmts:
        match s:
            case LSAssign(name, _):
                mutated.add(name)
            case LSPush(arr, _):
                mutated.add(arr)
            case LSBind(target, op):
                if isinstance(op, MOPySet):
                    mutated.add(target)
            case LSIf(_, then_body, else_body):
                mutated |= _mutated_vars(then_body)
                mutated |= _mutated_vars(else_body)
            case LSForRange(_, _, _, body):
                mutated |= _mutated_vars(body)
            case LSReturn(_) | LSThrow(_):
                pass
    return mutated


def print_func(f: LeanFunc) -> str:
    params = " ".join(f"({p.name} : {print_type(p.ty)})" for p in f.params)
    ret = print_type(f.ret_ty)
    head = "do" if f.is_fallible else "Id.run do"
    defined = {p.name for p in f.params}
    mutated = _mutated_vars(f.body)
    lines = [f"def {f.name}_spec {params} : {ret} := {head}"]
    for p in f.params:
        if p.name in mutated:
            lines.append(f"  let mut {p.name} := {p.name}")
    lines.extend(_print_stmts(f.body, 2, defined))
    return "\n".join(lines)


def print_module(m: LeanModule) -> str:
    parts: list[str] = ["import SpecCore"]
    if m.imports_pycompat:
        parts.append("import PyCompat")
    parts.append("")
    if m.name:
        parts.append(f"namespace {m.name}")
        parts.append("")
    opens = "SpecCore PyCompat" if m.imports_pycompat else "SpecCore"
    parts.append(f"open {opens}")
    for f in m.funcs:
        parts.append("")
        parts.append(print_func(f))
    if m.name:
        parts.append("")
        parts.append(f"end {m.name}")
    return "\n".join(parts) + "\n"
