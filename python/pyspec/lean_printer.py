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
    LEApply,
    LEArray,
    LEAscribe,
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
    LSForElem,
    LSForRange,
    LSIf,
    LSMatch,
    LSPush,
    LSReturn,
    LSThrow,
    LSWhile,
    LTArray,
    LTBool,
    LTExcept,
    LTInt,
    LTNamed,
    LTOption,
    LTPair,
    LTStr,
    LTUnit,
    LeanDataDecl,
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
    PurePrimitive,
    PyBinOp,
    PyPattern,
    PyCmpOp,
    PyErrKind,
    UnNeg,
    UnNot,
)


LEAN_RESERVED_KEYWORDS: frozenset[str] = frozenset(
    {
        "abbrev",
        "axiom",
        "break",
        "by",
        "class",
        "coinductive",
        "continue",
        "decreasing_by",
        "def",
        "deriving",
        "do",
        "else",
        "end",
        "example",
        "exists",
        "export",
        "extends",
        "for",
        "forall",
        "from",
        "fun",
        "have",
        "if",
        "import",
        "in",
        "inductive",
        "infix",
        "infixl",
        "infixr",
        "instance",
        "lemma",
        "let",
        "macro",
        "match",
        "mut",
        "mutual",
        "namespace",
        "noncomputable",
        "notation",
        "opaque",
        "open",
        "partial",
        "postfix",
        "prefix",
        "private",
        "protected",
        "rec",
        "return",
        "section",
        "set_option",
        "show",
        "structure",
        "syntax",
        "termination_by",
        "then",
        "theorem",
        "universe",
        "unsafe",
        "variable",
        "where",
        "while",
        "with",
    }
)


def _ident(name: str) -> str:
    if name in LEAN_RESERVED_KEYWORDS or name in {"_", "Prop", "Type", "Sort", "true", "false"}:
        return f"«{name}»"
    return name


def _qualified(name: str) -> str:
    return ".".join(_ident(part) for part in name.split("."))


def _nested_array_termination(param: str) -> list[str]:
    """Prove recursive descent through a typed pair of a pattern and a statement array."""
    return [
        f"termination_by sizeOf ({param})",
        "decreasing_by",
        "  all_goals first",
        "    | (decreasing_trivial; done)",
        "    | (simp_wf",
        "       have pairSize : sizeOf arm.2 < sizeOf arms := by",
        "         have h := Array.sizeOf_lt_of_mem (show arm ∈ arms from by assumption)",
        "         cases arm",
        "         simp +arith at *",
        "         omega",
        "       simp +zetaDelta at *",
        "       grind only [→ Array.sizeOf_lt_of_mem])",
    ]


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
            return _qualified(name)
        case LTPair(left, right):
            return f"({print_type(left)} × {print_type(right)})"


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
            return _ident(name)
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
            return _application(_qualified(fn), [print_expr(arg) for arg in args])
        case LEApply(op, args):
            return _print_primitive(op, [print_expr(arg) for arg in args])
        case LEAscribe(value, ty):
            return f"({print_expr(value)} : {print_type(ty)})"


def _application(fn: str, args: list[str]) -> str:
    if not args:
        return fn
    return f"({fn} " + " ".join(f"({arg})" for arg in args) + ")"


def _print_primitive(op: PurePrimitive, args: list[str]) -> str:
    match op:
        case PrimTuple():
            if not args:
                return "()"
            if len(args) == 1:
                return f"({args[0]}, ())"
            return "(" + ", ".join(args) + ")"
        case PrimTupleGet(index, arity):
            steps = ".2" * index
            if index != arity - 1 or arity == 1:
                steps += ".1"
            return f"({args[0]}){steps}"
        case PrimCtor(name, order):
            return _application(_qualified(name), [args[i] for i in order])
        case PrimField(name, _):
            return f"({args[0]}).{_ident(name)}"
        case PrimConcat():
            return f"(({args[0]}) ++ ({args[1]}))"
        case PrimStrInt():
            return f"(toString ({args[0]}))"
        case PrimStrBool():
            return f'(if {args[0]} then "True" else "False")'
        case PrimSome():
            return f"(some ({args[0]}))"
        case PrimUnit():
            return "()"
        case PrimLiteralIndex(index):
            return f"((({args[0]})[{index}]?).get (by simp))"


def _pattern_names(pat: PyPattern) -> set[str]:
    match pat:
        case PatCapture(name):
            return {name}
        case PatAs(pattern, name):
            return _pattern_names(pattern) | {name}
        case PatCtor(_, patterns) | PatOr(patterns):
            return set().union(*(_pattern_names(p) for p in patterns))
        case _:
            return set()


def _print_pattern(pat: PyPattern, rename: dict[str, str]) -> str:
    match pat:
        case PatWildcard():
            return "_"
        case PatCapture(name):
            return rename.get(name, _ident(name))
        case PatAs(pattern, name):
            return f"{rename.get(name, _ident(name))}@({_print_pattern(pattern, rename)})"
        case PatInt(value):
            return str(value) if value >= 0 else f"({value})"
        case PatBool(value):
            return "true" if value else "false"
        case PatStr(value):
            return print_expr(LEStr(value))
        case PatNone():
            return "none"
        case PatCtor(name, patterns):
            args = [_print_pattern(child, rename) for child in patterns]
            return _application(_qualified(name), args)
        case PatOr(patterns):
            return " | ".join(_print_pattern(child, rename) for child in patterns)


def _print_monadic_op(op: LeanMonadicOp) -> str:
    match op:
        case MOPyDiv(left, right):
            return f"pyDiv ({print_expr(left)}) ({print_expr(right)})"
        case MOPyMod(left, right):
            return f"pyMod ({print_expr(left)}) ({print_expr(right)})"
        case MOPyGet(arr, index):
            return f"pyGet ({print_expr(arr)}) ({print_expr(index)})"
        case MOPySet(arr, index, val):
            return f"pySet {_ident(arr)} ({print_expr(index)}) ({print_expr(val)})"


def _print_stmts(stmts: list[LeanStmt], indent: int, defined: set[str]) -> list[str]:
    pad = " " * indent
    out: list[str] = []
    for s in stmts:
        match s:
            case LSBind(target, op):
                if isinstance(op, MOPySet):
                    out.append(f"{pad}{_ident(target)} ← {_print_monadic_op(op)}")
                else:
                    defined.add(target)
                    out.append(f"{pad}let {_ident(target)} ← {_print_monadic_op(op)}")
            case LSAssign(name, val):
                if name in defined:
                    out.append(f"{pad}{_ident(name)} := {print_expr(val)}")
                else:
                    defined.add(name)
                    out.append(f"{pad}let mut {_ident(name)} := {print_expr(val)}")
            case LSPush(arr, val):
                out.append(f"{pad}{_ident(arr)} := {_ident(arr)}.push ({print_expr(val)})")
            case LSBool(target, skip_value, left, right_stmts, right):
                defined.add(target)
                out.append(f"{pad}let {_ident(target)} ← do")
                if skip_value:
                    out.append(f"{pad}  if {print_expr(left)} then")
                    out.append(f"{pad}    pure true")
                    out.append(f"{pad}  else")
                else:
                    out.append(f"{pad}  if !({print_expr(left)}) then")
                    out.append(f"{pad}    pure false")
                    out.append(f"{pad}  else")
                out.extend(_print_stmts(right_stmts, indent + 4, set(defined)))
                out.append(f"{pad}    pure {print_expr(right)}")
            case LSIf(cond, then_body, else_body):
                out.append(f"{pad}if {print_expr(cond)} then")
                out.extend(_print_stmts(then_body, indent + 2, set(defined)) or [f"{pad}  pure ()"])
                if else_body:
                    out.append(f"{pad}else")
                    out.extend(
                        _print_stmts(else_body, indent + 2, set(defined)) or [f"{pad}  pure ()"]
                    )
            case LSForRange(var, lo, hi, body):
                lo_var = f"_{var}_lo" if f"_{var}_lo" not in defined else f"«range {var} lower»"
                off = f"_{var}_off" if f"_{var}_off" not in defined else f"«range {var} offset»"
                out.append(f"{pad}let {lo_var} : Int := ({print_expr(lo)})")
                out.append(
                    f"{pad}for {off} in [0:Int.toNat (({print_expr(hi)}) - {lo_var})] do"
                )
                if var in defined:
                    bind = f"{_ident(var)} :="
                else:
                    mutable = "mut " if var in _mutated_vars(body) else ""
                    bind = f"let {mutable}{_ident(var)} : Int :="
                out.append(f"{pad}  {bind} {lo_var} + ({off} : Int)")
                out.extend(_print_stmts(body, indent + 2, set(defined) | {var}) or [f"{pad}  pure ()"])
            case LSForElem(var, items, body):
                if var in defined or var in _mutated_vars(body):
                    elem = f"«element {var}»"
                    out.append(f"{pad}for {elem} in {print_expr(items)} do")
                    bind = f"{_ident(var)} :=" if var in defined else f"let mut {_ident(var)} :="
                    out.append(f"{pad}  {bind} {elem}")
                else:
                    out.append(f"{pad}for {_ident(var)} in {print_expr(items)} do")
                out.extend(_print_stmts(body, indent + 2, set(defined) | {var}) or [f"{pad}  pure ()"])
            case LSMatch(subject, arms):
                out.append(f"{pad}match {print_expr(subject)} with")
                for pattern, body in arms:
                    captures = _pattern_names(pattern)
                    rebind = captures & (defined | _mutated_vars(body))
                    rename = {name: f"«capture {name}»" for name in rebind}
                    out.append(f"{pad}| {_print_pattern(pattern, rename)} =>")
                    arm_lines: list[str] = []
                    for name in sorted(rebind):
                        bind = f"{_ident(name)} :=" if name in defined else f"let mut {_ident(name)} :="
                        arm_lines.append(f"{pad}  {bind} {rename[name]}")
                    arm_lines.extend(_print_stmts(body, indent + 2, set(defined) | captures))
                    out.extend(arm_lines or [f"{pad}  pure ()"])
            case LSWhile(checks, cond, ranks, measure, body):
                if checks or ranks:
                    raise ValueError("A while condition and its measure must be total")
                out.append(f"{pad}while {print_expr(cond)}")
                out.append(f"{pad}  decreasing Int.toNat ({print_expr(measure)})")
                out.append(f"{pad}do")
                out.extend(_print_stmts(body, indent + 2, set(defined)) or [f"{pad}  pure ()"])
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
            case LSForRange(var, _, _, body) | LSForElem(var, _, body):
                mutated.add(var)
                mutated |= _mutated_vars(body)
            case LSWhile(_, _, _, _, body):
                mutated |= _mutated_vars(body)
            case LSMatch(_, arms):
                for pat, body in arms:
                    mutated |= _pattern_names(pat) | _mutated_vars(body)
            case LSReturn(_) | LSThrow(_):
                pass
    return mutated


def print_func(f: LeanFunc) -> str:
    params = " ".join(f"({_ident(p.name)} : {print_type(p.ty)})" for p in f.params)
    ret = print_type(f.ret_ty)
    head = "do" if f.is_fallible else "Id.run do"
    defined = {p.name for p in f.params}
    mutated = _mutated_vars(f.body)
    lines = [f"def {_ident(f.name + '_spec')} {params} : {ret} := {head}"]
    for p in f.params:
        if p.name in mutated:
            lines.append(f"  let mut {_ident(p.name)} := {_ident(p.name)}")
    lines.extend(_print_stmts(f.body, 2, defined))
    if f.variants:
        ((binds, measure),) = f.variants
        if binds:
            raise ValueError("A function variant must be total")
        lines.append(f"termination_by Int.toNat ({print_expr(measure)})")
        lines.extend([
            "decreasing_by",
            "  all_goals",
            "    try simp only [decide_eq_true_eq] at *",
            "    try simp only [Array.size_push] at *",
            "    omega",
        ])
    return "\n".join(lines)


def _print_data(data: LeanDataDecl) -> str:
    name = _ident(data.name)
    if data.is_sum:
        lines = [f"inductive {name} where"]
        for ctor in data.constructors:
            fields = "".join(f" ({_ident(f.name)} : {print_type(f.ty)})" for f in ctor.fields)
            lines.append(f"  | {_ident(ctor.name)}{fields}")
    else:
        lines = [f"structure {name} where"]
        lines.extend(
            f"  {_ident(f.name)} : {print_type(f.ty)}"
            for f in data.constructors[0].fields
        )
    lines.append("  deriving Repr, DecidableEq" if data.derives_decidable_eq else "  deriving Repr, BEq")
    return "\n".join(lines)


def _has_while(stmts: list[LeanStmt]) -> bool:
    for s in stmts:
        match s:
            case LSWhile():
                return True
            case LSIf(_, then_body, else_body):
                if _has_while(then_body) or _has_while(else_body):
                    return True
            case LSForRange(_, _, _, body) | LSForElem(_, _, body):
                if _has_while(body):
                    return True
            case LSMatch(_, arms):
                if any(_has_while(body) for _, body in arms):
                    return True
    return False


def print_module(m: LeanModule) -> str:
    intrinsic = any(_has_while(f.body) for f in m.funcs)
    parts = ["import Std.WP", "import SpecCore"] if intrinsic else ["import SpecCore"]
    if m.imports_pycompat:
        parts.append("import PyCompat")
    parts.append("")
    if intrinsic:
        parts.extend(["set_option experimental.intrinsic true", ""])
    if m.name:
        parts.append(f"namespace {_qualified(m.name)}")
        parts.append("")
    opens = "SpecCore PyCompat" if m.imports_pycompat else "SpecCore"
    parts.append(f"open {opens}")
    for data in m.data:
        parts.extend(["", _print_data(data)])
    for f in m.funcs:
        parts.extend(["", print_func(f)])
        if m.name == "GeneratedSpecs.TranspilerCore" and f.name in {
            "stmt_is_fallible", "stmt_uses_pycompat", "lower_stmt",
        }:
            parts.extend(_nested_array_termination("s"))
    if m.name:
        parts.append("")
        parts.append(f"end {_qualified(m.name)}")
    return "\n".join(parts) + "\n"
