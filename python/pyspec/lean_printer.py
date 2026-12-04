"""Thin mechanical pretty-printer rendering verified `LeanIR` into Lean 4.36.0 source code."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import fields, is_dataclass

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
    LTProp,
    LTStr,
    LTUnit,
    LeanDataDecl,
    LeanExpr,
    LeanFunc,
    LeanLogicDecl,
    LeanParam,
    LogicArm,
    LogicBind,
    LogicBool,
    LogicCall,
    LogicExpr,
    LogicInt,
    LogicMatch,
    LogicName,
    LogicOp,
    LogicStr,
    lower_type,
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
    PrimDecide,
    PrimOptionToInt,
    PrimProvenIndex,
    PrimToNat,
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


def _lean_ident(name: str) -> str:
    if name in LEAN_RESERVED_KEYWORDS or name in {"_", "Prop", "Type", "Sort", "true", "false"}:
        return f"«{name}»"
    return name


def _qualified(name: str) -> str:
    return ".".join(_lean_ident(part) for part in name.split("."))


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
        case LTProp():
            return "Prop"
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
            return _lean_ident(name)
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
            return f"({args[0]}).{_lean_ident(name)}"
        case PrimConcat():
            return f"(({args[0]}) ++ ({args[1]}))"
        case PrimStrInt():
            return f"(toString ({args[0]}))"
        case PrimStrBool():
            return f'(if {args[0]} then "True" else "False")'
        case PrimSome():
            return f"(some ({args[0]}))"
        case PrimToNat():
            return f"(Int.toNat ({args[0]}))"
        case PrimOptionToInt():
            return f"(({args[0]}).map (fun n => (n : Int)))"
        case PrimDecide():
            return f"(decide ({args[0]}))"
        case PrimProvenIndex():
            arr, idx = args
            return (
                f"((({arr})[Int.toNat ({idx})]?).get "
                f"(by have hi : Int.toNat ({idx}) < ({arr}).size := "
                "(by simp_all only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega); simp [hi]))"
            )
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
            return rename.get(name, _lean_ident(name))
        case PatAs(pattern, name):
            return f"{rename.get(name, _lean_ident(name))}@({_print_pattern(pattern, rename)})"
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
            return f"pySet {_lean_ident(arr)} ({print_expr(index)}) ({print_expr(val)})"


def _uses_proven_index(value: object) -> bool:
    if isinstance(value, LEApply) and isinstance(value.op, PrimProvenIndex):
        return True
    if isinstance(value, (tuple, list)):
        return any(_uses_proven_index(item) for item in value)
    if is_dataclass(value):
        return any(_uses_proven_index(getattr(value, f.name)) for f in fields(value))
    return False


def _print_stmts(stmts: list[LeanStmt], indent: int, defined: set[str]) -> list[str]:
    pad = " " * indent
    out: list[str] = []
    for s in stmts:
        match s:
            case LSBind(target, op):
                if isinstance(op, MOPySet):
                    out.append(f"{pad}{_lean_ident(target)} ← {_print_monadic_op(op)}")
                else:
                    defined.add(target)
                    out.append(f"{pad}let {_lean_ident(target)} ← {_print_monadic_op(op)}")
            case LSAssign(name, val):
                if name in defined:
                    out.append(f"{pad}{_lean_ident(name)} := {print_expr(val)}")
                else:
                    defined.add(name)
                    out.append(f"{pad}let mut {_lean_ident(name)} := {print_expr(val)}")
            case LSPush(arr, val):
                out.append(f"{pad}{_lean_ident(arr)} := {_lean_ident(arr)}.push ({print_expr(val)})")
            case LSBool(target, skip_value, left, right_stmts, right):
                defined.add(target)
                out.append(f"{pad}let {_lean_ident(target)} ← do")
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
                fact = "«index bounds» : " if _uses_proven_index((then_body, else_body)) else ""
                out.append(f"{pad}if {fact}{print_expr(cond)} then")
                out.extend(_print_stmts(then_body, indent + 2, set(defined)) or [f"{pad}  pure ()"])
                if else_body:
                    out.append(f"{pad}else")
                    out.extend(
                        _print_stmts(else_body, indent + 2, set(defined)) or [f"{pad}  pure ()"]
                    )
            case LSForRange(var, lo, hi, body):
                if isinstance(lo, LEInt) and lo.value == 0:
                    off = f"_{var}_nat" if f"_{var}_nat" not in defined else f"«range {var} offset»"
                    bound = print_expr(hi)
                    value = f"({off} : Int)"
                else:
                    lo_var = f"_{var}_lo" if f"_{var}_lo" not in defined else f"«range {var} lower»"
                    off = f"_{var}_off" if f"_{var}_off" not in defined else f"«range {var} offset»"
                    out.append(f"{pad}let {lo_var} : Int := ({print_expr(lo)})")
                    bound = f"({print_expr(hi)}) - {lo_var}"
                    value = f"{lo_var} + ({off} : Int)"
                out.append(f"{pad}for {off} in [0:Int.toNat ({bound})] do")
                if var in defined:
                    bind = f"{_lean_ident(var)} :="
                else:
                    mutable = "mut " if var in _mutated_vars(body) else ""
                    bind = f"let {mutable}{_lean_ident(var)} : Int :="
                out.append(f"{pad}  {bind} {value}")
                out.extend(_print_stmts(body, indent + 2, set(defined) | {var}) or [f"{pad}  pure ()"])
            case LSForElem(var, items, body):
                if var in defined or var in _mutated_vars(body):
                    elem = f"«element {var}»"
                    out.append(f"{pad}for {elem} in {print_expr(items)} do")
                    bind = f"{_lean_ident(var)} :=" if var in defined else f"let mut {_lean_ident(var)} :="
                    out.append(f"{pad}  {bind} {elem}")
                else:
                    out.append(f"{pad}for {_lean_ident(var)} in {print_expr(items)} do")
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
                        bind = f"{_lean_ident(name)} :=" if name in defined else f"let mut {_lean_ident(name)} :="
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
    params = " ".join(f"({_lean_ident(p.name)} : {print_type(p.ty)})" for p in f.params)
    ret = print_type(f.ret_ty)
    head = "do" if f.is_fallible else "Id.run do"
    defined = {p.name for p in f.params}
    mutated = _mutated_vars(f.body)
    name = _lean_ident(f.emitted_name or f"{f.name}_spec")
    lines = _doc(f.doc)
    if not f.is_fallible and not f.variants and len(f.body) == 1 and isinstance(f.body[0], LSReturn):
        lines.extend([f"def {name} {params} : {ret} :=", f"  {print_expr(f.body[0].val)}"])
        return "\n".join(lines)
    lines.append(f"def {name} {params} : {ret} := {head}")
    for p in f.params:
        if p.name in mutated:
            lines.append(f"  let mut {_lean_ident(p.name)} := {_lean_ident(p.name)}")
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
    name = _lean_ident(data.name)
    if data.is_sum:
        lines = [f"inductive {name} where"]
        for ctor in data.constructors:
            fields = "".join(f" ({_lean_ident(f.name)} : {print_type(f.ty)})" for f in ctor.fields)
            lines.append(f"  | {_lean_ident(ctor.name)}{fields}")
    else:
        lines = [f"structure {name} where"]
        lines.extend(
            f"  {_lean_ident(f.name)} : {print_type(f.ty)}"
            for f in data.constructors[0].fields
        )
    lines.append("  deriving Repr, DecidableEq" if data.derives_decidable_eq else "  deriving Repr, BEq")
    return "\n".join([*_doc(data.doc), *lines])


_LOGIC_INFIX = {
    "and": "∧", "or": "∨", "implies": "→", "iff": "↔",
    "eq": "=", "ne": "≠", "lt": "<", "le": "≤", "gt": ">", "ge": "≥",
    "add": "+", "sub": "-", "mul": "*", "concat": "++", "mem": "∈", "not_mem": "∉",
}


def _doc(doc: str) -> list[str]:
    if not doc:
        return []
    cleaned = doc.replace("/-", "/ -").replace("-/", "- /")
    if "\n" not in cleaned:
        return [f"/-- {cleaned} -/"]
    return ["/--", *cleaned.splitlines(), "-/"]


def _print_logic(expr: LogicExpr, indent: int = 2) -> str:
    match expr:
        case LogicName(name):
            return _qualified(name)
        case LogicInt(value):
            return print_expr(LEInt(value))
        case LogicStr(value):
            return print_expr(LEStr(value))
        case LogicBool(value, prop):
            if prop:
                return "True" if value else "False"
            return "true" if value else "false"
        case LogicCall(name, args):
            return _application(_qualified(name), [_print_logic(arg, indent) for arg in args])
        case LogicOp(kind, terms):
            args = [_print_logic(arg, indent) for arg in terms]
            if kind in _LOGIC_INFIX:
                if len(args) == 1:
                    return args[0]
                return "(" + f" {_LOGIC_INFIX[kind]} ".join(f"({a})" for a in args) + ")"
            match kind:
                case "none":
                    return "none"
                case "field":
                    return f"({args[0]}).{args[1]}"
                case "array":
                    return "#[" + ", ".join(args) + "]"
                case "tuple":
                    return _print_primitive(PrimTuple(), args)
                case "not":
                    return f"(¬ ({args[0]}))"
                case "bool_not":
                    return f"(!({args[0]}))"
                case "neg":
                    return f"(-({args[0]}))"
                case "len":
                    return f"(({args[0]}).size : Int)"
                case "int_cast":
                    return f"(({args[0]}) : Int)"
                case "option_int":
                    return _print_primitive(PrimOptionToInt(), args)
                case "index":
                    return f"(({args[0]})[Int.toNat ({args[1]})]!)"
                case "index_from_end":
                    return f"(({args[0]})[({args[0]}).size - {args[1]}]!)"
                case "slice":
                    return _application("pySlice", args)
                case "if":
                    return f"(if {args[0]} then {args[1]} else {args[2]})"
            raise ValueError(f"Unknown logical operation {kind!r}")
        case LogicBind(kind, params, typed, body):
            if typed:
                binder = " ".join(f"({_lean_ident(p.name)} : {print_type(lower_type(p.ty))})" for p in params)
            else:
                binder = " ".join(_lean_ident(p.name) for p in params)
            term = _print_logic(body, indent)
            if kind == "lambda":
                return f"(fun {binder} => {term})"
            quantifier = "∀" if kind == "forall" else "∃"
            return f"({quantifier} {binder}, {term})"
        case LogicMatch(subject, arms):
            pad = " " * indent
            cases = [f"(match {_print_logic(subject, indent)} with"]
            for arm in arms:
                if not isinstance(arm, LogicArm):
                    raise ValueError("A logical match requires structured arms")
                body = _print_logic(arm.body, indent + 2)
                cases.append(f"{pad}| {_print_pattern(arm.pattern, {})} =>\n{pad}  {body}")
            cases[-1] += ")"
            return "\n".join(cases)
        case LogicArm():
            raise ValueError("A logical arm must appear in a match")


def _logical_names(expr: LogicExpr) -> set[str]:
    match expr:
        case LogicName(name):
            return {name}
        case LogicCall(name, args):
            return {name}.union(*(_logical_names(arg) for arg in args))
        case LogicOp(_, args):
            return set().union(*(_logical_names(arg) for arg in args))
        case LogicBind(_, params, _, body):
            return _logical_names(body) - {p.name for p in params}
        case LogicMatch(subject, arms):
            return _logical_names(subject) | set().union(*(_logical_names(a) for a in arms))
        case LogicArm(pattern, body):
            return _logical_names(body) - _pattern_names(pattern)
        case _:
            return set()


def _logical_params(params: list[LeanParam], used: set[str]) -> str:
    names = {param.name for param in params}
    binders: list[str] = []
    for i, p in enumerate(params):
        unused = f"_{p.name}" if f"_{p.name}" not in names else f"__pyspec_unused_{i}"
        name = p.name if p.name in used else unused
        binders.append(f" ({_lean_ident(name)} : {print_type(p.ty)})")
    return "".join(binders)


def _print_logical(decl: LeanLogicDecl) -> str:
    lines = _doc(decl.doc)
    name = _lean_ident(decl.name)
    if decl.kind == "inductive":
        signature = " → ".join([*(print_type(p.ty) for p in decl.params), "Prop"])
        lines.append(f"inductive {name} : {signature} where")
        for rule in decl.rules:
            terms = [*rule.premises, rule.conclusion]
            names = set().union(*(_logical_names(t) for t in terms))
            params = _logical_params(rule.params, names)
            formula = " → ".join(f"({_print_logic(t)})" for t in terms)
            lines.append(f"  | {_lean_ident(rule.name)}{params} : {formula}")
    else:
        if decl.kind not in {"def", "abbrev"}:
            raise ValueError(f"Unknown logical declaration kind {decl.kind!r}")
        params = _logical_params(decl.params, _logical_names(decl.body))
        lines.append(f"{decl.kind} {name}{params} : {print_type(decl.ret_ty)} :=")
        lines.append(f"  {_print_logic(decl.body)}")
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


def print_types_module(
    data: Sequence[LeanDataDecl],
    *,
    namespace: str = "GeneratedTypes",
    doc: str = "",
) -> str:
    """Render pure Lean 4 ADT (`structure` / `inductive`) declarations with zero imports."""
    parts: list[str] = []
    if doc:
        docs = doc.replace("/-", "/ -").replace("-/", "- /")
        parts.extend(["/-!", docs, "-/", ""])
    if namespace:
        parts.append(f"namespace {_qualified(namespace)}")
    for decl in data:
        parts.extend(["", _print_data(decl)])
    if namespace:
        parts.extend(["", f"end {_qualified(namespace)}"])
    return "\n".join(parts) + "\n"


def print_module(
    m: LeanModule,
    *,
    extra_imports: Sequence[str] = (),
    extra_opens: Sequence[str] = (),
) -> str:
    intrinsic = any(_has_while(f.body) for f in m.funcs)
    parts = ["import Std.WP", "import SpecCore"] if intrinsic else ["import SpecCore"]
    if m.imports_pycompat:
        parts.append("import PyCompat")
    for imp in extra_imports:
        if f"import {imp}" not in parts:
            parts.append(f"import {imp}")
    parts.append("")
    if m.doc:
        docs = m.doc.replace("/-", "/ -").replace("-/", "- /")
        parts.extend(["/-!", docs, "-/", ""])
    if intrinsic:
        parts.extend(["set_option experimental.intrinsic true", ""])
    if m.name:
        parts.append(f"namespace {_qualified(m.name)}")
        parts.append("")
    open_list = ["SpecCore"]
    if m.imports_pycompat:
        open_list.append("PyCompat")
    for op in extra_opens:
        if op not in open_list:
            open_list.append(op)
    parts.append(f"open {' '.join(open_list)}")
    for data in m.data:
        parts.extend(["", _print_data(data)])
    logical: dict[int, list[LeanLogicDecl]] = {}
    for decl in m.logic:
        logical.setdefault(decl.before_func, []).append(decl)
    for i, f in enumerate(m.funcs):
        for decl in logical.get(i, []):
            parts.extend(["", _print_logical(decl)])
        parts.extend(["", print_func(f)])
        if f.name in {"stmt_is_fallible", "stmt_uses_pycompat", "lower_stmt"} and f.params:
            if f.params[0].ty == LTNamed("PyStmt"):
                parts.extend(_nested_array_termination(f.params[0].name))
    for decl in logical.get(len(m.funcs), []):
        parts.extend(["", _print_logical(decl)])
    if m.name:
        parts.append("")
        parts.append(f"end {_qualified(m.name)}")
    return "\n".join(parts) + "\n"
