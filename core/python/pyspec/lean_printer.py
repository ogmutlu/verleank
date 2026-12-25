"""Thin mechanical pretty-printer rendering verified pure total `LeanIR` into Lean 4.36.0 source code."""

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
    LTArray,
    LTBool,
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
    LeanModule,
    LeanParam,
    LeanStmt,
    LeanType,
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
    OpAdd,
    OpAnd,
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
    PrimDecide,
    PrimFDiv,
    PrimField,
    PrimFMod,
    PrimGetOpt,
    PrimGetOr,
    PrimLiteralIndex,
    PrimOptionToInt,
    PrimProvenIndex,
    PrimSafeDiv,
    PrimSafeMod,
    PrimSlice,
    PrimAll,
    PrimAny,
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
    PyPattern,
    UnNeg,
    UnNot,
    lower_type,
)

LEAN_RESERVED_KEYWORDS: frozenset[str] = frozenset(
    {
        "abbrev",
        "admit",
        "at",
        "attribute",
        "axiom",
        "break",
        "builtin_initialize",
        "by",
        "calc",
        "catch",
        "class",
        "coinductive",
        "continue",
        "declare_syntax_cat",
        "decreasing_by",
        "def",
        "deriving",
        "do",
        "elab",
        "elab_rules",
        "else",
        "end",
        "example",
        "exists",
        "export",
        "extends",
        "finally",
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
        "initialize",
        "instance",
        "lemma",
        "let",
        "macro",
        "macro_rules",
        "match",
        "mut",
        "mutual",
        "namespace",
        "nomatch",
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
        "repeat",
        "return",
        "section",
        "set_option",
        "show",
        "sorry",
        "structure",
        "suffices",
        "syntax",
        "termination_by",
        "then",
        "theorem",
        "try",
        "universe",
        "unless",
        "unsafe",
        "using",
        "variable",
        "where",
        "while",
        "with",
        # Unicode letters that are valid Python identifiers but Lean binder/quantifier tokens.
        "λ",
        "Π",
        "Σ",
    }
)


def _lean_ident(name: str) -> str:
    if name in LEAN_RESERVED_KEYWORDS or name in {"_", "Prop", "Type", "Sort", "true", "false"}:
        return f"«{name}»"
    return name


def _qualified(name: str) -> str:
    return ".".join(_lean_ident(part) for part in name.split("."))


def _nested_array_termination(param: str) -> list[str]:
    """Prove recursive descent through `PSMatch` arms (`Array (PyPattern × Array PyStmt)`)."""
    return [
        f"termination_by sizeOf ({param})",
        "decreasing_by",
        "  all_goals first",
        "    | (decreasing_trivial; done)",
        "    | (simp_wf",
        "       have h1 : sizeOf arm < sizeOf arms := Array.sizeOf_lt_of_mem ‹_›",
        "       have h2 : sizeOf bs < sizeOf arm.2 := Array.sizeOf_lt_of_mem ‹_›",
        "       cases arm",
        "       simp +arith at *",
        "       omega)",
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


def _print_string_literal(s: str) -> str:
    out: list[str] = ['"']
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif ord(ch) < 0x20 or ord(ch) == 0x7F:
            out.append(f"\\x{ord(ch):02x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def print_expr(e: LeanExpr) -> str:
    match e:
        case LEInt(v):
            return f"({v} : Int)"
        case LEBool(b):
            return "true" if b else "false"
        case LEStr(s):
            return _print_string_literal(s)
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
        case LEIf(cond, then_expr, else_expr):
            fact = "«index bounds» : " if _uses_proven_index((then_expr, else_expr)) else ""
            return f"(if {fact}{print_expr(cond)} then {print_expr(then_expr)} else {print_expr(else_expr)})"
        case LESizeInt(arr):
            return f"(({print_expr(arr)}).size : Int)"
        case LEArray(elems):
            return "#[" + ", ".join(print_expr(x) for x in elems) + "]"
        case LECompElem(var, items, body, has_cond, cond):
            v = _lean_ident(var)
            its = print_expr(items)
            bs = print_expr(body)
            if not has_cond:
                return f"(({its}).attach.map (fun ⟨{v}, _⟩ => {bs}))"
            cs = print_expr(cond)
            return f"(({its}).attach.filterMap (fun ⟨{v}, _⟩ => if {cs} then some ({bs}) else none))"
        case LECompRange(var, lo, hi, body, has_cond, cond):
            v = _lean_ident(var)
            idx = f"_{var}_idx"
            lo_var = f"_{var}_lo"
            bs = print_expr(body)
            if isinstance(lo, LEInt) and lo.value == 0:
                hi_s = print_expr(hi)
                if not has_cond:
                    return f"(Array.ofFn (n := Int.toNat ({hi_s})) (fun {idx} => let {v} : Int := ({idx}.val : Int); {bs}))"
                cs = print_expr(cond)
                return (
                    f"((Array.ofFn (n := Int.toNat ({hi_s})) (fun {idx} => "
                    f"let {v} : Int := ({idx}.val : Int); if {cs} then some ({bs}) else none)).filterMap id)"
                )
            lo_s = print_expr(lo)
            hi_s = print_expr(hi)
            if not has_cond:
                return (
                    f"(let {lo_var} : Int := ({lo_s}); "
                    f"Array.ofFn (n := Int.toNat (({hi_s}) - {lo_var})) "
                    f"(fun {idx} => let {v} : Int := {lo_var} + ({idx}.val : Int); {bs}))"
                )
            cs = print_expr(cond)
            return (
                f"(let {lo_var} : Int := ({lo_s}); "
                f"(Array.ofFn (n := Int.toNat (({hi_s}) - {lo_var})) "
                f"(fun {idx} => let {v} : Int := {lo_var} + ({idx}.val : Int); "
                f"if {cs} then some ({bs}) else none)).filterMap id)"
            )
        case LECall(fn, args):
            return _application(_qualified(fn), [print_expr(arg) for arg in args])
        case LEApply(PrimAll() | PrimAny() as op, [LECompElem() | LECompRange() as comp]):
            return _print_quantified(op, comp)
        case LEApply(op, args):
            return _print_primitive(op, [print_expr(arg) for arg in args])
        case LEAscribe(value, ty):
            return f"({print_expr(value)} : {print_type(ty)})"


def _print_quantified(op: PrimAll | PrimAny, comp: LECompElem | LECompRange) -> str:
    """`all(...)` or `any(...)` over a comprehension, as one loop that stops early."""
    method, skipped = ("all", "true") if isinstance(op, PrimAll) else ("any", "false")
    var = _lean_ident(comp.var)
    test = print_expr(comp.body)
    if comp.has_cond:
        test = f"if {print_expr(comp.cond)} then {test} else {skipped}"
    match comp:
        case LECompElem(_, items):
            # `attach` lets a recursive function call itself on the elements.
            return f"(({print_expr(items)}).attach.toList.{method} (fun ⟨{var}, _⟩ => {test}))"
        case LECompRange(name, lo, hi):
            idx = f"_{name}_idx"
            if isinstance(lo, LEInt) and lo.value == 0:
                return (
                    f"((List.finRange (Int.toNat ({print_expr(hi)}))).{method} "
                    f"(fun {idx} => let {var} : Int := ({idx}.val : Int); {test}))"
                )
            lo_var = f"_{name}_lo"
            return (
                f"(let {lo_var} : Int := ({print_expr(lo)}); "
                f"(List.finRange (Int.toNat (({print_expr(hi)}) - {lo_var}))).{method} "
                f"(fun {idx} => let {var} : Int := {lo_var} + ({idx}.val : Int); {test}))"
            )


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
            return f"(({arr})[Int.toNat ({idx})]'(by grind))"
        case PrimUnit():
            return "()"
        case PrimLiteralIndex(index):
            return f"((({args[0]})[{index}]?).get (by simp))"
        case PrimSafeDiv():
            return f"(if ({args[1]}) == 0 then none else some (Int.fdiv ({args[0]}) ({args[1]})))"
        case PrimSafeMod():
            return f"(if ({args[1]}) == 0 then none else some (Int.fmod ({args[0]}) ({args[1]})))"
        case PrimFDiv():
            return f"(Int.fdiv ({args[0]}) ({args[1]}))"
        case PrimFMod():
            return f"(Int.fmod ({args[0]}) ({args[1]}))"
        case PrimGetOpt():
            return f"(if ({args[1]}) < 0 then none else ({args[0]})[Int.toNat ({args[1]})]?)"
        case PrimGetOr():
            return f"((if ({args[1]}) < 0 then none else ({args[0]})[Int.toNat ({args[1]})]?).getD ({args[2]}))"
        case PrimSlice():
            return f"(({args[0]}).extract (Int.toNat ({args[1]})) (Int.toNat ({args[2]})))"
        case PrimAll():
            return f"(({args[0]}).toList.all id)"
        case PrimAny():
            return f"(({args[0]}).toList.any id)"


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
            case LSAssign(name, val):
                if name in defined:
                    out.append(f"{pad}{_lean_ident(name)} := {print_expr(val)}")
                else:
                    defined.add(name)
                    out.append(f"{pad}let mut {_lean_ident(name)} := {print_expr(val)}")
            case LSIf(cond, then_body, else_body):
                child_defined = set(defined)
                fact = ""
                if _uses_proven_index((then_body, else_body)):
                    fact_name = "«index bounds»"
                    suffix = 2
                    while fact_name in defined:
                        fact_name = f"«index bounds {suffix}»"
                        suffix += 1
                    fact = f"{fact_name} : "
                    child_defined.add(fact_name)
                out.append(f"{pad}if {fact}{print_expr(cond)} then")
                out.extend(_print_stmts(then_body, indent + 2, set(child_defined)) or [f"{pad}  pure ()"])
                if else_body:
                    out.append(f"{pad}else")
                    out.extend(
                        _print_stmts(else_body, indent + 2, set(child_defined)) or [f"{pad}  pure ()"]
                    )
            case LSForRange(var, lo, hi, body):
                child_defined = set(defined) | {var}
                needs_bound = _uses_proven_index(body)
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
                if needs_bound:
                    rb_name = "«range bounds»"
                    suffix = 2
                    while rb_name in child_defined:
                        rb_name = f"«range bounds {suffix}»"
                        suffix += 1
                    child_defined.add(rb_name)
                    out.append(f"{pad}for {rb_name} : {off} in [0:Int.toNat ({bound})] do")
                    out.append(f"{pad}  have _ := {rb_name}.upper")
                else:
                    out.append(f"{pad}for {off} in [0:Int.toNat ({bound})] do")
                if var in defined:
                    bind = f"{_lean_ident(var)} :="
                else:
                    mutable = "mut " if var in _mutated_vars(body) else ""
                    bind = f"let {mutable}{_lean_ident(var)} : Int :="
                out.append(f"{pad}  {bind} {value}")
                out.extend(_print_stmts(body, indent + 2, child_defined) or [f"{pad}  pure ()"])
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
            case LSWhile(cond, variants, body):
                if variants:
                    # Optional proof hint for `vcgen`'s total-correctness loop rule; never checked
                    # at definition time (a `while` loop is verified for partial correctness).
                    (measure,) = variants
                    out.append(f"{pad}while {print_expr(cond)}")
                    out.append(f"{pad}  decreasing Int.toNat ({print_expr(measure)})")
                    out.append(f"{pad}do")
                else:
                    out.append(f"{pad}while {print_expr(cond)} do")
                out.extend(_print_stmts(body, indent + 2, set(defined)) or [f"{pad}  pure ()"])
            case LSReturn(val):
                out.append(f"{pad}return {print_expr(val)}")
    return out


def _mutated_vars(stmts: list[LeanStmt]) -> set[str]:
    mutated: set[str] = set()
    for s in stmts:
        match s:
            case LSAssign(name, _):
                mutated.add(name)
            case LSIf(_, then_body, else_body):
                mutated |= _mutated_vars(then_body)
                mutated |= _mutated_vars(else_body)
            case LSForRange(var, _, _, body) | LSForElem(var, _, body):
                mutated.add(var)
                mutated |= _mutated_vars(body)
            case LSWhile(_, _, body):
                mutated |= _mutated_vars(body)
            case LSMatch(_, arms):
                for pat, body in arms:
                    mutated |= _pattern_names(pat) | _mutated_vars(body)
            case LSReturn(_):
                pass
    return mutated


def print_func(f: LeanFunc) -> str:
    params = " ".join(f"({_lean_ident(p.name)} : {print_type(p.ty)})" for p in f.params)
    ret = print_type(f.ret_ty)
    defined = {p.name for p in f.params}
    mutated = _mutated_vars(f.body)
    name = _lean_ident(f.emitted_name or f"{f.name}_spec")
    lines = _doc(f.doc)
    if not f.variants and len(f.body) == 1 and isinstance(f.body[0], LSReturn):
        lines.extend([f"def {name} {params} : {ret} :=", f"  {print_expr(f.body[0].val)}"])
        return "\n".join(lines)
    lines.append(f"def {name} {params} : {ret} := Id.run do")
    for p in f.params:
        if p.name in mutated:
            lines.append(f"  let mut {_lean_ident(p.name)} := {_lean_ident(p.name)}")
    lines.extend(_print_stmts(f.body, 2, defined))
    if f.variants:
        (measure,) = f.variants
        lines.append(f"termination_by Int.toNat ({print_expr(measure)})")
        lines.extend(
            [
                "decreasing_by",
                "  all_goals",
                "    simp_wf",
                "    first | omega | grind",
            ]
        )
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
    "and": "∧",
    "or": "∨",
    "implies": "→",
    "iff": "↔",
    "eq": "=",
    "ne": "≠",
    "lt": "<",
    "le": "≤",
    "gt": ">",
    "ge": "≥",
    "add": "+",
    "sub": "-",
    "mul": "*",
    "concat": "++",
    "mem": "∈",
    "not_mem": "∉",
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
        case LogicCall("Array.map" | "Array.filter" as name, [fn, items]):
            return f"(({_print_logic(items, indent)}).{name.removeprefix('Array.')} {_print_logic(fn, indent)})"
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
                case "some":
                    return _print_primitive(PrimSome(), args)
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
                case "tuple_get":
                    match terms:
                        case [_, LogicInt(index), LogicInt(arity)]:
                            return f"({_print_primitive(PrimTupleGet(index, arity), args[:1])})"
                    raise ValueError("A tuple projection requires a constant index and arity")
                case "index":
                    return f"(({args[0]})[Int.toNat ({args[1]})]!)"
                case "safe_div":
                    return _print_primitive(PrimSafeDiv(), args)
                case "safe_mod":
                    return _print_primitive(PrimSafeMod(), args)
                case "get_opt":
                    return _print_primitive(PrimGetOpt(), args)
                case "get_or":
                    return _print_primitive(PrimGetOr(), args)
                case "slice_list":
                    return _print_primitive(PrimSlice(), args)
                case "range":
                    # No Python variable can have this name, so the bounds cannot refer to it.
                    index = "(«range index».val : Int)"
                    if terms[0] == LogicInt(0):
                        return f"(Array.ofFn (n := Int.toNat ({args[1]})) (fun «range index» => {index}))"
                    return (
                        f"(Array.ofFn (n := Int.toNat (({args[1]}) - ({args[0]}))) "
                        f"(fun «range index» => ({args[0]}) + {index}))"
                    )
                case "if":
                    return f"(if {args[0]} then {args[1]} else {args[2]})"
            raise ValueError(f"Unknown logical operation {kind!r}")
        case LogicBind(kind, params, typed, body):
            if typed:
                binder = " ".join(
                    f"({_lean_ident(p.name)} : {print_type(lower_type(p.ty))})" for p in params
                )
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
    parts.extend(["set_option autoImplicit false", ""])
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
    for imp in extra_imports:
        if f"import {imp}" not in parts:
            parts.append(f"import {imp}")
    parts.append("")
    if m.doc:
        docs = m.doc.replace("/-", "/ -").replace("-/", "- /")
        parts.extend(["/-!", docs, "-/", ""])
    # Unbound identifiers must be errors, never implicitly quantified constructor/def arguments.
    parts.extend(["set_option autoImplicit false", ""])
    if intrinsic:
        parts.extend(["set_option experimental.intrinsic true", ""])
    if m.name:
        parts.append(f"namespace {_qualified(m.name)}")
        parts.append("")
    open_list = ["SpecCore"]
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
        if f.name == "lower_stmt" and f.params:
            if f.params[0].ty == LTNamed("PyStmt"):
                parts.extend(_nested_array_termination(f.params[0].name))
    for decl in logical.get(len(m.funcs), []):
        parts.extend(["", _print_logical(decl)])
    if m.name:
        parts.append("")
        parts.append(f"end {_qualified(m.name)}")
    return "\n".join(parts) + "\n"
