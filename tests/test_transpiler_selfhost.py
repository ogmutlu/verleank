"""Phase 2.5 tests: ADT/`match` support, pure total self-hosted `transpiler_core`, and bootstrap checks.

Covers:
1. Stage 1 (`ty`) + Stage 2 (`checker.py`) validation of frozen dataclass ADTs (`TypeAlias`) and
   exhaustive `match` statements, including rejection of mutable variants and container mutation.
2. Transpilation of ADTs and `match` statements to Lean 4 `inductive` + `match` (and Lean compilation).
3. Self-hosting verification of `core/python/pyspec/transpiler_core.py` -> `core/lean/TranspilerCore.lean`
   (Stage 1+2 clean, deterministic, byte-for-byte up-to-date, zero `partial`).
4. End-to-end 3-layer pipeline (`ast_lower -> transpiler_core -> lean_printer`) compiled & executed
   against CPython on pure total helpers (`fdiv`, `fmod`, `safe_div`, `safe_mod`, `get_opt`, `get_or`,
   `slice_list`), list comprehensions, and ternary `IfExp`.
5. Bootstrap differential test: CPython `pyspec.transpiler_core.transpile_module` vs.
   Lean `#eval GeneratedSpecs.TranspilerCore.transpile_module_spec` & compiled NativeTranspiler `.so`.
"""

from __future__ import annotations

import importlib.util
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

from benchmarks.ffi_spec import BENCHMARKS_FFI_SPEC, EXAMPLES_LEAN_DIR
from contract_fuzz import lean_term
from pyspec.ast_lower import lower_source_to_pyir
from pyspec.checker import check_file, check_source
from pyspec.ffi_gen import build_shared_library
from pyspec.lean_printer import print_module
from pyspec.predicates import fdiv, get_opt, safe_mod, slice_list
from pyspec.transpiler import (
    TranspileBackend,
    transpile_file,
    transpile_source,
)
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
    LeanLogicRule,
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
    PTBool,
    PTInt,
    PTList,
    PTNamed,
    PTOption,
    PTPair,
    PTProp,
    PTStr,
    PTUnit,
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
    PyDataDecl,
    PyExpr,
    PyFunc,
    PyLogicDecl,
    PyLogicRule,
    PyModule,
    PyParam,
    PyPattern,
    PyStmt,
    PyType,
    UnNeg,
    UnNot,
    transpile_module,
)
from pyspec.transpiler_native import NativeTranspiler, NativeTranspilerError

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "core" / "lean"
TRANSPILER_CORE_PY = REPO_ROOT / "core" / "python" / "pyspec" / "transpiler_core.py"
TRANSPILER_CORE_LEAN = LEAN_DIR / "TranspilerCore.lean"

_SAT_FIXTURE_SRC = '''from __future__ import annotations

from dataclasses import dataclass
from typing import TypeAlias

from pyspec import PropLike, ensures, forall, implies, requires, spec, variant


@dataclass(frozen=True)
class Lit:
    var: int
    neg: bool


@dataclass(frozen=True)
class CNF:
    num_vars: int
    clauses: list[list[Lit]]


@dataclass(frozen=True)
class Sat:
    model: list[bool]


@dataclass(frozen=True)
class Unsat:
    pass


SatResult: TypeAlias = Sat | Unsat


@spec
def valid_cnf(cnf: CNF) -> bool:
    if cnf.num_vars < 0:
        return False
    for clause in cnf.clauses:
        for lit in clause:
            if lit.var < 0 or lit.var >= cnf.num_vars:
                return False
    return True


@spec
def eval_lit(lit: Lit, assign: list[bool]) -> bool:
    if lit.var < 0 or lit.var >= len(assign):
        return False
    val: bool = assign[lit.var]
    if lit.neg:
        return not val
    return val


@spec
def eval_clause(clause: list[Lit], assign: list[bool]) -> bool:
    for lit in clause:
        if eval_lit(lit, assign):
            return True
    return False


@spec
def eval_cnf(cnf: CNF, assign: list[bool]) -> bool:
    for clause in cnf.clauses:
        if not eval_clause(clause, assign):
            return False
    return True


@spec
def valid_sat_result(cnf: CNF, res: SatResult) -> PropLike:
    match res:
        case Sat(model):
            return len(model) == cnf.num_vars and eval_cnf(cnf, model)
        case Unsat():
            return forall(
                list[bool],
                lambda a: implies(len(a) == cnf.num_vars, not eval_cnf(cnf, a)),
            )


@requires(lambda cnf: valid_cnf(cnf), label="valid_cnf")
@ensures(lambda cnf, res: valid_sat_result(cnf, res), label="sat_sound_and_complete")
def solve_sat(cnf: CNF) -> SatResult:
    ...


def _search_brute(cnf: CNF, assign: list[bool]) -> SatResult:
    variant(cnf.num_vars - len(assign))
    if len(assign) >= cnf.num_vars:
        if eval_cnf(cnf, assign):
            return Sat(assign)
        return Unsat()
    match _search_brute(cnf, assign + [False]):
        case Sat(model):
            return Sat(model)
        case Unsat():
            return _search_brute(cnf, assign + [True])


@requires(lambda cnf: valid_cnf(cnf), label="valid_cnf")
@ensures(lambda cnf, res: valid_sat_result(cnf, res), label="brute_sound_and_complete")
def brute_force_sat(cnf: CNF) -> SatResult:
    return _search_brute(cnf, [])
'''


def _run_lean_eval_lines(lean_code: str) -> list[str]:
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        pytest.skip("`lake` executable not found on PATH")
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", encoding="utf-8", delete=False
    ) as tmp:
        tmp.write(lean_code)
        tmp_path = Path(tmp.name)
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", str(tmp_path)],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, (
            f"`lake env lean` failed (exit {proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout[:4000]}\nSTDERR:\n{proc.stderr[:4000]}"
        )
        return [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    finally:
        tmp_path.unlink(missing_ok=True)


# ---------------------------------------------------------------------------
# 1. ADT & `match` Stage 1 + Stage 2 checker and transpilation tests
# ---------------------------------------------------------------------------


def test_adt_and_match_checker_accepts_recursive_sum_types() -> None:
    src = """
from __future__ import annotations
from dataclasses import dataclass
from typing import TypeAlias


@dataclass(frozen=True)
class Lit:
    val: int


@dataclass(frozen=True)
class Add:
    left: Expr
    right: Expr


@dataclass(frozen=True)
class Neg:
    inner: Expr


Expr: TypeAlias = Lit | Add | Neg


def eval_expr(e: Expr) -> int:
    match e:
        case Lit(v):
            return v
        case Add(left=l, right=r):
            return eval_expr(l) + eval_expr(r)
        case Neg(inner):
            return -eval_expr(inner)


def collect_vals(e: Expr) -> tuple[int, list[int]]:
    match e:
        case Lit(v):
            return (1, [v])
        case Add(l, r):
            c1, xs1 = collect_vals(l)
            c2, xs2 = collect_vals(r)
            return (c1 + c2, xs1 + xs2)
        case Neg(inner):
            c, xs = collect_vals(inner)
            return (c, xs)


def tag_num(n: int) -> str:
    return "n=" + str(n)
"""
    res = check_source(src, run_stage1=True)
    assert res.ok, f"Expected ADT + match source to pass checker, got: {res.all_errors}"


def test_adt_rejects_non_frozen_variant() -> None:
    src = """
from dataclasses import dataclass
from typing import TypeAlias


@dataclass
class BadLit:
    val: int


@dataclass(frozen=True)
class GoodLit:
    val: int


Expr: TypeAlias = BadLit | GoodLit
"""
    res = check_source(src, run_stage1=False)
    assert not res.ok
    assert any("frozen" in d.message.lower() for d in res.all_errors)


def test_adt_rejects_duplicate_variant_across_sum_types() -> None:
    src = """
from dataclasses import dataclass
from typing import TypeAlias


@dataclass(frozen=True)
class Shared:
    val: int


@dataclass(frozen=True)
class OtherA:
    val: int


@dataclass(frozen=True)
class OtherB:
    val: int


SumA: TypeAlias = Shared | OtherA
SumB: TypeAlias = Shared | OtherB
"""
    res = check_source(src, run_stage1=False)
    assert not res.ok
    assert any("multiple" in d.message.lower() or "already" in d.message.lower() for d in res.all_errors)


def test_adt_rejects_container_mutation_on_field_source() -> None:
    src = """
from dataclasses import dataclass


@dataclass(frozen=True)
class Box:
    items: list[int]


def bad_mutate() -> Box:
    xs: list[int] = [1, 2]
    b: Box = Box(xs)
    xs.append(3)
    return b
"""
    res = check_source(src, run_stage1=False)
    assert not res.ok
    assert any(d.code == "E_MUTATION" for d in res.all_errors)


def test_adt_transpile_emits_inductive_and_compiles_in_lean() -> None:
    src = """
from __future__ import annotations
from dataclasses import dataclass
from typing import TypeAlias


@dataclass(frozen=True)
class Lit:
    val: int


@dataclass(frozen=True)
class Add:
    left: Expr
    right: Expr


Expr: TypeAlias = Lit | Add


def eval_expr(e: Expr) -> int:
    match e:
        case Lit(v):
            return v
        case Add(l, r):
            return eval_expr(l) + eval_expr(r)


def format_sum(e: Expr) -> str:
    return "sum=" + str(eval_expr(e))
"""
    lean_code = transpile_source(src, namespace="AdtSmoke", run_stage1=True)
    assert "import SpecCore" in lean_code
    assert "inductive Expr where" in lean_code
    assert "deriving Repr, BEq" in lean_code
    assert "partial " not in lean_code

    eval_script = (
        lean_code
        + "\n#eval show IO Unit from do\n"
        + "  let e := AdtSmoke.Expr.Add (AdtSmoke.Expr.Lit 10) (AdtSmoke.Expr.Add (AdtSmoke.Expr.Lit (-3)) (AdtSmoke.Expr.Lit 5))\n"
        + '  IO.println s!"{AdtSmoke.eval_expr_spec e}|{AdtSmoke.format_sum_spec e}"\n'
    )
    lines = _run_lean_eval_lines(eval_script)
    assert lines == ["12|sum=12"]


# ---------------------------------------------------------------------------
# 2. Self-hosting gate for `transpiler_core.py`
# ---------------------------------------------------------------------------


def test_transpiler_core_passes_stage1_and_stage2_checks() -> None:
    res = check_file(TRANSPILER_CORE_PY, run_stage1=True)
    assert res.ok, f"transpiler_core.py failed checker: {res.all_errors}"


def test_transpiler_core_self_transpilation_deterministic_pure_and_up_to_date() -> None:
    gen1 = transpile_file(
        TRANSPILER_CORE_PY,
        namespace="TranspilerCore",
        run_stage1=True,
    )
    gen2 = transpile_file(
        TRANSPILER_CORE_PY,
        namespace="TranspilerCore",
        run_stage1=False,
    )
    assert gen1 == gen2, "Self-transpilation of transpiler_core.py must be deterministic"
    assert any(ln.strip() == "import SpecCore" for ln in gen1.splitlines())
    assert "partial def" not in gen1, "TranspilerCore must be 100% total (no partial defs)"
    assert TRANSPILER_CORE_LEAN.exists()
    assert TRANSPILER_CORE_LEAN.read_text(encoding="utf-8") == gen1, (
        "core/lean/TranspilerCore.lean is out of date; "
        "run scripts/generate_specs.py"
    )


# ---------------------------------------------------------------------------
# 3. End-to-end 3-layer pipeline (`ast_lower -> transpiler_core -> lean_printer`)
# ---------------------------------------------------------------------------


def test_pipeline_pure_module_no_pycompat_and_compiles() -> None:
    py_src = """
def sum_squares(n: int) -> int:
    total: int = 0
    for i in range(n):
        if i > 0:
            total = total + i * i
    return total
"""
    py_mod = lower_source_to_pyir(py_src, module_name="PipelinePure")
    lean_mod = transpile_module(py_mod)
    assert len(lean_mod.funcs) == 1

    lean_code = print_module(lean_mod)
    assert "import SpecCore" in lean_code

    eval_script = (
        lean_code
        + "\n#eval show IO Unit from do\n"
        + "  for n in [(-2 : Int), 0, 1, 5, 10] do\n"
        + '    IO.println s!"{PipelinePure.sum_squares_spec n}"\n'
    )
    lines = _run_lean_eval_lines(eval_script)
    expected = [str(sum(i * i for i in range(n) if i > 0)) for n in [-2, 0, 1, 5, 10]]
    assert lines == expected


def test_pipeline_total_ops_and_comprehensions_matches_cpython() -> None:
    py_src = """
from pyspec.predicates import fdiv, get_opt, get_or, safe_mod, slice_list

def scale_and_patch(xs: list[int], d: int) -> list[int] | None:
    tail: int | None = get_opt(xs, len(xs) - 1)
    if tail is None:
        return None
    rem: int | None = safe_mod(tail, d)
    if rem is None:
        return None
    mid: list[int] = slice_list(xs, 0, len(xs) - 1)
    scaled: list[int] = [fdiv(mid[i], d) + rem for i in range(len(mid))]
    out: list[int] = scaled + [tail]
    return [get_or(out, 0, 0) + 1] + slice_list(out, 1, len(out)) if len(out) > 0 else out
"""
    chk = check_source(py_src, run_stage1=True)
    assert chk.ok, [str(e) for e in chk.all_errors]
    py_mod = lower_source_to_pyir(py_src, module_name="PipelineTotal")
    lean_mod = transpile_module(py_mod)

    lean_code = print_module(lean_mod)
    assert "Int.fdiv" in lean_code
    assert "Int.fmod" in lean_code
    assert ".extract" in lean_code

    def py_ref(xs: list[int], d: int) -> str:
        tail = get_opt(xs, len(xs) - 1)
        if tail is None:
            return "NONE"
        rem = safe_mod(tail, d)
        if rem is None:
            return "NONE"
        mid = slice_list(xs, 0, len(xs) - 1)
        scaled = [fdiv(mid[i], d) + rem for i in range(len(mid))]
        out = scaled + [tail]
        res = [out[0] + 1] + slice_list(out, 1, len(out)) if len(out) > 0 else out
        return f"SOME:{res}"

    test_cases: list[tuple[list[int], int]] = [
        ([], 3),
        ([5], 0),
        ([5], 2),
        ([-7, 5, -3], 2),
        ([-7, 5, -3], -2),
        ([10, -11, 4, -5], -3),
    ]
    expected = [py_ref(xs.copy(), d) for xs, d in test_cases]

    def fmt_arr(xs: list[int]) -> str:
        return "#[" + ", ".join(f"({x} : Int)" if x < 0 else str(x) for x in xs) + "]"

    def fmt_int(n: int) -> str:
        return f"({n} : Int)" if n < 0 else str(n)

    lean_cases = ", ".join(f"({fmt_arr(xs)}, {fmt_int(d)})" for xs, d in test_cases)
    eval_script = (
        lean_code
        + "\ndef fmtRes : Option (Array Int) → String\n"
        + '  | none => "NONE"\n'
        + '  | some arr => s!"SOME:{arr.toList}"\n'
        + f"def cases : List (Array Int × Int) := [{lean_cases}]\n"
        + "#eval show IO Unit from do\n"
        + "  for (xs, d) in cases do\n"
        + "    IO.println (fmtRes (PipelineTotal.scale_and_patch_spec xs d))\n"
    )
    lines = _run_lean_eval_lines(eval_script)
    assert lines == expected


# ---------------------------------------------------------------------------
# 4. Bootstrap differential test: CPython `transpile_module` vs. Lean `#eval`
# ---------------------------------------------------------------------------


def _lean_str(s: str) -> str:
    esc = s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    return f'"{esc}"'


def _lean_bool(b: bool) -> str:
    return "true" if b else "false"


def _lean_int(n: int) -> str:
    return f"({n} : Int)" if n < 0 else str(n)


def _ser_py_type(t: PyType) -> str:
    match t:
        case PTProp():
            return "PyType.PTProp"
        case PTPair(left, right):
            return f"(PyType.PTPair {_ser_py_type(left)} {_ser_py_type(right)})"
        case PTInt():
            return "PyType.PTInt"
        case PTBool():
            return "PyType.PTBool"
        case PTStr():
            return "PyType.PTStr"
        case PTUnit():
            return "PyType.PTUnit"
        case PTList(e):
            return f"(PyType.PTList {_ser_py_type(e)})"
        case PTOption(e):
            return f"(PyType.PTOption {_ser_py_type(e)})"
        case PTNamed(n):
            return f"(PyType.PTNamed {_lean_str(n)})"


def _ser_binop(op: PyBinOp) -> str:
    match op:
        case OpAdd():
            return "PyBinOp.OpAdd"
        case OpSub():
            return "PyBinOp.OpSub"
        case OpMul():
            return "PyBinOp.OpMul"
        case OpAnd():
            return "PyBinOp.OpAnd"
        case OpOr():
            return "PyBinOp.OpOr"


def _ser_unop(op: UnNeg | UnNot) -> str:
    match op:
        case UnNeg():
            return "PyUnOp.UnNeg"
        case UnNot():
            return "PyUnOp.UnNot"


def _ser_cmpop(op: PyCmpOp) -> str:
    match op:
        case CmpEq():
            return "PyCmpOp.CmpEq"
        case CmpNe():
            return "PyCmpOp.CmpNe"
        case CmpLt():
            return "PyCmpOp.CmpLt"
        case CmpLe():
            return "PyCmpOp.CmpLe"
        case CmpGt():
            return "PyCmpOp.CmpGt"
        case CmpGe():
            return "PyCmpOp.CmpGe"


def _ser_primitive(op: PurePrimitive) -> str:
    name = f"PurePrimitive.{type(op).__name__}"
    match op:
        case PrimTupleGet(index, arity):
            return f"({name} {_lean_int(index)} {_lean_int(arity)})"
        case PrimCtor(ctor, order):
            fields = ", ".join(_lean_int(i) for i in order)
            return f"({name} {_lean_str(ctor)} #[{fields}])"
        case PrimField(field, index):
            return f"({name} {_lean_str(field)} {_lean_int(index)})"
        case PrimLiteralIndex(index):
            return f"({name} {_lean_int(index)})"
        case (
            PrimTuple()
            | PrimConcat()
            | PrimStrInt()
            | PrimStrBool()
            | PrimSome()
            | PrimUnit()
            | PrimDecide()
            | PrimOptionToInt()
            | PrimProvenIndex()
            | PrimToNat()
            | PrimSafeDiv()
            | PrimSafeMod()
            | PrimFDiv()
            | PrimFMod()
            | PrimGetOpt()
            | PrimGetOr()
            | PrimSlice()
            | PrimAll()
            | PrimAny()
        ):
            return name


def _ser_pattern(pat: PyPattern) -> str:
    name = f"PyPattern.{type(pat).__name__}"
    match pat:
        case PatWildcard() | PatNone():
            return name
        case PatCapture(var):
            return f"({name} {_lean_str(var)})"
        case PatAs(pattern, var):
            return f"({name} {_ser_pattern(pattern)} {_lean_str(var)})"
        case PatBool(value):
            return f"({name} {_lean_bool(value)})"
        case PatInt(value):
            return f"({name} {_lean_int(value)})"
        case PatStr(value):
            return f"({name} {_lean_str(value)})"
        case PatCtor(ctor, patterns):
            parts = ", ".join(_ser_pattern(p) for p in patterns)
            return f"({name} {_lean_str(ctor)} #[{parts}])"
        case PatOr(patterns):
            return f"({name} #[" + ", ".join(_ser_pattern(p) for p in patterns) + "])"


def _ser_py_expr(e: PyExpr) -> str:
    match e:
        case PEApply(op, args):
            values = ", ".join(_ser_py_expr(a) for a in args)
            return f"(PyExpr.PEApply {_ser_primitive(op)} #[{values}])"
        case PEAscribe(value, ty):
            return f"(PyExpr.PEAscribe {_ser_py_expr(value)} {_ser_py_type(ty)})"
        case PEInt(v):
            return f"(PyExpr.PEInt {_lean_int(v)})"
        case PEBool(b):
            return f"(PyExpr.PEBool {_lean_bool(b)})"
        case PEStr(s):
            return f"(PyExpr.PEStr {_lean_str(s)})"
        case PENone():
            return "PyExpr.PENone"
        case PEVar(n):
            return f"(PyExpr.PEVar {_lean_str(n)})"
        case PEBinOp(op, l, r):
            return f"(PyExpr.PEBinOp {_ser_binop(op)} {_ser_py_expr(l)} {_ser_py_expr(r)})"
        case PEUnOp(op, o):
            return f"(PyExpr.PEUnOp {_ser_unop(op)} {_ser_py_expr(o)})"
        case PECmp(op, l, r):
            return f"(PyExpr.PECmp {_ser_cmpop(op)} {_ser_py_expr(l)} {_ser_py_expr(r)})"
        case PEIf(c, t, el):
            return f"(PyExpr.PEIf {_ser_py_expr(c)} {_ser_py_expr(t)} {_ser_py_expr(el)})"
        case PELen(a):
            return f"(PyExpr.PELen {_ser_py_expr(a)})"
        case PEList(elems):
            return "(PyExpr.PEList #[" + ", ".join(_ser_py_expr(x) for x in elems) + "])"
        case PECompElem(var, items, body, has_cond, cond):
            return (
                f"(PyExpr.PECompElem {_lean_str(var)} {_ser_py_expr(items)} {_ser_py_expr(body)} "
                f"{_lean_bool(has_cond)} {_ser_py_expr(cond)})"
            )
        case PECompRange(var, lo, hi, body, has_cond, cond):
            return (
                f"(PyExpr.PECompRange {_lean_str(var)} {_ser_py_expr(lo)} {_ser_py_expr(hi)} "
                f"{_ser_py_expr(body)} {_lean_bool(has_cond)} {_ser_py_expr(cond)})"
            )
        case PECall(fn, args):
            return f"(PyExpr.PECall {_lean_str(fn)} #[" + ", ".join(_ser_py_expr(x) for x in args) + "])"


def _ser_py_stmt(s: PyStmt) -> str:
    match s:
        case PSWhile(cond, variants, body):
            statements = ", ".join(_ser_py_stmt(st) for st in body)
            measures = ", ".join(_ser_py_expr(v) for v in variants)
            return f"(PyStmt.PSWhile {_ser_py_expr(cond)} #[{measures}] #[{statements}])"
        case PSForElem(var, items, body):
            statements = ", ".join(_ser_py_stmt(st) for st in body)
            return f"(PyStmt.PSForElem {_lean_str(var)} {_ser_py_expr(items)} #[{statements}])"
        case PSMatch(subject, arms):
            branches = ", ".join(
                f"({_ser_pattern(pattern)}, #[" + ", ".join(_ser_py_stmt(st) for st in body) + "])"
                for pattern, body in arms
            )
            return f"(PyStmt.PSMatch {_ser_py_expr(subject)} #[{branches}])"
        case PSLet(n, v):
            return f"(PyStmt.PSLet {_lean_str(n)} {_ser_py_expr(v)})"
        case PSIf(c, tb, eb):
            ts = "#[" + ", ".join(_ser_py_stmt(x) for x in tb) + "]"
            es = "#[" + ", ".join(_ser_py_stmt(x) for x in eb) + "]"
            return f"(PyStmt.PSIf {_ser_py_expr(c)} {ts} {es})"
        case PSForRange(v, lo, hi, body):
            bs = "#[" + ", ".join(_ser_py_stmt(x) for x in body) + "]"
            return f"(PyStmt.PSForRange {_lean_str(v)} {_ser_py_expr(lo)} {_ser_py_expr(hi)} {bs})"
        case PSReturn(v):
            return f"(PyStmt.PSReturn {_ser_py_expr(v)})"


def _ser_py_param(p: PyParam) -> str:
    return f"(PyParam.mk {_lean_str(p.name)} {_ser_py_type(p.ty)})"


def _ser_py_func(f: PyFunc) -> str:
    ps = "#[" + ", ".join(_ser_py_param(p) for p in f.params) + "]"
    bs = "#[" + ", ".join(_ser_py_stmt(s) for s in f.body) + "]"
    variants = ", ".join(_ser_py_expr(v) for v in f.variants)
    return f"(PyFunc.mk {_lean_str(f.name)} {ps} {_ser_py_type(f.ret_ty)} {bs} #[{variants}] {_lean_str(f.emitted_name)} {_lean_str(f.doc)})"


def _ser_py_data(data: PyDataDecl) -> str:
    ctors: list[str] = []
    for ctor in data.constructors:
        fields = ", ".join(_ser_py_param(field) for field in ctor.fields)
        ctors.append(f"(PyCtorDecl.mk {_lean_str(ctor.name)} #[{fields}])")
    return (
        f"(PyDataDecl.mk {_lean_str(data.name)} {_lean_bool(data.is_sum)} "
        f"{_lean_bool(data.derives_decidable_eq)} #[" + ", ".join(ctors) + f"] {_lean_str(data.doc)})"
    )


def _ser_logic(expr: LogicExpr) -> str:
    name = f"LogicExpr.{type(expr).__name__}"
    match expr:
        case LogicName(text) | LogicStr(text):
            return f"({name} {_lean_str(text)})"
        case LogicInt(val):
            return f"({name} {_lean_int(val)})"
        case LogicBool(val, prop):
            return f"({name} {_lean_bool(val)} {_lean_bool(prop)})"
        case LogicCall(key, args) | LogicOp(key, args):
            return f"({name} {_lean_str(key)} #[" + ", ".join(_ser_logic(a) for a in args) + "])"
        case LogicBind(kind, args, typed, body):
            params = ", ".join(_ser_py_param(p) for p in args)
            return f"({name} {_lean_str(kind)} #[{params}] {_lean_bool(typed)} {_ser_logic(body)})"
        case LogicMatch(subj, arms):
            return f"({name} {_ser_logic(subj)} #[" + ", ".join(_ser_logic(a) for a in arms) + "])"
        case LogicArm(pat, body):
            return f"({name} {_ser_pattern(pat)} {_ser_logic(body)})"


def _ser_py_rule(r: PyLogicRule) -> str:
    params = ", ".join(_ser_py_param(p) for p in r.params)
    return f"(PyLogicRule.mk {_lean_str(r.name)} #[{params}] {lean_term(r.premises)} {lean_term(r.conclusion)})"


def _ser_py_logic(d: PyLogicDecl) -> str:
    params = ", ".join(_ser_py_param(p) for p in d.params)
    rules = ", ".join(_ser_py_rule(r) for r in d.rules)
    return (
        f"(PyLogicDecl.mk {_lean_str(d.name)} {_lean_int(d.before_func)} {_lean_str(d.kind)} "
        f"#[{params}] {_ser_py_type(d.ret_ty)} {lean_term(d.body)} #[{rules}] {_lean_str(d.doc)})"
    )


def _ser_py_module(m: PyModule) -> str:
    funcs = ", ".join(_ser_py_func(f) for f in m.funcs)
    decls = ", ".join(_ser_py_data(d) for d in m.data)
    logic = ", ".join(_ser_py_logic(d) for d in m.logic)
    return f"(PyModule.mk {_lean_str(m.name)} #[{funcs}] #[{decls}] #[{logic}] {_lean_str(m.doc)})"


def _ser_lean_type(t: LeanType) -> str:
    match t:
        case LTProp():
            return "LeanType.LTProp"
        case LTPair(left, right):
            return f"(LeanType.LTPair {_ser_lean_type(left)} {_ser_lean_type(right)})"
        case LTInt():
            return "LeanType.LTInt"
        case LTBool():
            return "LeanType.LTBool"
        case LTStr():
            return "LeanType.LTStr"
        case LTUnit():
            return "LeanType.LTUnit"
        case LTArray(e):
            return f"(LeanType.LTArray {_ser_lean_type(e)})"
        case LTOption(e):
            return f"(LeanType.LTOption {_ser_lean_type(e)})"
        case LTNamed(n):
            return f"(LeanType.LTNamed {_lean_str(n)})"


def _ser_lean_expr(e: LeanExpr) -> str:
    match e:
        case LEApply(op, args):
            values = ", ".join(_ser_lean_expr(a) for a in args)
            return f"(LeanExpr.LEApply {_ser_primitive(op)} #[{values}])"
        case LEAscribe(value, ty):
            return f"(LeanExpr.LEAscribe {_ser_lean_expr(value)} {_ser_lean_type(ty)})"
        case LEInt(v):
            return f"(LeanExpr.LEInt {_lean_int(v)})"
        case LEBool(b):
            return f"(LeanExpr.LEBool {_lean_bool(b)})"
        case LEStr(s):
            return f"(LeanExpr.LEStr {_lean_str(s)})"
        case LENone():
            return "LeanExpr.LENone"
        case LEVar(n):
            return f"(LeanExpr.LEVar {_lean_str(n)})"
        case LEBinOp(op, l, r):
            return f"(LeanExpr.LEBinOp {_ser_binop(op)} {_ser_lean_expr(l)} {_ser_lean_expr(r)})"
        case LEUnOp(op, o):
            return f"(LeanExpr.LEUnOp {_ser_unop(op)} {_ser_lean_expr(o)})"
        case LECmp(op, l, r):
            return f"(LeanExpr.LECmp {_ser_cmpop(op)} {_ser_lean_expr(l)} {_ser_lean_expr(r)})"
        case LEIf(c, t, el):
            return f"(LeanExpr.LEIf {_ser_lean_expr(c)} {_ser_lean_expr(t)} {_ser_lean_expr(el)})"
        case LESizeInt(a):
            return f"(LeanExpr.LESizeInt {_ser_lean_expr(a)})"
        case LEArray(elems):
            return "(LeanExpr.LEArray #[" + ", ".join(_ser_lean_expr(x) for x in elems) + "])"
        case LECompElem(var, items, body, has_cond, cond):
            return (
                f"(LeanExpr.LECompElem {_lean_str(var)} {_ser_lean_expr(items)} {_ser_lean_expr(body)} "
                f"{_lean_bool(has_cond)} {_ser_lean_expr(cond)})"
            )
        case LECompRange(var, lo, hi, body, has_cond, cond):
            return (
                f"(LeanExpr.LECompRange {_lean_str(var)} {_ser_lean_expr(lo)} {_ser_lean_expr(hi)} "
                f"{_ser_lean_expr(body)} {_lean_bool(has_cond)} {_ser_lean_expr(cond)})"
            )
        case LECall(fn, args):
            return f"(LeanExpr.LECall {_lean_str(fn)} #[" + ", ".join(_ser_lean_expr(x) for x in args) + "])"


def _ser_lean_stmt(s: LeanStmt) -> str:
    match s:
        case LSWhile(cond, variants, body):
            statements = ", ".join(_ser_lean_stmt(st) for st in body)
            measures = ", ".join(_ser_lean_expr(v) for v in variants)
            return f"(LeanStmt.LSWhile {_ser_lean_expr(cond)} #[{measures}] #[{statements}])"
        case LSForElem(var, items, body):
            statements = ", ".join(_ser_lean_stmt(st) for st in body)
            return f"(LeanStmt.LSForElem {_lean_str(var)} {_ser_lean_expr(items)} #[{statements}])"
        case LSMatch(subject, arms):
            branches = ", ".join(
                f"({_ser_pattern(pattern)}, #[" + ", ".join(_ser_lean_stmt(st) for st in body) + "])"
                for pattern, body in arms
            )
            return f"(LeanStmt.LSMatch {_ser_lean_expr(subject)} #[{branches}])"
        case LSAssign(n, v):
            return f"(LeanStmt.LSAssign {_lean_str(n)} {_ser_lean_expr(v)})"
        case LSIf(c, tb, eb):
            ts = "#[" + ", ".join(_ser_lean_stmt(x) for x in tb) + "]"
            es = "#[" + ", ".join(_ser_lean_stmt(x) for x in eb) + "]"
            return f"(LeanStmt.LSIf {_ser_lean_expr(c)} {ts} {es})"
        case LSForRange(v, lo, hi, body):
            bs = "#[" + ", ".join(_ser_lean_stmt(x) for x in body) + "]"
            return f"(LeanStmt.LSForRange {_lean_str(v)} {_ser_lean_expr(lo)} {_ser_lean_expr(hi)} {bs})"
        case LSReturn(v):
            return f"(LeanStmt.LSReturn {_ser_lean_expr(v)})"


def _ser_lean_param(p: LeanParam) -> str:
    return f"(LeanParam.mk {_lean_str(p.name)} {_ser_lean_type(p.ty)})"


def _ser_lean_func(f: LeanFunc) -> str:
    ps = "#[" + ", ".join(_ser_lean_param(p) for p in f.params) + "]"
    bs = "#[" + ", ".join(_ser_lean_stmt(s) for s in f.body) + "]"
    variants = ", ".join(_ser_lean_expr(v) for v in f.variants)
    return (
        f"(LeanFunc.mk {_lean_str(f.name)} {ps} {_ser_lean_type(f.ret_ty)} "
        f"{bs} #[{variants}] {_lean_str(f.emitted_name)} {_lean_str(f.doc)})"
    )


def _ser_lean_data(data: LeanDataDecl) -> str:
    ctors: list[str] = []
    for ctor in data.constructors:
        fields = ", ".join(_ser_lean_param(field) for field in ctor.fields)
        ctors.append(f"(LeanCtorDecl.mk {_lean_str(ctor.name)} #[{fields}])")
    return (
        f"(LeanDataDecl.mk {_lean_str(data.name)} {_lean_bool(data.is_sum)} "
        f"{_lean_bool(data.derives_decidable_eq)} #[" + ", ".join(ctors) + f"] {_lean_str(data.doc)})"
    )


def _ser_lean_rule(r: LeanLogicRule) -> str:
    params = ", ".join(_ser_lean_param(p) for p in r.params)
    premises = ", ".join(_ser_logic(p) for p in r.premises)
    return f"(LeanLogicRule.mk {_lean_str(r.name)} #[{params}] #[{premises}] {_ser_logic(r.conclusion)})"


def _ser_lean_logic(d: LeanLogicDecl) -> str:
    params = ", ".join(_ser_lean_param(p) for p in d.params)
    rules = ", ".join(_ser_lean_rule(r) for r in d.rules)
    return (
        f"(LeanLogicDecl.mk {_lean_str(d.name)} {_lean_int(d.before_func)} {_lean_str(d.kind)} "
        f"#[{params}] {_ser_lean_type(d.ret_ty)} {_ser_logic(d.body)} #[{rules}] {_lean_str(d.doc)})"
    )


def _ser_lean_module(m: LeanModule) -> str:
    funcs = ", ".join(_ser_lean_func(f) for f in m.funcs)
    decls = ", ".join(_ser_lean_data(d) for d in m.data)
    logic = ", ".join(_ser_lean_logic(d) for d in m.logic)
    return f"(LeanModule.mk {_lean_str(m.name)} #[{funcs}] #[{decls}] #[{logic}] {_lean_str(m.doc)})"


def _bootstrap_modules() -> list[PyModule]:
    pure_mod = lower_source_to_pyir(
        """
def sum_range_pure(n: int, flag: bool) -> int:
    acc: int = 0
    for i in range(1, n):
        if flag and (not (i == 3)):
            acc = acc + (-i) * 2
        else:
            acc = acc + i
    return acc
""",
        module_name="PureMod",
    )

    slice_mod = lower_source_to_pyir(
        """
from pyspec.predicates import slice_list

def tail_slice(xs: list[int]) -> list[int]:
    return slice_list(xs, 1, len(xs) - 1)
""",
        module_name="SliceMod",
    )

    total_ops_mod = lower_source_to_pyir(
        """
from pyspec.predicates import fdiv, fmod, get_opt, get_or, safe_div, safe_mod

def nested_ops(xs: list[int], d: int) -> list[int] | None:
    tail: int | None = get_opt(xs, len(xs) - 1)
    if tail is None:
        return None
    q_opt: int | None = safe_div(tail, d)
    r_opt: int | None = safe_mod(tail, d)
    if q_opt is None or r_opt is None:
        return None
    return [fdiv(x, d) + fmod(x, d) + q_opt + r_opt for x in xs if x != get_or(xs, 0, 0)]

def quantified(xs: list[int], flags: list[bool]) -> bool:
    return all(x > 0 for x in xs if x != 3) or any([xs[i] > i for i in range(len(xs))]) or all(flags)
""",
        module_name="TotalOpsMod",
    )

    rich_ir_mod = PyModule(
        "RichIR",
        [
            PyFunc(
                "combo",
                [PyParam("xs", PTList(PTInt())), PyParam("k", PTInt()), PyParam("opt", PTOption(PTStr()))],
                PTUnit(),
                [
                    PSLet(
                        "a",
                        PEList([
                            PEInt(1),
                            PEBool(True),
                            PEStr("hi"),
                            PENone(),
                            PEApply(PrimFDiv(), [PEVar("k"), PEInt(2)]),
                        ]),
                    ),
                    PSLet(
                        "b",
                        PECall(
                            "f",
                            [
                                PEApply(
                                    PrimSlice(),
                                    [PEVar("xs"), PEApply(PrimFMod(), [PEVar("k"), PEInt(3)]), PELen(PEVar("xs"))],
                                ),
                                PEIf(
                                    PECmp(CmpLe(), PELen(PEVar("xs")), PEInt(5)),
                                    PECompElem("v", PEVar("xs"), PEVar("v"), True, PECmp(CmpGt(), PEVar("v"), PEInt(0))),
                                    PECompRange("i", PEInt(0), PELen(PEVar("xs")), PEVar("i"), False, PEBool(True)),
                                ),
                            ],
                        ),
                    ),
                    PSIf(
                        PEBinOp(OpOr(), PECmp(CmpNe(), PEVar("k"), PEInt(0)), PEUnOp(UnNot(), PEBool(False))),
                        [PSReturn(PENone())],
                        [PSReturn(PENone())],
                    ),
                ],
            )
        ],
    )

    compiler_module = lower_source_to_pyir(TRANSPILER_CORE_PY.read_text(encoding="utf-8"), "Compiler")
    sat_mod = lower_source_to_pyir(_SAT_FIXTURE_SRC, "SatContracts")
    comp_mod = lower_source_to_pyir(
        """
from pyspec import ensures

@ensures(lambda xs, n, res: res == [x + n for x in xs if x > 0 if x < n] + [i for i in range(n)])
def shifted(xs: list[int], n: int) -> list[int]: ...
""",
        "Comprehensions",
    )
    return [pure_mod, slice_mod, total_ops_mod, rich_ir_mod, compiler_module, sat_mod, comp_mod]


def test_bootstrap_differential_cpython_vs_lean_transpiler_core() -> None:
    """CPython and Lean `#eval` produce structurally identical IR for the bootstrap modules."""
    lean_decls: list[str] = [
        "import TranspilerCore",
        "open TranspilerCore",
        "",
    ]
    eval_lines: list[str] = ["#eval show IO Unit from do"]

    for idx, py_mod in enumerate(_bootstrap_modules()):
        expected_lean = transpile_module(py_mod)
        lean_decls.append(f"def mod_{idx} : PyModule := {_ser_py_module(py_mod)}")
        lean_decls.append(f"def exp_{idx} : LeanModule := {_ser_lean_module(expected_lean)}")
        eval_lines.append(
            f"  let got_{idx} := transpile_module_spec mod_{idx}\n"
            f'  IO.println s!"{py_mod.name}:{{got_{idx} == exp_{idx}}}"'
        )

    lean_script = "\n".join(lean_decls) + "\n\n" + "\n".join(eval_lines) + "\n"
    actual = _run_lean_eval_lines(lean_script)
    assert actual == [
        "PureMod:true",
        "SliceMod:true",
        "TotalOpsMod:true",
        "RichIR:true",
        "Compiler:true",
        "SatContracts:true",
        "Comprehensions:true",
    ]


def test_bootstrap_differential_cpython_vs_native_core(native_transpiler: NativeTranspiler) -> None:
    for py_mod in _bootstrap_modules():
        assert native_transpiler.transpile_module(py_mod) == transpile_module(py_mod), py_mod.name


def test_native_core_preserves_strings_and_large_integers(native_transpiler: NativeTranspiler) -> None:
    label = 'A\x00\n"雪😊e\u0301'
    source = f"""
def label() -> str:
    return {label!r}

def number() -> int:
    return -{2**127 + 42}
"""
    module = lower_source_to_pyir(source)
    assert native_transpiler.transpile_module(module) == transpile_module(module)


def test_native_core_reports_invalid_input(native_transpiler: NativeTranspiler) -> None:
    # Native transpiler must use pure binary ADT FFI with zero JSON or Lean.Elab imports.
    assert "json" not in (REPO_ROOT / "core" / "python" / "pyspec" / "transpiler_native.py").read_text(
        encoding="utf-8"
    )
    transpiler_lean_src = (LEAN_DIR / "FFI" / "Transpiler.lean").read_text(encoding="utf-8")
    assert "Lean.Data.Json" not in transpiler_lean_src
    assert "Lean.Elab" not in transpiler_lean_src

    wrapper = native_transpiler.library.load_module()
    # Corrupted raw wire bytes sent directly to the Lean export return a 0xFF protocol error.
    for invalid_bytes in (b"", b"\x01\x00\x00\x00", b"\xff\xff\xff\xff"):
        resp = wrapper._native_transpile_module(invalid_bytes)
        assert resp and resp[0] == 255
        with pytest.raises(RuntimeError, match="binary decode error"):
            wrapper._check_envelope(resp)
    # Wrong Python object type is rejected cleanly as NativeTranspilerError.
    with pytest.raises(NativeTranspilerError):
        getattr(native_transpiler, "transpile_module")("not a PyModule")
    empty = PyModule("Empty", [])
    assert native_transpiler.transpile_module(empty) == transpile_module(empty)


def test_native_core_coexists_with_benchmark_ffi(
    native_transpiler: NativeTranspiler, tmp_path: Path,
) -> None:
    benchmarks = build_shared_library(
        BENCHMARKS_FFI_SPEC,
        tmp_path,
        lean_project_dir=EXAMPLES_LEAN_DIR,
        emit_lean_exports=False,
    )
    script = """
from runpy import run_path
import sys

from pyspec.transpiler_core import LeanModule, PyModule

wrappers = run_path(sys.argv[1]) | run_path(sys.argv[2])
assert wrappers['isqrt'](81) == 9
response = wrappers['transpile_module'](PyModule('Mixed', []))
assert isinstance(response, LeanModule)
assert response.name == 'Mixed'
"""
    wrapper_paths = [benchmarks.wrapper_path, native_transpiler.library.wrapper_path]
    for paths in (wrapper_paths, wrapper_paths[::-1]):
        run = subprocess.run(
            [sys.executable, "-c", script, *(str(path) for path in paths)],
            cwd=tmp_path, check=False, capture_output=True, text=True, timeout=30,
        )
        assert run.returncode == 0, run.stderr + run.stdout


def test_while_without_variant_compiles_and_evaluates_in_lean() -> None:
    src = """
def collatz_steps(n: int) -> int:
    steps: int = 0
    while n > 1:
        if fmod(n, 2) == 0:
            n = fdiv(n, 2)
        else:
            n = 3 * n + 1
        steps = steps + 1
    return steps
"""
    lean = transpile_source("from pyspec.predicates import fdiv, fmod\n" + src, namespace="Loops")
    assert "while" in lean
    assert "decreasing" not in lean
    assert "partial" not in lean
    got = _run_lean_eval_lines(lean + "#eval Loops.collatz_steps_spec 27\n")
    assert got == ["111"]


def test_verified_recursive_variant_compiles_and_evaluates_in_lean() -> None:
    src = """
from pyspec import variant

def triangular(n: int) -> int:
    variant(n)
    if n <= 0:
        return 0
    return n + triangular(n - 1)
"""
    lean = transpile_source(src, namespace="Recursive")
    assert "termination_by Int.toNat" in lean
    assert "partial" not in lean
    got = _run_lean_eval_lines(lean + "#eval Recursive.triangular_spec 8\n")
    assert got == [str(sum(range(1, 9)))]


def test_verified_logic_forms() -> None:
    src = """
from pyspec import Prop, PropLike, exists, forall, implies, inductive, rule, spec

@inductive
def allowed(n: int) -> Prop:
    @rule
    def witness(n: int) -> Prop:
        return allowed(n)

@spec
def quantified(flag: bool, bound: int) -> PropLike:
    match flag:
        case True:
            return forall(int, lambda value: implies(
                value <= bound, exists(int, lambda copy: copy == value)))
        case False:
            if bound < 0:
                return False
            return True

def add_three(x: int) -> int:
    return x + 3
"""
    lean = transpile_source(src, namespace="LogicForms", emit_spec_suffix=False)
    got = _run_lean_eval_lines(lean + """
example (n : Int) : LogicForms.allowed n := LogicForms.allowed.witness n
example : LogicForms.quantified true 5 := by
  intro value _
  exact ⟨value, rfl⟩
example : LogicForms.quantified false 0 := by simp [LogicForms.quantified]
#eval LogicForms.add_three 4
""")
    assert got == ["7"]


def test_verified_sat_oracle_matches_cpython(
    transpiler_backend: TranspileBackend, tmp_path: Path
) -> None:
    sat_file = tmp_path / "sat_fixture.py"
    sat_file.write_text(_SAT_FIXTURE_SRC, encoding="utf-8")
    spec = importlib.util.spec_from_file_location("_verleank_sat_fixture", sat_file)
    assert spec is not None and spec.loader is not None
    sat_mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = sat_mod
    try:
        spec.loader.exec_module(sat_mod)
    finally:
        sys.modules.pop(spec.name, None)

    lit = sat_mod.Lit
    formulas = [
        sat_mod.CNF(0, []),
        sat_mod.CNF(0, [[]]),
        sat_mod.CNF(1, [[lit(0, True)]]),
        sat_mod.CNF(1, [[lit(0, True)], [lit(0, False)]]),
        sat_mod.CNF(2, [[lit(0, False), lit(1, False)], [lit(0, True)]]),
    ]
    text = [
        transpile_file(sat_file, namespace="SatFixture", backend=transpiler_backend),
        "open SatFixture",
        "def describe (result : SatResult) : String :=",
        "  match result with",
        '  | .Unsat => "Unsat"',
        '  | .Sat model => s!"Sat:{repr model}"',
        "#eval show IO Unit from do",
    ]
    expected: list[str] = []
    for formula in formulas:
        clauses = ", ".join(
            "#[" + ", ".join(
                f"Lit.mk {_lean_int(literal.var)} {_lean_bool(literal.neg)}"
                for literal in clause
            ) + "]"
            for clause in formula.clauses
        )
        cnf = f"CNF.mk {_lean_int(formula.num_vars)} #[{clauses}]"
        text.append(f"  IO.println (describe (brute_force_sat_spec ({cnf})))")
        result = sat_mod.brute_force_sat(formula)
        if isinstance(result, sat_mod.Sat):
            expected.append("Sat:#[" + ", ".join(_lean_bool(b) for b in result.model) + "]")
        else:
            expected.append("Unsat")
    assert _run_lean_eval_lines("\n".join(text) + "\n") == expected
