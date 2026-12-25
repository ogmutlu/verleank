"""Random contracts: Python and Lean must agree, and the FFI wrappers must check the same precondition.

1. `@requires` / `@ensures` lambdas are translated to Lean and evaluated there on random values. A wrong
   contract would make Lean prove the wrong statement. The same expressions are also tested as function bodies.
2. `core/lean/ContractProof.lean` proves that translation correct for its own definition of what a contract
   means in Python (`evalWith`). That definition must agree with CPython.
3. The generated Lean and Rust wrappers must reject a call exactly when `@requires` is false, whichever copy
   of the user's classes the caller passes.

The random tests stay clear of forms that Lean does not compile. A new one gets a strict `xfail` test, which starts
to fail once the gap is closed; then remove the mark and let the generator produce that form again.
"""

from __future__ import annotations

import ast
import importlib.util
import operator
import random
import re
import shutil
import subprocess
import sys
import warnings
from collections import deque
from collections.abc import Callable, Sequence
from dataclasses import fields
from itertools import islice, product
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

from contract_fuzz import (
    PRELUDE,
    TYPES,
    Contract,
    lean_term,
    lean_value,
    random_contracts,
    random_match_helpers,
    random_value,
    rebuild,
)
from pyspec import predicates
from pyspec.ast_lower import _CORE_CALLS, LowerError, lower_data_decls, lower_module_strict
from pyspec.checker import check_ast
from pyspec.decorators import get_metadata
from pyspec.ffi_gen import LEAN_DIR, FFIFuncSpec, FFIModuleSpec, ffi_adts_from_py_data, generate_python_wrapper
from pyspec.transpiler import TranspileError, transpile_source
from pyspec.transpiler_core import PyLogicDecl
from verleank.aeneas import RustSignature, TranslationReport
from verleank.manifest import ProjectManifest, TargetSpec
from verleank.rust_ffi import _only_measured, generate_rust_python_wrapper
from verleank.rust_types import RustAdt, RustCtor, RustField, parse_rust_type

# Lean derives no `DecidableEq` for unions and cannot decide the test's `Prop` helper by itself.
_DECIDABLE = """
deriving instance DecidableEq for Shape
instance (x : Shape) (xs : Array Shape) : Decidable (x ∈ xs) :=
  decidable_of_iff (∃ y ∈ xs.toList, x = y) (by simp)
instance (c a b : Prop) [Decidable c] [Decidable a] [Decidable b] : Decidable (if c then a else b) := by
  split <;> infer_instance
"""


def _load(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def _target(name: str, params: Sequence[str], ret: str, clauses: list[str]) -> str:
    signature = ", ".join(f"a{i}: {ty}" for i, ty in enumerate(params))
    return "\n".join(["@target", *clauses, f"def {name}({signature}) -> {ret}: ...", "", ""])


def _logic(source: str) -> list[PyLogicDecl]:
    """The contracts and `Prop` helpers of `source`, as the transpiler passes them to `lower_form`."""
    tree = ast.parse(source)
    return lower_module_strict(tree, effects=check_ast(source)[1]).logic


def _is_accepted(definitions: str, *, unguarded: bool = False) -> bool:
    """Whether the front end accepts `definitions`; `unguarded` ones only have to get past the lowering."""
    try:
        if unguarded:
            _logic(PRELUDE + definitions)
        else:
            transpile_source(PRELUDE + definitions, namespace="Fuzz", run_stage1=False)
    except (TranspileError, LowerError):
        return False  # Rejected with a message, which is always sound.
    return True


def _accepted(
    rng: random.Random, types: list[str], kind: str, depth: int, count: int, *, unguarded: bool = False
) -> list[tuple[str, Contract]]:
    """`count` targets with one random `@requires` or `@ensures` clause that the front end accepts.

    `unguarded` ones also index lists without a guard, which the checker rejects."""
    out: list[tuple[str, Contract]] = []
    # The clause constrains the result, or the last parameter of a precondition.
    subject = "res" if kind == "ensures" else "a9"
    for tried, contract in enumerate(random_contracts(rng, types, subject, depth, unguarded=unguarded), 1):
        params = [ty for name, ty in contract.params.items() if name != "res"]
        clause = f"@{kind}(lambda {', '.join(contract.params)}: {contract.clause})".replace("a9", f"a{len(params) - 1}")
        target = contract.helpers + _target(f"f{len(out)}", params, contract.params.get("res", "int"), [clause])
        if _is_accepted(target, unguarded=unguarded):
            out.append((target, contract))
        if len(out) == count:
            assert count > 0.85 * tried, "The front end should accept most random contracts."
            return out
    raise AssertionError("unreachable")


def _arguments(rng: random.Random, contract: Contract, spec: ModuleType) -> list[Any]:
    """Random arguments; half of the time the constrained one has exactly the value the clause asks for."""
    args = {name: random_value(rng, ty, spec) for name, ty in contract.params.items()}
    if rng.random() < 0.5:
        others = [name for name in contract.params if name != contract.subject]
        value = eval(f"lambda {', '.join(others)}: {contract.value}", vars(spec))
        args[contract.subject] = value(*(args[name] for name in others))
    return list(args.values())


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
@pytest.mark.parametrize("seed", [1, 2])
def test_random_contracts_mean_the_same_in_lean(tmp_path: Path, seed: int) -> None:
    rng = random.Random(seed)
    contracts = _accepted(rng, list(TYPES), "ensures", 2, 200)
    source = PRELUDE + "".join(target for target, _ in contracts)
    path = tmp_path / "contracts.py"
    path.write_text(source, encoding="utf-8")
    spec = _load(f"_contracts_{seed}", path)
    generated = transpile_source(source, namespace="Fuzz").rsplit("\nend Fuzz", 1)[0]
    # Random patterns may leave a `case` unreachable, which Lean reports as an error by default.
    option = "set_option autoImplicit false"
    assert option in generated
    lean = [generated.replace(option, f"{option}\nset_option match.ignoreUnusedAlts true", 1), _DECIDABLE]
    for name, subject in re.findall(r"def (\w+)\(\w+: (.+), k: int\) -> PropLike", source):
        ty = {"int": "Int", "bool": "Bool", "str": "String", "int | None": "Option Int"}.get(subject, subject)
        lean.append(f"instance (s : {ty}) (k : Int) : Decidable ({name} s k) := by unfold {name}; split <;> infer_instance")
    expected: dict[int, list[tuple[bool, str]]] = {}
    for i, (_, contract) in enumerate(contracts):
        predicate = get_metadata(getattr(spec, f"f{i}")).ensures[0].predicate
        names = " ".join(f"x{n}" for n in range(len(contract.params)))
        lean.append(f"attribute [reducible] f{i}_post")
        lean.append(f"def c{i} := fun {names} => decide (f{i}_post {names})")
        expected[i] = []
        for _ in range(10):
            args = _arguments(rng, contract, spec)
            verdict = predicate(*args)
            assert isinstance(verdict, bool)
            values = [lean_value(v, ty) for v, ty in zip(args, contract.params.values(), strict=True)]
            expected[i].append((verdict, f"c{i} {' '.join(values)}"))
        lean.append(f'#eval s!"R{i} {{[{", ".join(call for _, call in expected[i])}]}}"')
    file = tmp_path / "Contracts.lean"
    file.write_text("\n".join([*lean, "end Fuzz", ""]), encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", "-DmaxErrors=1000", str(file)],
        cwd=LEAN_DIR, capture_output=True, text=True, timeout=240, check=False,
    )
    errors = [m for m in re.split(r"\n(?=/)", proc.stdout) if ": error" in m.splitlines()[0]]
    assert proc.returncode == 0 and not errors, "\n".join(errors[:5]) or proc.stderr[:1000]
    results = {int(i): re.findall(r"true|false", row) for i, row in re.findall(r"R(\d+) \[(.*?)\]", proc.stdout, re.S)}
    assert results.keys() == expected.keys()
    for i, checks in expected.items():
        assert len(results[i]) == len(checks)
        for (verdict, call), got in zip(checks, results[i], strict=True):
            assert got == str(verdict).lower(), f"Python says {verdict}, Lean says {got}:\n{contracts[i][0]}{call}"


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
@pytest.mark.parametrize("seed", [6, 7])
def test_random_function_bodies_mean_the_same_in_lean(tmp_path: Path, seed: int) -> None:
    rng = random.Random(seed)
    bodies: list[tuple[str, Contract]] = []
    for tried, contract in enumerate(random_contracts(rng, list(TYPES), "res", 2, body=True), 1):
        params = ", ".join(f"{name}: {ty}" for name, ty in contract.params.items() if name != "res")
        body = f"@spec\ndef g{len(bodies)}({params}) -> {contract.params['res']}:\n    return {contract.value}\n\n\n"
        if _is_accepted(body):
            bodies.append((body, contract))
        if len(bodies) == 200:
            assert len(bodies) > 0.85 * tried, "The front end should accept most random bodies."
            break
    source = PRELUDE + "".join(body for body, _ in bodies)
    path = tmp_path / "bodies.py"
    path.write_text(source, encoding="utf-8")
    spec = _load(f"_bodies_{seed}", path)
    # `ty` infers too narrow a type for a few random bodies, such as `([Dot(1)] if c else [Nil()]) + [Dot(2)]`.
    generated = transpile_source(source, namespace="Fuzz", run_stage1=False)
    lean = [generated.rsplit("\nend Fuzz", 1)[0], _DECIDABLE]
    for i, (_, contract) in enumerate(bodies):
        *types, ret = contract.params.values()
        checks: list[str] = []
        for _ in range(10):
            args = [random_value(rng, ty, spec) for ty in types]
            call = " ".join([f"g{i}", *map(lean_value, args, types)])
            checks.append(f"decide ({call} = {lean_value(getattr(spec, f'g{i}')(*args), ret)})")
        lean.append(f'#eval s!"R{i} {{[{", ".join(checks)}]}}"')
    file = tmp_path / "Bodies.lean"
    file.write_text("\n".join([*lean, "end Fuzz", ""]), encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", "-DmaxErrors=1000", str(file)],
        cwd=LEAN_DIR, capture_output=True, text=True, timeout=240, check=False,
    )
    assert proc.returncode == 0, "\n".join(m for m in re.split(r"\n(?=/)", proc.stdout) if ": error" in m)[:3000]
    results = dict(re.findall(r"R(\d+) \[(.*?)\]", proc.stdout, re.S))
    assert len(results) == len(bodies)
    for i, (body, _) in enumerate(bodies):
        assert re.findall(r"true|false", results[str(i)]) == ["true"] * 10, f"Python and Lean disagree:\n{body}"


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
def test_mixed_bool_and_prop_contracts_compile(tmp_path: Path) -> None:
    """Forms in which Lean needs a `bool` where the formula is a `Prop`, or the other way round."""
    cases = [
        (["int", "list[bool]"], "bool", "res == ((a0 > 0) in a1)"),
        (["int", "list[bool]"], "bool", "iff(res, (a0 > 0 and a0 < 5) not in a1)"),
        (["int", "list[bool]"], "int", "res == count_p(lambda v: v and a0 > 0, a1, 0, 3)"),
        (["int", "list[bool]"], "int", "res == count_p(lambda v: v if v else a0 > 0, a1, 0, 3)"),
        (["list[int]", "list[Pt]"], "int", "res == count_p(lambda v: any(x in a0 for x in [v.x]), a1, 0, 3)"),
        (["list[int]", "list[int]"], "int", "res == count_p(lambda v: all(v <= x for x in a0), a1, 0, len(a1))"),
        (["bool", "Shape"], "bool", "a0 if a0 else holds(a1, 0)"),
        (["bool", "Shape"], "bool", "iff(res, a0 if a0 else holds(a1, 0))"),
        (["bool", "Shape"], "bool", "iff(res, holds(a1, 0) if a0 else a0)"),
        (["bool", "Shape"], "bool", "res == (True if a0 else holds(a1, 0))"),
        (["bool", "Shape"], "bool", "res == (not a0 if a0 else a1 == Nil())"),
        (["bool", "Shape"], "bool", "res == a0 == (not (a1 == Nil()))"),
        (["Shape"], "bool", "res != (not (a0 == Nil()))"),
        (["Shape"], "bool", "res == (a0 == Nil())"),
        (["list[Shape]"], "bool", "res == exists_in_range(a0, 0, 3, lambda v: v == Nil())"),
        # Lean can compare any value with `None` and `[]`.
        (["list[Shape]"], "int", "res == (1 if a0 == [] else 0)"),
        (["list[Shape]", "int"], "int", "res == (1 if get_opt(a0, a1) is None else 0)"),
        (["Pt"], "int", "res == one_or_two(a0)"),
    ]
    source = PRELUDE + (
        "@spec\ndef one_or_two(p: Pt) -> int:\n    match p:\n        case Pt(1 | 2, _):\n            return 1\n"
        "        case Pt((3 | 4) as v, True | False):\n            return v\n        case _:\n            return 0\n\n\n"
    )
    for i, (params, ret, ensures) in enumerate(cases):
        names = ", ".join(f"a{k}" for k in range(len(params)))
        source += _target(f"f{i}", params, ret, [f"@ensures(lambda {names}, res: {ensures})"])
    file = tmp_path / "Mixed.lean"
    file.write_text(transpile_source(source, namespace="Mixed"), encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", str(file)], cwd=LEAN_DIR, capture_output=True, text=True, timeout=120, check=False
    )
    assert proc.returncode == 0, proc.stdout


@pytest.mark.parametrize(
    ("params", "ret", "ensures", "culprit"),
    [
        (["int", "Shape"], "Pt", "res == Pt(a0, a1 == Nil())", "a1 == Nil()"),
        (["int", "Shape"], "int", "res == (a0 if a1 == Nil() else 0)", "a1 == Nil()"),
        (["int", "Shape"], "tuple[int, bool]", "res == (a0, a1 != Nil())", "a1 != Nil()"),
        (["int", "Shape"], "bool", "res == near(a0, a1 == Nil())", "a1 == Nil()"),
        (["Shape"], "bool", "iff(res, (a0 == Nil()) in [True])", "a0 == Nil()"),
        (["int", "Shape"], "int", "res == (a0 if holds(a1, 0) else 0)", "holds(a1, 0)"),
        (["list[Shape]"], "int", "res == count_p(lambda v: v == Nil(), a0, 0, 3)", "v == Nil()"),
        (["list[Shape]"], "int", "res == count_p(lambda v: any(v == w for w in a0), a0, 0, 3)", "v == w"),
        (["list[Shape]"], "int", "res == len([v for v in a0 if v == Nil()])", "v == Nil()"),
    ],
)
def test_values_that_lean_cannot_compute_are_rejected(params: list[str], ret: str, ensures: str, culprit: str) -> None:
    names = ", ".join(f"a{k}" for k in range(len(params)))
    source = PRELUDE + _target("f", params, ret, [f"@ensures(lambda {names}, res: {ensures})"])
    with pytest.raises(TranspileError) as caught:
        transpile_source(source, namespace="Rejected")
    assert "Lean cannot compute a comparison of union values" in str(caught.value)
    assert re.search(rf"\(line \d+\): {re.escape(culprit)}$", str(caught.value))


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
@pytest.mark.xfail(strict=True, raises=AssertionError, reason="`grind` runs out of time on the index proof")
def test_index_loop_over_filtered_literal_compiles(tmp_path: Path) -> None:
    """Only in a function body, and only if the outer list is a literal with a condition that is always true."""
    source = PRELUDE + (
        "@spec\ndef f(a: int, xs: list[int]) -> bool:\n"
        "    return all(all(xs[i] <= a for i in range(len(xs))) for v in [b for b in [1, 2] if a >= a])\n"
    )
    file = tmp_path / "Gap.lean"
    file.write_text(transpile_source(source, namespace="Gap"), encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", str(file)], cwd=LEAN_DIR, capture_output=True, text=True, timeout=120, check=False
    )
    assert proc.returncode == 0, proc.stdout


# --- Python's meaning in `ContractProof.lean` ---------------------------------------------------------

# The Lean name, the arguments and the result of functions that the proof leaves open.
Calls = list[tuple[str, list[Any], Any]]

_EVALUATE = """import ContractProof
open TranspilerCore TranspilerProof ContractProof

def fieldNames : List (String × List String) := FIELD_NAMES

def model (calls : List (String × Array Val × Val)) : Model where
  call name args :=
    if (fieldNames.lookup name).isSome then .vRecord name args
    else ((calls.find? fun c => c.1 == name && decide (c.2.1 = args)).map (·.2.2)).getD .vUnit
  field attr v := match v with
    | .vRecord c fs => (((fieldNames.lookup c).bind (·.idxOf? attr)).bind (fs[·]?)).getD .vUnit
    | _ => .vUnit
  hasType ty v := match ty, v with | .PTInt, .vInt _ => True | _, _ => False
  hasType_int v := by cases v <;> simp
  junk := .vUnit

def verdicts (f : PyForm) (cases : List (List (String × Val) × List (String × Array Val × Val))) : String :=
  String.join (cases.map fun (env, calls) => match evalWith (fun _ _ _ => none) (model calls) (env.lookup ·) f with
    | some (.vBool true) => "T" | some (.vBool false) => "F" | none => "-" | _ => "?")
"""

_CONSTRUCTORS = {"Pt": "Pt.mk", "Row": "Row.mk", "Box": "Box.mk", "Dot": "Shape.Dot", "Seg": "Shape.Seg", "Nil": "Shape.Nil"}


def _val(value: Any) -> str:
    """A Python value as a `Val`."""
    match value:
        case None:
            return ".vNone"
        case bool() | int() | str():
            kind = {bool: "vBool", int: "vInt", str: "vStr"}[type(value)]
            return f"(.{kind} {lean_value(value, type(value).__name__)})"
        case list() | tuple():
            return f"(.{'vArray' if isinstance(value, list) else 'vTuple'} #[{', '.join(map(_val, value))}])"
        case _:
            items = ", ".join(_val(getattr(value, f.name)) for f in fields(value))
            return f'(.vRecord "{_CONSTRUCTORS[type(value).__name__]}" #[{items}])'


def _record_calls(spec: ModuleType, functions: Sequence[str], log: Calls) -> None:
    """Make every `@spec` function and `SpecCore` predicate in `spec` append its Lean name, arguments and result."""

    def recorded(fn: Callable[..., Any], name: str, naturals: tuple[int, ...]) -> Callable[..., Any]:
        def call(*args: Any) -> Any:
            # `ast_lower` turns the bounds of a `SpecCore` predicate into natural numbers.
            values = [max(0, a) if i in naturals else a for i, a in enumerate(args)]
            result = fn(*values)
            log.append((name, values, result))
            return result

        return call

    for name in functions:
        setattr(spec, name, recorded(getattr(spec, name), name, ()))
    for name, core in _CORE_CALLS.items():
        if name not in {"count_p", "forall_in_range", "exists_in_range"}:  # The proof covers these.
            setattr(spec, name, recorded(getattr(predicates, name), f"SpecCore.{core.name}", core.naturals))


def _case(decl: PyLogicDecl, args: Sequence[Any], calls: Calls) -> str:
    """The variables of `decl` and the recorded calls, as an argument of `verdicts`."""
    values = {"LIMIT": 2} | {p.name: value for p, value in zip(decl.params, args, strict=True)}
    env = [f'("{n}", {_val(value)})' for n, value in values.items()]
    results = dict.fromkeys(f'("{n}", #[{", ".join(map(_val, vs))}], {_val(result)})' for n, vs, result in calls)
    return f"([{', '.join(env)}], [{', '.join(results)}])"


def _assert_proof_agrees(
    tmp_path: Path, formulas: dict[str, PyLogicDecl], checks: dict[str, dict[str, str]], *, unguarded: bool = False
) -> None:
    """Compare `evalWith` with the verdicts of Python: `T`, `F`, or `-` for an exception."""
    attributes = {
        "Pt.mk": ["x", "ok"], "Row.mk": ["items", "pair"], "Box.mk": ["v", "k"],
        "Shape.Dot": ["n"], "Shape.Seg": ["a", "b"], "Shape.Nil": [],
    }
    table = ", ".join(f'("{ctor}", [{", ".join(lean_value(n, "str") for n in names)}])' for ctor, names in attributes.items())
    lean = [_EVALUATE.replace("FIELD_NAMES", f"[{table}]")]
    lean += [f'#eval "{name} " ++ verdicts {lean_term(formulas[name].body)} [{", ".join(cases)}]' for name, cases in checks.items()]
    file = tmp_path / "Meaning.lean"
    file.write_text("\n".join([*lean, ""]), encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", str(file)], cwd=LEAN_DIR, capture_output=True, text=True, timeout=240, check=False
    )
    assert proc.returncode == 0, proc.stdout[:2000] or proc.stderr[:1000]
    results = dict(re.findall(r'"(\w+) ([TF?-]*)"', proc.stdout))
    assert results.keys() == checks.keys()
    problems = []
    for name, cases in checks.items():
        for (case, expected), got in zip(cases.items(), results[name], strict=True):
            # The proof makes no claim where the definition gives no value, but only unguarded indexing may need that.
            if got != expected and not (unguarded and got == "-"):
                problems.append(f"Python: {expected}, ContractProof: {got}\n{formulas[name].body}\n{case}")
    assert not problems, f"{len(problems)} differences\n" + "\n\n".join(sorted(problems, key=len)[:4])


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
@pytest.mark.parametrize(("seed", "unguarded"), [(3, False), (4, False), (5, True)])
def test_contract_proof_describes_python(tmp_path: Path, seed: int, unguarded: bool) -> None:
    rng = random.Random(seed)
    contracts = _accepted(rng, list(TYPES), "ensures", 2, 120, unguarded=unguarded)
    helpers = [helper for helper in islice(random_match_helpers(rng), 60) if _is_accepted(helper[2])]
    assert len(helpers) > 50
    source = PRELUDE + "".join([*(target for target, _ in contracts), *(text for _, _, text in helpers)])
    path = tmp_path / "contracts.py"
    path.write_text(source, encoding="utf-8")
    spec, plain = _load(f"_meaning_{seed}", path), _load(f"_meaning_plain_{seed}", path)
    formulas = {decl.name: decl for decl in _logic(source)}
    functions = [f.name for f in ast.parse(source).body if isinstance(f, ast.FunctionDef) and not re.fullmatch(r"f\d+", f.name)]
    bodies = {name: getattr(spec, name) for name in functions}
    log: Calls = []
    _record_calls(spec, functions, log)

    checks: dict[str, dict[str, str]] = {}
    for i, (_, contract) in enumerate(contracts):
        predicate = get_metadata(getattr(spec, f"f{i}")).ensures[0].predicate
        cases = checks[f"f{i}_post"] = {}
        for _ in range(8):
            try:
                args = [rebuild(value, spec) for value in _arguments(rng, contract, plain)]
            except IndexError:
                continue
            log.clear()
            try:
                verdict = "T" if predicate(*args) else "F"
            except IndexError:
                verdict = "-"
            cases[_case(formulas[f"f{i}_post"], args, log)] = verdict
    for name, ty in [("holds", "Shape"), *((name, ty) for name, ty, _ in helpers)]:
        cases = checks[name] = {}
        for _ in range(12):
            args = [random_value(rng, ty, spec), random_value(rng, "int", spec)]
            log.clear()
            verdict = "T" if bodies[name](*args) else "F"
            cases[_case(formulas[name], args, log)] = verdict
    verdicts = "".join(verdict for cases in checks.values() for verdict in cases.values())
    assert min(verdicts.count("T"), verdicts.count("F")) > 200
    _assert_proof_agrees(tmp_path, formulas, checks, unguarded=unguarded)


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
def test_contract_proof_describes_every_total_function(tmp_path: Path) -> None:
    """All small arguments, because a rare sign or bound may not occur in the random contracts."""
    ints = range(-3, 4)
    pairs = list(product(ints, ints))
    ranges = [([5, -6, 7], lo, hi) for lo in range(-2, 5) for hi in range(-2, 5)]
    functions: list[tuple[list[str], str, str, Sequence[tuple[Any, ...]]]] = [
        *((["int", "int"], "int", f"{fn}(a0, a1)", pairs) for fn in ("fdiv", "fmod", "min", "max")),
        *((["int", "int"], "int", f"a0 {op} a1", pairs) for op in "+-*"),
        *((["int", "int"], "int | None", f"{fn}(a0, a1)", pairs) for fn in ("safe_div", "safe_mod")),
        *((["int"], ret, text, [(i,) for i in ints]) for ret, text in (("int", "abs(a0)"), ("int", "-a0"), ("str", "str(a0)"))),
        (["list[int]", "int", "int"], "list[int]", "slice_list(a0, a1, a2)", ranges),
        (["list[int]", "int", "int"], "int", "count_p(lambda x: x > 0, a0, a1, a2)", ranges),
        (["list[int]", "int", "int"], "bool", "forall_in_range(a0, a1, a2, lambda x: x > 0)", ranges),
        (["list[int]", "int", "int"], "bool", "exists_in_range(a0, a1, a2, lambda x: x < 0)", ranges),
        (["list[int]", "int", "int"], "int", "get_or(a0, a1, a2)", ranges),
        (["list[int]", "int"], "int | None", "get_opt(a0, a1)", [([5, -6, 7], i) for i in range(-4, 5)]),
        (["list[int]"], "int", "len(a0)", [([0] * n,) for n in range(4)]),
        (["str"], "int", "len(a0)", [("",), ("né",), ("a\nb",), ("𝒜",)]),
        (["int"], "int | None", "(-a0)", [(i,) for i in ints]),
        (["int"], "int | None", "(a0 if a0 > 0 else None)", [(i,) for i in ints]),
        (["int"], "bool | None", "(a0 > 0)", [(i,) for i in ints]),
        (["int"], "tuple[int, int | None]", "(a0, a0)", [(i,) for i in ints]),
        (["int"], "list[int | None]", "[a0, None]", [(i,) for i in ints]),
        (["int"], "list[int | None]", "[None if i > 1 else -i for i in range(a0)]", [(i,) for i in ints]),
        (["int", "list[int | None]"], "bool", "a0 in a1", [(i, [None, 2]) for i in ints]),
        (["int", "list[int | None]"], "list[int | None]", "a1 + [a0]", [(i, [None, 2]) for i in ints]),
        (["int", "int"], "list[int]", "[i for i in range(a0, a1)]", pairs),
        (["int", "int"], "list[bool]", "[i != a0 for i in range(a1) if i > 0 if i < 3]", pairs),
        (["list[int]", "list[int]"], "list[int]", "a0 + a1", [([1, 2], [3]), ([], [1]), ([1], [])]),
        (["str", "str"], "str", "a0 + a1", [("a", "é"), ("", "b")]),
    ]
    source = PRELUDE
    for i, (params, ret, text, _) in enumerate(functions):
        names = ", ".join(f"a{k}" for k in range(len(params)))
        clause = f"iff(res, {text})" if ret == "bool" else f"res == {text}"
        source += _target(f"f{i}", params, ret, [f"@ensures(lambda {names}, res: {clause})"])
    path = tmp_path / "total.py"
    path.write_text(source, encoding="utf-8")
    spec = _load("_meaning_total", path)
    formulas = {decl.name: decl for decl in _logic(source)}
    checks: dict[str, dict[str, str]] = {}
    for i, (params, _, text, inputs) in enumerate(functions):
        value = eval(f"lambda {', '.join(f'a{k}' for k in range(len(params)))}: {text}", vars(spec))
        decl = formulas[f"f{i}_post"]
        checks[decl.name] = {_case(decl, [*args, value(*args)], []): "T" for args in inputs}
    _assert_proof_agrees(tmp_path, formulas, checks)


# --- Preconditions checked by the generated wrappers -------------------------------------------------

_RUST_TYPES = {
    "int": "i64",
    "bool": "bool",
    "list[int]": "&[i64]",
    "list[Pt]": "&[crate::types::Pt]",
    "list[Shape]": "Vec<crate::types::Shape>",
    "list[tuple[int, int]]": "Vec<(i64, i64)>",
    "list[list[int]]": "Vec<Vec<i64>>",
    "list[int | None]": "Vec<Option<i64>>",
    "tuple[int, int]": "(i64, i64)",
    "tuple[int, bool]": "(i64, bool)",
    "tuple[list[int], int]": "(Vec<i64>, i64)",
    "int | None": "Option<i64>",
    "Pt | None": "Option<crate::types::Pt>",
    "Pt": "crate::types::Pt",
    "Row": "crate::types::Row",
    "Box": "crate::types::Box",
    "Shape": "crate::types::Shape",
}


def _lean_wrapper(targets: list[tuple[str, list[str]]]) -> str:
    module = FFIModuleSpec(
        module_name="fuzz",
        lean_module="Exports",
        lean_imports=(),
        adts=ffi_adts_from_py_data(lower_data_decls(PRELUDE), lean_namespace="GeneratedTypes"),
        funcs=tuple(
            FFIFuncSpec(name, f"Impl.{name}", tuple((f"a{i}", ty) for i, ty in enumerate(params)), "int", py_pre_check=True)
            for name, params in targets
        ),
        py_spec_relpath="../spec/spec.py",
    )
    load = "_ext: ModuleType = _load_native()"
    wrapper = generate_python_wrapper(module, "unused.so")
    assert load in wrapper
    names = "\n".join(f"    {name} = staticmethod(lambda _req: bytes(10))" for name, _ in targets)
    return wrapper.replace(load, f"class _ext:\n{names}")


def _rust_wrapper(targets: list[tuple[str, list[str]]], source: str) -> str:
    def ctor(name: str, **fields: str) -> RustCtor:
        return RustCtor(name, tuple(RustField(f, parse_rust_type(ty)) for f, ty in fields.items()))

    ctors = {
        "Pt": (ctor("mk", ok="bool", x="i64"),),
        "Row": (ctor("mk", pair="(i64, bool)", items="Vec<i64>"),),
        "Box": (ctor("mk", k="i64", v="Option<i64>"),),
        "Shape": (ctor("Nil"), ctor("Seg", b="i64", a="crate::types::Pt"), ctor("Dot", n="i64")),
    }
    adts = {f"crate::types::{n}": RustAdt(f"crate::types::{n}", f"Fuzz.types.{n}", n == "Shape", c) for n, c in ctors.items()}
    specs = [
        TargetSpec(
            name=name, body="stub", contract="prop", ret_type="i64", impl="rust", ffi=True,
            params=[(f"a{i}", _RUST_TYPES[ty]) for i, ty in enumerate(params)], has_pre=True,
        )
        for name, params in targets
    ]
    manifest = ProjectManifest(
        name="fuzz", spec_lang="python", impl_lang="rust", rust_crate_name="fuzz", rust_namespace="Fuzz", targets=specs
    )
    sig = RustSignature(modes=("value",), returns_unit=False, returns_borrow=False, is_generic=False)
    report = TranslationReport("fuzz", "Fuzz", "", "", [], "", "", "", {f"fuzz::{n}": sig for n, _ in targets}, adts)
    wrapper = generate_rust_python_wrapper(manifest, specs, "unused.so", report, spec_source=source)
    load = "_NATIVE: ModuleType = importlib.util.module_from_spec(_EXT_SPEC)\n_EXT_SPEC.loader.exec_module(_NATIVE)"
    assert load in wrapper
    names = "\n".join(f"    {name} = staticmethod(lambda *_args: 0)" for name, _ in targets)
    return wrapper.replace(load, f"class _NATIVE:\n{names}")


def _load_wrapper(tmp_path: Path, lane: str, source: str, targets: list[tuple[str, list[str]]]) -> tuple[ModuleType, Path]:
    """Import the generated wrapper for `source`, with the compiled library replaced by a stub."""
    for folder in ("spec", "dist"):
        (tmp_path / folder).mkdir()
    spec_path = tmp_path / "spec" / "spec.py"
    spec_path.write_text(source, encoding="utf-8")
    path = tmp_path / "dist" / "fuzz_ffi.py"
    path.write_text(_lean_wrapper(targets) if lane == "lean" else _rust_wrapper(targets, source), encoding="utf-8")
    wrapper = _load(f"_{tmp_path.name}_ffi", path)
    setattr(wrapper, "CHECK_REQUIRES", True)
    return wrapper, spec_path


class _Int64:
    """An integer that wraps around like `numpy.int64`; the Rust bridge accepts anything with `__index__`."""

    def __init__(self, value: int) -> None:
        self.value = (value + 2**63) % 2**64 - 2**63

    def __index__(self) -> int:
        return self.value

    __int__ = __index__

    def __mul__(self, other: _Int64) -> _Int64:
        return _Int64(self.value * operator.index(other))

    def __lt__(self, other: int) -> bool:
        return self.value < operator.index(other)

    def __repr__(self) -> str:
        return f"Int64({self.value})"


def _wrap_ints(value: Any) -> Any:
    """`value` with every nested `int` inside a list or tuple replaced by an `_Int64`."""
    if type(value) is int:
        return _Int64(value)
    if isinstance(value, (list, tuple, deque)):
        return type(value)([_wrap_ints(item) for item in value])
    return value


def _other_sequence(rng: random.Random, value: list[Any]) -> Any:
    return rng.choice((list, tuple, deque))(value)


@pytest.mark.parametrize("lane", ["lean", "rust"])
def test_wrappers_enforce_random_preconditions(tmp_path: Path, lane: str) -> None:
    # The Rust wrapper passes a `list[int]` parameter as a NumPy array.
    numpy = importlib.util.find_spec("numpy") is not None
    types = [ty for ty in TYPES if lane == "lean" or (ty in _RUST_TYPES and (numpy or ty != "list[int]"))]
    rng = random.Random(7)
    contracts = _accepted(rng, types, "requires", 2, 400)
    source = PRELUDE + "".join(target for target, _ in contracts)
    targets = [(f"f{i}", list(contract.params.values())) for i, (_, contract) in enumerate(contracts)]
    ffi, spec_path = _load_wrapper(tmp_path, lane, source, targets)
    spec = _load(f"_fuzz_spec_{lane}", spec_path)
    callers_copy = _load(f"_fuzz_copy_{lane}", spec_path)

    problems: list[str] = []
    verdicts = {True: 0, False: 0}
    for (name, _), (target, contract) in zip(targets, contracts, strict=True):
        predicate = get_metadata(getattr(spec, name)).requires[0].predicate
        for _ in range(10):
            values = _arguments(rng, contract, spec)
            expected = predicate(*values)
            assert isinstance(expected, bool)
            verdicts[expected] += 1
            for classes in (ffi, callers_copy):
                args = [
                    _other_sequence(rng, value) if ty.startswith("list[") else value
                    for value, ty in zip(rebuild(values, classes), contract.params.values(), strict=True)
                ]
                if lane == "rust":
                    args = _wrap_ints(args)
                try:
                    getattr(ffi, name)(*args)
                    accepted: bool | str = True
                except ValueError as exc:
                    accepted = False if str(exc).startswith("Precondition") else repr(exc)
                if accepted is not expected:
                    problems.append(f"expected {expected}, got {accepted} for {args}:\n{target}")
    assert min(verdicts.values()) > 1000
    assert not problems, "\n".join(problems[:20])


@pytest.mark.parametrize(
    ("lane", "ty", "requires", "value"),
    [
        pytest.param("lean", "list[int]", "a0 != [1]", (1,), id="lean-tuple"),
        pytest.param("lean", "list[int]", "a0 != [1]", deque([1]), id="lean-deque"),
        pytest.param("lean", "list[list[int]]", "a0 != [[1]]", [(1,)], id="lean-nested-tuple"),
        pytest.param("lean", "tuple[list[int], int]", "a0[0] != [1]", ((1,), 2), id="lean-list-in-tuple"),
        pytest.param("rust", "list[int]", "all(x * x < 100 for x in a0)", [2**32], id="rust-array-overflow"),
        pytest.param("rust", "list[int]", "a0 != [1, 2]", [1, 2], id="rust-array-equality"),
        pytest.param("rust", "list[int]", "len(a0) > 1", [1], id="rust-array-length"),
        pytest.param("rust", "int | None", "a0 is None or a0 * a0 < 100", _Int64(2**32), id="rust-optional-overflow"),
        pytest.param("rust", "tuple[int, int]", "a0[0] * a0[0] < 100", (_Int64(2**32), 0), id="rust-tuple-overflow"),
        pytest.param(
            "rust", "list[list[int]]", "all(x * x < 100 for xs in a0 for x in xs)", [[_Int64(2**32)]],
            id="rust-nested-overflow",
        ),
    ],
)
def test_wrapper_rejects_inexact_values(tmp_path: Path, lane: str, ty: str, requires: str, value: Any) -> None:
    """Overflowing integers and other sequence types must not make a false precondition pass."""
    if lane == "rust" and ty == "list[int]":
        pytest.importorskip("numpy")  # `uv run --with numpy pytest tests/test_contract_fuzz.py`
    params = [ty, "Pt"]
    source = PRELUDE + _target("f", params, "int", [f"@requires(lambda a0, a1: {requires})"])
    ffi, _ = _load_wrapper(tmp_path, lane, source, [("f", params)])
    with pytest.raises(ValueError, match="Precondition"):
        ffi.f(value, ffi.Pt(x=1, ok=True))


@pytest.mark.parametrize("lane", ["lean", "rust"])
def test_precondition_check_is_off_by_default_and_warns_without_a_spec(tmp_path: Path, lane: str) -> None:
    rules = {"f": "@requires(lambda a0, a1: a0 > 0)", "g": "@requires(lambda a0, a1: a0 > 0)", "h": "@ensures(lambda a0, a1, res: res == 0)"}
    targets = [(name, ["int", "Pt"]) for name in rules]
    source = PRELUDE + "".join(_target(name, params, "int", [rules[name]]) for name, params in targets)
    ffi, spec_path = _load_wrapper(tmp_path, lane, source, targets)
    point = ffi.Pt(x=1, ok=True)
    with pytest.raises(ValueError, match="Precondition"):
        ffi.f(-5, point)
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        assert ffi.h(-5, point) == 0  # it has no rule, so there is nothing to warn about
    default = _load(f"_{tmp_path.name}_default", tmp_path / "dist" / "fuzz_ffi.py")
    assert default.f(-5, point) == 0

    spec_path.unlink()
    unchecked = _load(f"_{tmp_path.name}_without_spec", tmp_path / "dist" / "fuzz_ffi.py")
    setattr(unchecked, "CHECK_REQUIRES", True)
    with pytest.warns(RuntimeWarning, match="`@requires` of `g` is not checked"):
        assert unchecked.g(-5, point) == 0


@pytest.mark.parametrize("lane", ["lean", "rust"])
def test_precondition_check_works_when_only_the_spec_uses_dataclasses(tmp_path: Path, lane: str) -> None:
    source = PRELUDE + _target("f", ["int"], "int", ["@requires(lambda a0: Pt(a0, True) != Pt(5, True))"])
    assert "from __future__ import annotations" in source
    ffi, _ = _load_wrapper(tmp_path, lane, source, [("f", ["int"])])
    assert ffi.f(4) == 0
    with pytest.raises(ValueError, match="Precondition"):
        ffi.f(5)


def test_struct_fields_reach_the_precondition_exactly(tmp_path: Path) -> None:
    source = PRELUDE + _target("f", ["Row"], "int", ["@requires(lambda a0: all(x * x < 100 for x in a0.items))"])
    ffi, _ = _load_wrapper(tmp_path, "rust", source, [("f", ["Row"])])
    assert ffi.f(ffi.Row(items=(_Int64(3),), pair=(1, True))) == 0
    with pytest.raises(ValueError, match="Precondition"):
        ffi.f(ffi.Row(items=(_Int64(2**32),), pair=(1, True)))


def test_arrays_are_converted_unless_only_their_length_matters() -> None:
    def measured(*rules: str) -> set[tuple[str, str]]:
        return _only_measured("\n".join([*(f"@{rule}" for rule in rules), "def f(a, b): ...", ""]))

    assert measured("requires(lambda a, b: len(a) > 0)") == {("f", "a"), ("f", "b")}
    assert measured("requires(lambda a, b: len(a) > 0)", "requires(lambda a, b: a[0] < len(b))") == {("f", "b")}
    assert measured("requires(lambda a, b: any(len(a) > 0 for a in b))") == set()
    assert measured("requires(lambda a, b: len(a + b) > 0)") == set()
    assert measured("requires(rule)") == measured("requires(pred=lambda a, b: a == b)") == set()
    assert measured("pyspec.requires(lambda a, b: a == b)") == set()
