"""Tuples in contract lambdas must produce Lean that elaborates, and optionals must mean the same in Lean."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest

from pyspec.ffi_gen import LEAN_DIR
from pyspec.transpiler import TranspileError, transpile_file_split, transpile_source

_HEAD = """from __future__ import annotations
from dataclasses import dataclass
from typing import TypeAlias
from pyspec import count_p, ensures, requires, target

@dataclass(frozen=True)
class Yes:
    n: int

@dataclass(frozen=True)
class No:
    pass

Ans: TypeAlias = Yes | No

"""

# (parameters, result type, `@ensures` body, expected Lean fragment)
_ACCEPTED = [
    ("xs: list[int]", "tuple[list[int], int]", "res[0] == xs and res[1] == len(xs)", "((res).1)"),
    ("a: int", "tuple[int, bool, int]", "res[1] and res[2] == a", "((res).2.2)"),
    ("p: tuple[int, int]", "int", "res == p[0] + p[1]", "((p).1)"),
    ("ps: list[tuple[int, int]]", "bool", "res == all(p[0] <= p[1] for p in ps)", "((p).1)"),
    ("xs: list[int]", "tuple[list[int], bool]", "res == (xs, len(xs) > 0)", "(xs, (decide "),
    ("a: int", "tuple[bool, int]", "res == (0 <= a < 9, a)", "((decide "),
    ("a: int", "tuple[int, bool]", "res == (a, a > 0 and a < 9)", "(a, (decide "),
    ("a: int", "tuple[bool, int]", "res == ((a > 0) if a != 3 else False, a)", "((decide "),
    ("a: int", "tuple[int, list[bool]]", "res == (a, [a > 0, a == 1])", "#[(decide "),
    ("xs: list[int]", "tuple[int, bool]", "res == (0, all(x > 0 for x in xs))", "(decide ((∀ "),
    ("a: int", "tuple[int, bool]", "res == (a, all(i < 5 for i in range(a)))", "(decide ((∀ "),
    ("a: int", "tuple[int, bool]", "res == (a, any(i == 5 for i in range(1, a)))", "(decide ((∃ "),
    ("a: bool", "tuple[bool, bool]", "res == (a, not a)", "(a, (!(a)))"),
    # `p` in the comprehension is a list, not the tuple parameter it shadows.
    ("p: tuple[int, int], xs: list[list[int]]", "bool", "all(len(p) >= 0 for p in xs)", ".size : Int)"),
    ("s: str", "int", "res == len(s)", "String.length (s)"),
    ("ws: list[str]", "bool", "res == all(len(w) > 1 for w in ws)", "String.length (w)"),
    # A plain value becomes `some` where Lean does not add it ...
    ("a: int", "int | None", "res == -a", "(res) = ((some "),
    ("a: int", "bool | None", "res == (a > 0)", "(some ((decide "),
    ("a: int", "int | None", "res == (a if a > 0 else None)", "then (some (a)) else none"),
    ("a: int", "int | None", "res == (None if a > 0 else -a)", "then none else (some "),
    ("a: int", "list[int | None]", "res == [a, None]", "#[(some (a)), none]"),
    ("a: int", "tuple[int, int | None]", "res == (a, a)", "(a, (some (a)))"),
    ("a: int, xs: list[int | None]", "bool", "res == (a in xs)", "((some (a))) ∈ (xs)"),
    ("a: int, xs: list[int | None]", "list[int | None]", "res == xs + [a]", "(xs) ++ (#[(some (a))])"),
    ("a: int", "int", "res == len([None, a])", "#[none, (some (a))]"),
    ("a: int", "bool", "res == ([None, a] != [None, a])", "#[none, (some (a))]"),
    ("a: int, bs: list[bool]", "bool", "res == ((a > 0) in bs)", "((decide (((a) > ((0 : Int)))))) ∈ (bs)"),
    ("a: int, bs: list[bool]", "int", "res == count_p(lambda b: b and a > 0, bs, 0, 3)", "(fun (b : Bool) => "),
    # ... and the text of contracts that Lean always accepted stays the same, because locked specs contain it.
    ("a: int", "int | None", "res == a", "(res) = (a)"),
    ("a: int", "int | None", "res == (None if a > 0 else a)", "then none else a)"),
    ("a: int", "list[int | None]", "res == [None, a]", "(res) = (#[none, a])"),
]


def _transpile(path: Path, params: str, ret: str, ensures: str) -> str:
    names = ", ".join(p.split(":")[0] for p in params.replace("tuple[int, int]", "tuple").split(", "))
    path.write_text(
        f"{_HEAD}@target\n@ensures(lambda {names}, res: {ensures})\ndef f({params}) -> {ret}: ...\n", encoding="utf-8"
    )
    split = transpile_file_split(path, types_namespace="GeneratedTypes", spec_namespace=f"Case_{path.stem}")
    return "\n".join(ln for ln in split.spec_lean.splitlines() if not ln.startswith("import ")).replace(
        "open SpecCore GeneratedTypes", "open SpecCore"
    )


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
def test_tuple_formulas_elaborate(tmp_path: Path) -> None:
    modules: list[str] = []
    for i, (params, ret, ensures, fragment) in enumerate(_ACCEPTED):
        lean = _transpile(tmp_path / f"c{i}.py", params, ret, ensures)
        assert fragment in lean, lean
        modules.append(lean)
    combined = tmp_path / "Cases.lean"
    combined.write_text("import SpecCore\n" + "\n".join(modules), encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", str(combined)], cwd=LEAN_DIR, capture_output=True, text=True, timeout=120, check=False
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


@pytest.mark.parametrize(
    ("params", "ret", "ensures", "message"),
    [
        ("a: Ans", "tuple[int, bool]", "res == (0, a == No())", "@spec function"),
        ("a: int", "tuple[int, bool]", "res[2] == a", "indexing"),
        ("a: int", "tuple[int, bool]", "res[-1]", "indexing"),
        ("a: int", "tuple[int, int]", "res[a] == 0", "indexing"),
    ],
)
def test_untranslatable_tuple_formulas_are_rejected_before_lean(
    tmp_path: Path, params: str, ret: str, ensures: str, message: str
) -> None:
    with pytest.raises(TranspileError, match=message):
        _transpile(tmp_path / "bad.py", params, ret, ensures)


_OPTIONAL_HEAD = """from __future__ import annotations
from dataclasses import dataclass
from typing import Optional
from pyspec import PropLike, count_p, ensures, forall, get_opt, get_or, slice_list, spec, target

@dataclass(frozen=True)
class Box:
    v: int | None
    k: int

"""


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
def test_as_patterns_match_none_like_python(tmp_path: Path) -> None:
    """`_ as v` and `None as v` also match an optional that is `None`."""
    arms = {
        "wildcard": "case Box(_ as v, 0):\n            return v is None or k == 0",
        "capture": "case Box(w as v, 0):\n            return v is None or w is None or k == 0",
        "none": "case Box(None as v, _):\n            return v is None",
        "literal": "case Box(1 as v, _):\n            return v == 1",
        "keyword": "case Box(k=0, v=_ as v):\n            return True",
    }
    source = _OPTIONAL_HEAD
    for name, arm in arms.items():
        for decorator, result in (("@spec", "bool"), ("@target", "bool"), ("@spec", "PropLike")):
            suffix = {"@target": "target", "@spec": result}[decorator]
            source += f"{decorator}\ndef {name}_{suffix}(b: Box, k: int) -> {result}:\n    match b:\n        {arm}\n"
            source += "        case _:\n            return False\n\n"
    source += "@spec\ndef top(o: int | None) -> bool:\n    match o:\n        case 1:\n            return False\n"
    source += "        case _ as v:\n            return v is None or o == 2\n"
    module: dict[str, Any] = {"__name__": __name__}
    exec(compile(source, "optionals.py", "exec"), module)
    lean = [transpile_source(source, namespace="Optionals"), "open Optionals"]
    values = {"none": None, "(some 1)": 1, "(some 2)": 2}
    for text, value in values.items():
        lean.append(f"example : top {text} = {str(module['top'](value)).lower()} := by decide")
        for name in arms:
            for k in (0, 1):
                expected = str(module[f"{name}_bool"](module["Box"](value, k), 0)).lower()
                for suffix in ("bool", "target_spec"):
                    lean.append(f"example : {name}_{suffix} (Box.mk {text} {k}) 0 = {expected} := by decide")
                proposition = f"{name}_PropLike (Box.mk {text} {k}) 0"
                lean.append(f"example : {proposition if expected == 'true' else f'¬ {proposition}'} := by simp [{name}_PropLike]")
    file = tmp_path / "Optionals.lean"
    file.write_text("\n".join([*lean, ""]), encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", str(file)], cwd=LEAN_DIR, capture_output=True, text=True, timeout=240, check=False
    )
    assert proc.returncode == 0, proc.stdout[:3000]


@pytest.mark.parametrize(
    "definition",
    [
        *(
            f"@target\ndef f(a: {ty}) -> int: ...\n"
            for ty in ("Optional[Optional[int]]", "int | None | None", "Optional[int | None]", "list[Optional[None]]")
        ),
        "@target\ndef f(a: int) -> Optional[Optional[int]]: ...\n",
        "@dataclass(frozen=True)\nclass Nested:\n    v: Optional[Optional[int]]\n",
        "@target\n@ensures(lambda a, res: forall(Optional[Optional[int]], lambda x: x == x))\ndef f(a: int) -> int: ...\n",
    ],
)
def test_nested_optional_types_are_rejected(definition: str) -> None:
    with pytest.raises(TranspileError, match="An optional inside an optional"):
        transpile_source(_OPTIONAL_HEAD + definition, run_stage1=False)


_CONTRACT = "@target\n@ensures(lambda a, res: res == ({expr}))\ndef f(a: {ty}) -> bool: ...\n"
_BODY = "@spec\ndef f(a: {ty}) -> bool:\n    return {expr}\n"


@pytest.mark.parametrize(
    ("template", "ty", "expr"),
    [
        *(
            (template, *case)
            for template in (_CONTRACT, _BODY)
            for case in (
                ("list[int | None]", "get_opt(a, 0) is None"),
                ("list[None]", "get_opt(a, 0) is None"),
                ("list[int | None]", "get_opt(slice_list(a, 0, 1), 0) is None"),
            )
        ),
        (_CONTRACT, "list[list[int | None]]", "all(get_opt(b, 0) is None for b in a)"),
        (_CONTRACT, "list[list[int | None]]", "count_p(lambda b: get_opt(b, 0) is None, a, 0, 1) == 0"),
        (_BODY, "list[list[int | None]]", "len([b for b in a if get_opt(b, 0) is None]) == 0"),
        (_BODY, "list[int]", "get_opt([b if b > 0 else None for b in a], 0) is None"),
    ],
)
def test_get_opt_on_optional_elements_is_rejected(template: str, ty: str, expr: str) -> None:
    """For `a == [None]`, `get_opt(a, 0) is None` is `True` in Python, but `some none = none` is false in Lean."""
    with pytest.raises(TranspileError, match="cannot tell a missing element"):
        transpile_source(_OPTIONAL_HEAD + template.format(ty=ty, expr=expr), run_stage1=False)


def test_get_or_reads_optional_elements() -> None:
    source = _OPTIONAL_HEAD + "@spec\ndef f(a: list[int | None]) -> bool:\n    return get_or(a, 0, None) is None\n"
    assert "getD" in transpile_source(source, run_stage1=False)


_TREE = """from __future__ import annotations
from dataclasses import dataclass
from pyspec import PropLike, ensures, spec, target

@dataclass(frozen=True)
class Tree:
    v: int
    kids: list[Tree]

"""


@pytest.mark.skipif(shutil.which("lake") is None, reason="`lake` executable not found on PATH")
def test_quantifiers_and_comprehensions_work_in_bodies_and_contracts(tmp_path: Path) -> None:
    """The generated Lean must also be usable: a recursive function terminates, and `simp` sees through `all`."""
    source = _TREE + """@spec
def positive(t: Tree) -> bool:
    match t:
        case Tree(v, kids):
            return v > 0 and all(positive(k) for k in kids)

@spec
def rising(xs: list[int]) -> bool:
    return all(i <= xs[i] for i in range(len(xs)))

@spec
def large(xs: list[int], k: int) -> bool:
    return all(x > k for x in xs if x != 0)

@spec
def in_range(lo: int, hi: int, k: int) -> bool:
    return any(i == k for i in range(lo, hi))

@spec
def nonzero_outside(lo: int, hi: int, k: int) -> bool:
    return all(i != k for i in range(lo, hi) if i != 0)

@spec
def below(hi: int, k: int) -> bool:
    return any(i == k for i in range(hi))

@target
@ensures(lambda xs, res: res == [x * x for x in xs if x > 0])
@ensures(lambda xs, res: all([y > 0 for y in res]) and not any([x == 7 for x in xs]))
def squares(xs: list[int]) -> list[int]: ...
"""
    lean = transpile_source(source, namespace="Loops").rsplit("\nend Loops", 1)[0]
    file = tmp_path / "Loops.lean"
    file.write_text(
        f"""{lean}
example : positive ⟨1, #[⟨2, #[]⟩, ⟨3, #[]⟩]⟩ = true := by simp [positive]
example : positive ⟨1, #[⟨2, #[]⟩, ⟨-3, #[]⟩]⟩ = false := by simp [positive]
example : rising #[0, 1, 5] = true ∧ rising #[0, 0] = false ∧ rising #[] = true := by decide
example (xs : Array Int) (k : Int) : large xs k = true ↔ ∀ x ∈ xs, x = 0 ∨ x > k := by simp [large]
def small : List Int := [-3, -2, -1, 0, 1, 2, 3]
#guard small.all fun lo => small.all fun hi => small.all fun k =>
  in_range lo hi k == decide (lo ≤ k ∧ k < hi)
    && nonzero_outside lo hi k == decide (k = 0 ∨ ¬(lo ≤ k ∧ k < hi)) && below hi k == decide (0 ≤ k ∧ k < hi)
example : squares_post #[3, -1, 2] #[9, 4] := by simp [squares_post]
example : ¬ squares_post #[3, -1, 2] #[9, 1, 4] := by simp [squares_post]
end Loops
""",
        encoding="utf-8",
    )
    proc = subprocess.run(
        ["lake", "env", "lean", str(file)], cwd=LEAN_DIR, capture_output=True, text=True, timeout=120, check=False
    )
    assert proc.returncode == 0, proc.stdout


@pytest.mark.parametrize("template", [_CONTRACT, _BODY])
@pytest.mark.parametrize("expr", ["all(a)", "any([x for x in a])", "all(x for x in a)", "all(True for x in a if x)"])
def test_all_and_any_need_bool_values(template: str, expr: str) -> None:
    """Python would use the truth value of an `int`."""
    source = template.replace("{ty}", "list[int]").replace("{expr}", expr)
    with pytest.raises(TranspileError, match="E_BOOL_INT"):
        transpile_source(source, namespace="Truthy", run_stage1=False)
