"""Hypothesis differential fuzzing: CPython vs. Lean 4.36.0 (`lake env lean`) `#eval`.

Validates 1-to-1 semantic fidelity across:
1. Python `//` and `%` vs. `PyCompat.pyDiv` / `PyCompat.pyMod` (all 4 sign quadrants + `ZeroDivisionError`).
2. Python `xs[i]` and `xs[i] = v` vs. `PyCompat.pyGet` / `PyCompat.pySet` (negative indices, empty lists, `IndexError`).
3. Python `xs[a:b]` vs. `PyCompat.pySlice` (negative bounds, clamping, inverted ranges, `None` endpoints).
4. `pyspec.predicates` vs. Lean `SpecCore` (`Sorted`, `SortedRange`, `Partitioned`, `Perm`, `AllUnique`,
   `SameElems`, `EqOutside`, `SumRange`, `MaxRange`, `MinRange`, `FirstIndexOf`).
5. End-to-end `py2lean`-transpiled Python functions executed under Lean `#eval` vs. CPython.
"""

from __future__ import annotations

import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

from pyspec.predicates import (
    all_unique,
    eq_outside,
    first_index_of,
    max_range,
    min_range,
    partitioned,
    perm,
    same_elems,
    sorted_list,
    sorted_range,
    sum_range,
)
from pyspec.transpiler import transpile_source

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
LEAN_DIR = REPO_ROOT / "lean"


def _lean_int(n: int) -> str:
    return f"({n} : Int)" if n < 0 else str(n)


def _lean_int_array(xs: list[int]) -> str:
    return "#[" + ", ".join(_lean_int(x) for x in xs) + "]"


def _lean_opt_int(x: int | None) -> str:
    return "none" if x is None else f"(some {_lean_int(x)})"


def _run_lean_eval_lines(lean_code: str) -> list[str]:
    """Run a temporary Lean file via `lake env lean` and return printed stdout lines."""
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
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}\nCODE:\n{lean_code}"
        )
        return [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    finally:
        tmp_path.unlink(missing_ok=True)


def _sample_hypothesis(strategy: st.SearchStrategy[Any], count: int) -> list[Any]:
    """Deterministically collect `count` Hypothesis-generated examples for batched Lean `#eval`."""
    collected: list[Any] = []

    @settings(
        max_examples=count,
        derandomize=True,
        database=None,
        suppress_health_check=[HealthCheck.too_slow],
    )
    @given(strategy)
    def _collect(val: Any) -> None:
        collected.append(val)

    _collect()
    return collected


LEAN_FMT_HELPERS = """
def fmtExceptInt : Except PyError Int → String
  | .ok v => s!"OK:{v}"
  | .error .zeroDivisionError => "ERR:ZeroDivisionError"
  | .error .indexError => "ERR:IndexError"
  | .error .valueError => "ERR:ValueError"
  | .error .keyError => "ERR:KeyError"

def fmtExceptArr : Except PyError (Array Int) → String
  | .ok arr => s!"OK:{arr.toList}"
  | .error .zeroDivisionError => "ERR:ZeroDivisionError"
  | .error .indexError => "ERR:IndexError"
  | .error .valueError => "ERR:ValueError"
  | .error .keyError => "ERR:KeyError"
"""


def test_differential_pydiv_pymod_against_cpython() -> None:
    edge_cases = [
        (7, 2),
        (-7, 2),
        (7, -2),
        (-7, -2),
        (0, 5),
        (0, -5),
        (-6, 3),
        (6, -3),
        (5, 0),
        (-5, 0),
        (0, 0),
    ]
    fuzzed = _sample_hypothesis(
        st.tuples(st.integers(-100, 100), st.integers(-15, 15)), count=100
    )
    cases = edge_cases + fuzzed

    expected: list[str] = []
    lean_items: list[str] = []
    for a, b in cases:
        if b == 0:
            expected.append("ERR:ZeroDivisionError|ERR:ZeroDivisionError")
        else:
            expected.append(f"OK:{a // b}|OK:{a % b}")
        lean_items.append(f"({_lean_int(a)}, {_lean_int(b)})")

    lean_code = (
        "import PyCompat\nopen PyCompat\n"
        + LEAN_FMT_HELPERS
        + "def cases : List (Int × Int) := [\n  "
        + ",\n  ".join(lean_items)
        + "\n]\n#eval show IO Unit from do\n"
        + '  for (a, b) in cases do\n'
        + '    IO.println s!"{fmtExceptInt (pyDiv a b)}|{fmtExceptInt (pyMod a b)}"\n'
    )
    actual = _run_lean_eval_lines(lean_code)
    assert actual == expected


def test_differential_pyget_pyset_pyslice_against_cpython() -> None:
    get_set_cases = [([], 0, 9), ([], -1, 9), ([10], -1, 42), ([10], -2, 42), ([10], 1, 42)]
    get_set_cases += _sample_hypothesis(
        st.tuples(
            st.lists(st.integers(-20, 20), max_size=8),
            st.integers(-10, 10),
            st.integers(-20, 20),
        ),
        count=80,
    )

    expected_gs: list[str] = []
    gs_items: list[str] = []
    for xs, idx, val in get_set_cases:
        try:
            g_py = f"OK:{xs[idx]}"
        except IndexError:
            g_py = "ERR:IndexError"
        xs_copy = xs.copy()
        try:
            xs_copy[idx] = val
            s_py = f"OK:{xs_copy}"
        except IndexError:
            s_py = "ERR:IndexError"
        expected_gs.append(f"{g_py}|{s_py}")
        gs_items.append(f"({_lean_int_array(xs)}, {_lean_int(idx)}, {_lean_int(val)})")

    slice_cases: list[tuple[list[int], int | None, int | None]] = [
        ([], None, None),
        ([], -2, 5),
        ([1, 2, 3, 4], -2, None),
        ([1, 2, 3, 4], None, -1),
        ([1, 2, 3, 4], 3, 1),
        ([1, 2, 3, 4], -100, 100),
    ]
    slice_cases += _sample_hypothesis(
        st.tuples(
            st.lists(st.integers(-20, 20), max_size=8),
            st.none() | st.integers(-10, 10),
            st.none() | st.integers(-10, 10),
        ),
        count=80,
    )
    expected_sl: list[str] = []
    sl_items: list[str] = []
    for xs, lo, hi in slice_cases:
        expected_sl.append(f"SL:{xs[lo:hi]}")
        sl_items.append(f"({_lean_int_array(xs)}, {_lean_opt_int(lo)}, {_lean_opt_int(hi)})")

    lean_code = (
        "import PyCompat\nopen PyCompat\n"
        + LEAN_FMT_HELPERS
        + "def gsCases : List (Array Int × Int × Int) := [\n  "
        + ",\n  ".join(gs_items)
        + "\n]\ndef slCases : List (Array Int × Option Int × Option Int) := [\n  "
        + ",\n  ".join(sl_items)
        + "\n]\n#eval show IO Unit from do\n"
        + "  for (xs, idx, val) in gsCases do\n"
        + '    IO.println s!"{fmtExceptInt (pyGet xs idx)}|{fmtExceptArr (pySet xs idx val)}"\n'
        + "  for (xs, lo, hi) in slCases do\n"
        + '    IO.println s!"SL:{(pySlice xs lo hi).toList}"\n'
    )
    actual = _run_lean_eval_lines(lean_code)
    assert actual == expected_gs + expected_sl


def test_differential_pyspec_predicates_vs_speccore() -> None:
    cases = _sample_hypothesis(
        st.tuples(
            st.lists(st.integers(-15, 15), max_size=7),
            st.lists(st.integers(-15, 15), max_size=7),
            st.integers(-2, 9),
            st.integers(-2, 9),
            st.integers(-15, 15),
        ),
        count=60,
    )

    expected: list[str] = []
    lean_items: list[str] = []
    for xs, ys, lo, hi, target in cases:
        mid = max(lo, min(hi, (lo + hi) // 2))
        py_tuple = (
            sorted_list(xs),
            sorted_range(xs, lo, hi),
            partitioned(xs, lo, mid, hi),
            perm(xs, ys),
            all_unique(xs),
            same_elems(xs, ys),
            eq_outside(xs, ys, lo, hi),
            sum_range(xs, lo, hi),
            max_range(xs, lo, hi),
            min_range(xs, lo, hi),
            first_index_of(xs, target),
        )
        expected.append(
            "|".join(
                [
                    "true" if py_tuple[0] else "false",
                    "true" if py_tuple[1] else "false",
                    "true" if py_tuple[2] else "false",
                    "true" if py_tuple[3] else "false",
                    "true" if py_tuple[4] else "false",
                    "true" if py_tuple[5] else "false",
                    "true" if py_tuple[6] else "false",
                    str(py_tuple[7]),
                    "none" if py_tuple[8] is None else f"some {py_tuple[8]}",
                    "none" if py_tuple[9] is None else f"some {py_tuple[9]}",
                    "none" if py_tuple[10] is None else f"some {py_tuple[10]}",
                ]
            )
        )
        lo_n = max(0, lo)
        mid_n = max(0, mid)
        hi_n = max(0, hi)
        lean_items.append(
            f"({_lean_int_array(xs)}, {_lean_int_array(ys)}, {lo_n}, {mid_n}, {hi_n}, {_lean_int(target)})"
        )

    lean_code = (
        "import SpecCore\nopen SpecCore\n"
        "def fmtOptInt : Option Int → String | none => \"none\" | some v => s!\"some {v}\"\n"
        "def fmtOptNat : Option Nat → String | none => \"none\" | some v => s!\"some {v}\"\n"
        "def predCases : List (Array Int × Array Int × Nat × Nat × Nat × Int) := [\n  "
        + ",\n  ".join(lean_items)
        + "\n]\n#eval show IO Unit from do\n"
        + "  for (xs, ys, lo, mid, hi, target) in predCases do\n"
        + '    IO.println s!"{decide (Sorted xs)}|{decide (SortedRange xs lo hi)}|'
        + "{decide (Partitioned xs lo mid hi)}|{decide (Perm xs ys)}|"
        + "{decide (AllUnique xs)}|{decide (SameElems xs ys)}|"
        + "{decide (EqOutside xs ys lo hi)}|{SumRange xs lo hi}|"
        + "{fmtOptInt (MaxRange xs lo hi)}|{fmtOptInt (MinRange xs lo hi)}|"
        + '{fmtOptNat (FirstIndexOf xs target)}"\n'
    )
    actual = _run_lean_eval_lines(lean_code)
    assert actual == expected


def test_differential_py2lean_transpiled_function_vs_cpython() -> None:
    py_source = '''
def transform_tail(xs: list[int], d: int) -> list[int]:
    """Scale each element by floored division and add tail modulo."""
    tail: int = xs[-1]
    rem: int = tail % d
    out: list[int] = []
    for i in range(len(xs)):
        out.append((xs[i] // d) + rem)
    return out
'''
    lean_module = transpile_source(py_source, namespace="DiffTest", run_stage1=True)
    assert "import PyCompat" in lean_module

    ns: dict[str, Any] = {}
    exec(compile(py_source, "<py_source>", "exec"), ns)  # noqa: S102
    py_fn = ns["transform_tail"]

    cases = [([], 3), ([1, 2], 0), ([-7, 5, -3], -2), ([-7, 5, -3], 2)]
    cases += _sample_hypothesis(
        st.tuples(st.lists(st.integers(-30, 30), max_size=7), st.integers(-8, 8)),
        count=75,
    )

    expected: list[str] = []
    lean_items: list[str] = []
    for xs, d in cases:
        try:
            res = py_fn(xs.copy(), d)
            expected.append(f"OK:{res}")
        except IndexError:
            expected.append("ERR:IndexError")
        except ZeroDivisionError:
            expected.append("ERR:ZeroDivisionError")
        lean_items.append(f"({_lean_int_array(xs)}, {_lean_int(d)})")

    full_lean = (
        lean_module
        + "\nopen PyCompat\n"
        + LEAN_FMT_HELPERS
        + "def transCases : List (Array Int × Int) := [\n  "
        + ",\n  ".join(lean_items)
        + "\n]\n#eval show IO Unit from do\n"
        + "  for (xs, d) in transCases do\n"
        + "    IO.println (fmtExceptArr (DiffTest.transform_tail_spec xs d))\n"
    )
    actual = _run_lean_eval_lines(full_lean)
    assert actual == expected
