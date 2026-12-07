"""Differential Hypothesis fuzzer for `ast_lower.py`, `lean_printer.py`, and `transpile_file_split`.

Compares CPython execution against batched Lean 4.36.0 (`lake env lean`) `#eval` across:
1. String literal escaping (`\\r`, `\\t`, `\\n`, `\\\\`, `\"`, `\\x00`..`\\x1f`, `\\x7f`, Unicode),
   string pattern matching, string concatenation, and `str(int)` / `str(bool)`.
2. `if`/`elif`/`else` and `match` arm bodies introducing new local variables read after the block
   (including early-exiting branches and `if` blocks inside `for` loops).
3. Nested guarded array indexing (`«index bounds»` freshness) and `Option` narrowing.
4. Lean 4.36.0 reserved keywords as Python identifiers + nested shadowing across `for`/`match`.
5. Hypothesis-generated pure total programs combining reordered dataclass kwargs,
   tuple swaps/unpacking, short-circuit `and`/`or`, chained comparisons, list comprehensions,
   total helpers (`fdiv`, `fmod`, `get_or`, `slice_list`), and `while` loops with `variant(...)`.
6. `transpile_file_split` module isolation (`GeneratedTypes`, `GeneratedSpec`, skipping Python-only `@oracle`).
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

from pyspec.checker import check_source
from pyspec.transpiler import transpile_file_split, transpile_source

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "core" / "lean"


def _lean_int(n: int) -> str:
    return f"({n} : Int)" if n < 0 else str(n)


def _lean_int_array(xs: list[int]) -> str:
    return "#[" + ", ".join(_lean_int(x) for x in xs) + "]"


def _run_lean_eval_lines(lean_code: str, *, extra_lean_path: Path | None = None) -> list[str]:
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        pytest.skip("`lake` executable not found on PATH")
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", encoding="utf-8", delete=False
    ) as tmp:
        tmp.write(lean_code)
        tmp_path = Path(tmp.name)
    try:
        cmd = [lake_bin, "env", "lean"]
        if extra_lean_path is not None:
            # Run Lean with `LEAN_PATH` augmented via env
            import os

            env = dict(os.environ)
            cur = env.get("LEAN_PATH", "")
            env["LEAN_PATH"] = f"{extra_lean_path}:{cur}" if cur else str(extra_lean_path)
            proc = subprocess.run(
                [*cmd, str(tmp_path)],
                cwd=LEAN_DIR,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
        else:
            proc = subprocess.run(
                [*cmd, str(tmp_path)],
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


def _exec_py(source: str, func_name: str, args: tuple[Any, ...]) -> str:
    ns: dict[str, Any] = {}
    exec(compile(source, "<diff_fuzz>", "exec"), ns)
    fn = ns[func_name]
    return f"OK:{fn(*args)}"


# ---------------------------------------------------------------------------
# 1. String literal escaping & pattern-matching differential fuzzer
# ---------------------------------------------------------------------------


def test_differential_string_escaping_and_str_builtins() -> None:
    edge_strings = [
        "",
        "hello",
        "a\nb\rc\td",
        "quote\"and\\backslash",
        "nul\x00bell\x07esc\x1bdel\x7f",
        "/- comment -/ -- line",
        's!"{interpolated}"',
        "λ∀∃→«guillemets»🚀中文",
        "\r\n\t\x01\x02\x1f",
    ]
    nasty_alphabet = st.sampled_from(
        list('abc01\\"\'\n\r\t\x00\x01\x07\x0b\x0c\x1b\x7f/-{}λ«»🚀')
    )
    fuzzed_strings = _sample_hypothesis(
        st.text(alphabet=nasty_alphabet, min_size=0, max_size=12), count=40
    )
    all_strings = edge_strings + fuzzed_strings

    fn_defs: list[str] = []
    for idx, s in enumerate(all_strings):
        lit = repr(s)
        fn_defs.append(
            f"def sfn_{idx}(n: int, b: bool) -> str:\n"
            f"    base: str = {lit}\n"
            f"    match base:\n"
            f"        case {lit}:\n"
            f"            return base + '|' + str(n) + ':' + str(b)\n"
            f"        case _:\n"
            f"            return 'MISMATCH'\n"
        )

    src = "\n".join(fn_defs)
    chk = check_source(src, run_stage1=False)
    assert chk.ok, [str(e) for e in chk.all_errors]
    lean_src = transpile_source(src, namespace="StrEscFuzz", run_stage1=False)

    expected: list[str] = []
    eval_lines: list[str] = []
    ns: dict[str, Any] = {}
    exec(compile(src, "<str_fuzz>", "exec"), ns)

    for idx in range(len(all_strings)):
        n_val = -idx if idx % 2 == 1 else idx
        b_val = idx % 3 == 0
        py_str = ns[f"sfn_{idx}"](n_val, b_val)
        expected.append(str([ord(c) for c in py_str]))
        lean_call = f"StrEscFuzz.sfn_{idx}_spec {_lean_int(n_val)} {'true' if b_val else 'false'}"
        eval_lines.append(f'  IO.println (toString (({lean_call}).toList.map Char.toNat))')

    harness = lean_src + "\n#eval show IO Unit from do\n" + "\n".join(eval_lines) + "\n"
    actual = _run_lean_eval_lines(harness)
    assert actual == expected


# ---------------------------------------------------------------------------
# 2. `if`/`elif`/`else` & `match` local-binding scope + nested index guards
# ---------------------------------------------------------------------------


CONTROL_FLOW_AND_GUARDS_SOURCE = """
from dataclasses import dataclass
from typing import TypeAlias
from pyspec.predicates import fdiv, fmod, get_or

@dataclass(frozen=True)
class Left:
    v: int

@dataclass(frozen=True)
class Right:
    w: int

Choice: TypeAlias = Left | Right

def if_introduces_local(flag: bool, a: int, b: int) -> int:
    if flag:
        chosen: int = a * 2
    else:
        chosen = b + 5
    return chosen + 1

def elif_chain_introduces_local(k: int) -> int:
    if k < 0:
        res: int = -10
    elif k == 0:
        res = 0
    else:
        res = k * 3
    return res + 7

def if_early_exit_introduces_local(flag: bool, n: int) -> int:
    if flag:
        val: int = n * 4
    else:
        return -99
    return val + 1

def if_inside_for_introduces_local(n: int) -> int:
    acc: int = 0
    for i in range(n):
        if fmod(i, 2) == 0:
            delta: int = i
        else:
            delta = -i
        acc += delta
    return acc

def if_total_ops_introduces_local(flag: bool, a: int, b: int, xs: list[int], i: int) -> int:
    if flag:
        picked: int = fdiv(a, b)
    else:
        picked = get_or(xs, i, -42)
    return picked + 10

def match_body_introduces_local(c: Choice) -> int:
    match c:
        case Left(v):
            out: int = v * 2
        case Right(w):
            out = w + 100
    return out + 1

def match_early_exit_introduces_local(c: Choice) -> int:
    match c:
        case Left(v):
            out: int = v * 3
        case Right(_):
            return -5
    return out + 2

def nested_if_under_index_guard(xs: list[int], i: int, flag: bool) -> int:
    if i < 0 or i >= len(xs):
        return -1
    if flag:
        return xs[i]
    return xs[i] + 100

def double_index_guard(xs: list[int], i: int, ys: list[int], j: int) -> int:
    if i < 0 or i >= len(xs):
        return -1
    if j < 0 or j >= len(ys):
        return -2
    return xs[i] + ys[j]

def positive_index_guard(xs: list[int], i: int) -> int:
    if 0 <= i < len(xs):
        return xs[i] + 5
    return -1

def match_negative_int_and_or_pattern(n: int) -> int:
    '''Docstring with /- nested comment -/ markers.'''
    match n:
        case -5 | -3:
            res: int = 100
        case 0:
            res = 0
        case _:
            res = n
    return res + 1

def optional_int_compare_and_range2(opt: int | None, lo: int, hi: int) -> int:
    acc: int = 0
    for k in range(lo, hi):
        acc += k
    if opt is None:
        return acc
    if opt == 7:
        return acc + 700
    match opt:
        case None:
            return acc
        case v:
            return acc + v
"""


def test_differential_control_flow_locals_and_nested_index_guards() -> None:
    chk = check_source(CONTROL_FLOW_AND_GUARDS_SOURCE, run_stage1=True)
    assert chk.ok, [str(e) for e in chk.all_errors]
    lean_src = transpile_source(CONTROL_FLOW_AND_GUARDS_SOURCE, namespace="CfgGuard")

    # Verify nested guards did NOT shadow `«index bounds»` in generated Lean!
    assert "«index bounds 2»" in lean_src

    ns: dict[str, Any] = {}
    exec(compile(CONTROL_FLOW_AND_GUARDS_SOURCE, "<cfg_guard>", "exec"), ns)
    Left = ns["Left"]
    Right = ns["Right"]

    cases: list[tuple[str, tuple[Any, ...], str]] = [
        ("if_introduces_local", (True, 3, 4), "CfgGuard.if_introduces_local_spec true 3 4"),
        ("if_introduces_local", (False, 3, 4), "CfgGuard.if_introduces_local_spec false 3 4"),
        ("elif_chain_introduces_local", (-2,), "CfgGuard.elif_chain_introduces_local_spec (-2 : Int)"),
        ("elif_chain_introduces_local", (0,), "CfgGuard.elif_chain_introduces_local_spec 0"),
        ("elif_chain_introduces_local", (5,), "CfgGuard.elif_chain_introduces_local_spec 5"),
        ("if_early_exit_introduces_local", (True, 6), "CfgGuard.if_early_exit_introduces_local_spec true 6"),
        ("if_early_exit_introduces_local", (False, 6), "CfgGuard.if_early_exit_introduces_local_spec false 6"),
        ("if_inside_for_introduces_local", (7,), "CfgGuard.if_inside_for_introduces_local_spec 7"),
        ("if_total_ops_introduces_local", (True, 7, 2, [9], 0), "CfgGuard.if_total_ops_introduces_local_spec true 7 2 #[9] 0"),
        ("if_total_ops_introduces_local", (True, 7, 0, [9], 0), "CfgGuard.if_total_ops_introduces_local_spec true 7 0 #[9] 0"),
        ("if_total_ops_introduces_local", (False, 7, 0, [9, 8], -1), "CfgGuard.if_total_ops_introduces_local_spec false 7 0 #[9, 8] (-1 : Int)"),
        ("if_total_ops_introduces_local", (False, 7, 2, [9], 5), "CfgGuard.if_total_ops_introduces_local_spec false 7 2 #[9] 5"),
        ("match_body_introduces_local", (Left(4),), "CfgGuard.match_body_introduces_local_spec (CfgGuard.Choice.Left 4)"),
        ("match_body_introduces_local", (Right(4),), "CfgGuard.match_body_introduces_local_spec (CfgGuard.Choice.Right 4)"),
        ("match_early_exit_introduces_local", (Left(5),), "CfgGuard.match_early_exit_introduces_local_spec (CfgGuard.Choice.Left 5)"),
        ("match_early_exit_introduces_local", (Right(5),), "CfgGuard.match_early_exit_introduces_local_spec (CfgGuard.Choice.Right 5)"),
        ("nested_if_under_index_guard", ([10, 20, 30], 1, True), "CfgGuard.nested_if_under_index_guard_spec #[10, 20, 30] 1 true"),
        ("nested_if_under_index_guard", ([10, 20, 30], 1, False), "CfgGuard.nested_if_under_index_guard_spec #[10, 20, 30] 1 false"),
        ("nested_if_under_index_guard", ([10, 20, 30], -1, True), "CfgGuard.nested_if_under_index_guard_spec #[10, 20, 30] (-1 : Int) true"),
        ("double_index_guard", ([10, 20], 1, [3, 4, 5], 2), "CfgGuard.double_index_guard_spec #[10, 20] 1 #[3, 4, 5] 2"),
        ("double_index_guard", ([10, 20], 5, [3, 4, 5], 2), "CfgGuard.double_index_guard_spec #[10, 20] 5 #[3, 4, 5] 2"),
        ("double_index_guard", ([10, 20], 0, [3, 4, 5], -1), "CfgGuard.double_index_guard_spec #[10, 20] 0 #[3, 4, 5] (-1 : Int)"),
        ("positive_index_guard", ([10, 20, 30], 1), "CfgGuard.positive_index_guard_spec #[10, 20, 30] 1"),
        ("positive_index_guard", ([10, 20, 30], -1), "CfgGuard.positive_index_guard_spec #[10, 20, 30] (-1 : Int)"),
        ("positive_index_guard", ([10, 20, 30], 3), "CfgGuard.positive_index_guard_spec #[10, 20, 30] 3"),
        ("match_negative_int_and_or_pattern", (-5,), "CfgGuard.match_negative_int_and_or_pattern_spec (-5 : Int)"),
        ("match_negative_int_and_or_pattern", (-3,), "CfgGuard.match_negative_int_and_or_pattern_spec (-3 : Int)"),
        ("match_negative_int_and_or_pattern", (4,), "CfgGuard.match_negative_int_and_or_pattern_spec 4"),
        ("optional_int_compare_and_range2", (None, -2, 3), "CfgGuard.optional_int_compare_and_range2_spec none (-2 : Int) 3"),
        ("optional_int_compare_and_range2", (7, 5, 2), "CfgGuard.optional_int_compare_and_range2_spec (some 7) 5 2"),
        ("optional_int_compare_and_range2", (-4, -3, 1), "CfgGuard.optional_int_compare_and_range2_spec (some (-4 : Int)) (-3 : Int) 1"),
    ]

    expected: list[str] = []
    eval_lines: list[str] = []
    for fname, args, lean_call in cases:
        py_val = ns[fname](*args)
        expected.append(f"OK:{py_val}")
        eval_lines.append(f'  IO.println s!"OK:{{{lean_call}}}"')

    harness = (
        lean_src
        + "\n#eval show IO Unit from do\n"
        + "\n".join(eval_lines)
        + "\n"
    )
    actual = _run_lean_eval_lines(harness)
    assert actual == expected


# ---------------------------------------------------------------------------
# 3. Lean 4.36.0 reserved keywords as Python identifiers + shadowing
# ---------------------------------------------------------------------------


KEYWORDS_AND_SHADOWING_SOURCE = """
from dataclasses import dataclass

@dataclass(frozen=True)
class Record:
    where: int
    unless: int
    repeat: int
    calc: int
    nomatch: int
    theorem: int

def use_lean_keywords(
    do: int,
    then: int,
    fun: int,
    end: int,
    mut: int,
    catch: int,
    suffices: int,
) -> int:
    rec: Record = Record(
        nomatch=do,
        calc=then,
        repeat=fun,
        unless=end,
        where=mut,
        theorem=catch,
    )
    let: int = rec.where + rec.unless + rec.repeat + rec.calc + rec.nomatch + rec.theorem
    for end in range(3):
        let += end + suffices
    match rec:
        case Record(where=do, unless=then, repeat=_, calc=_, nomatch=_, theorem=_):
            let += do * 2 + then
    return let

def nested_shadowing(i: int, xs: list[int]) -> int:
    total: int = i
    for i in range(len(xs)):
        for i in range(2):
            total += i
    for x in xs:
        for x in xs:
            total += x
    return total
"""


def test_differential_lean_keywords_and_shadowing() -> None:
    chk = check_source(KEYWORDS_AND_SHADOWING_SOURCE, run_stage1=True)
    assert chk.ok, [str(e) for e in chk.all_errors]
    lean_src = transpile_source(KEYWORDS_AND_SHADOWING_SOURCE, namespace="KwShadow")

    ns: dict[str, Any] = {}
    exec(compile(KEYWORDS_AND_SHADOWING_SOURCE, "<kw_shadow>", "exec"), ns)

    kw_args = (1, 2, 3, 4, 5, 6, 7)
    sh_args = (10, [2, -3, 5])
    expected = [
        f"OK:{ns['use_lean_keywords'](*kw_args)}",
        f"OK:{ns['nested_shadowing'](*sh_args)}",
    ]
    harness = (
        lean_src
        + "\n#eval show IO Unit from do\n"
        + '  IO.println s!"OK:{KwShadow.use_lean_keywords_spec 1 2 3 4 5 6 7}"\n'
        + '  IO.println s!"OK:{KwShadow.nested_shadowing_spec 10 #[2, (-3 : Int), 5]}"\n'
    )
    actual = _run_lean_eval_lines(harness)
    assert actual == expected


# ---------------------------------------------------------------------------
# 4. Hypothesis Expression & Evaluation-Order Differential Fuzzer
# ---------------------------------------------------------------------------


def _build_total_leaf(kind: str) -> str:
    if kind == "fdiv":
        return "fdiv(a, d)"
    if kind == "fmod":
        return "fmod(a, d)"
    if kind == "get_or_i":
        return "get_or(xs, i, b)"
    if kind == "get_or_last":
        return "get_or(xs, len(xs) - 1, -7)"
    if kind == "slice_len":
        return "len(slice_list(xs, i, b))"
    return "(a + b)"


_LEAF_KINDS = ["fdiv", "fmod", "get_or_i", "get_or_last", "slice_len", "pure"]


def _build_eval_order_program(
    idx: int,
    k1: str,
    k2: str,
    k3: str,
    pattern: str,
    kw_reversed: bool,
) -> str:
    e1 = _build_total_leaf(k1)
    e2 = _build_total_leaf(k2)
    e3 = _build_total_leaf(k3)

    if pattern == "kwarg_ctor":
        if kw_reversed:
            ctor = f"Triple(c={e3}, a={e1}, b={e2})"
        else:
            ctor = f"Triple(a={e1}, b={e2}, c={e3})"
        body = (
            f"    t: Triple = {ctor}\n"
            "    return t.a * 100 + t.b * 10 + t.c"
        )
    elif pattern == "short_circuit_and_or":
        body = (
            f"    if (d != 0 and {e1} > 0) or ({e2} == {e3}):\n"
            f"        res: int = {e3} + 1\n"
            "    else:\n"
            f"        res = {e1} - 1\n"
            "    return res"
        )
    elif pattern == "list_comp_elem":
        body = (
            f"    ys: list[int] = [x + {e1} for x in xs if x >= {e2}]\n"
            f"    return len(ys) * 10 + get_or(ys, 0, {e3})"
        )
    elif pattern == "list_comp_range":
        body = (
            f"    ys: list[int] = [xs[j] + j for j in range(len(xs)) if j != {e2}]\n"
            f"    return len(ys) * 10 + get_or(ys, 0, {e1}) + {e3}"
        )
    elif pattern == "ternary_ifexp":
        body = (
            f"    v: int = {e1} if {e2} > 0 else {e3}\n"
            "    return v * 3"
        )
    elif pattern == "tuple_swap_unpack":
        body = (
            f"    p, q = {e1}, {e2}\n"
            "    p, q = q, p\n"
            f"    return p * 10 + q + {e3}"
        )
    elif pattern == "chained_cmp":
        body = (
            f"    if {e1} <= {e2} < {e3}:\n"
            "        return 1\n"
            "    return 0"
        )
    elif pattern == "slice_and_while":
        body = (
            "    sl: list[int] = slice_list(xs, i, b)\n"
            "    k: int = len(sl)\n"
            "    acc: int = 0\n"
            "    while k > 0:\n"
            "        variant(k)\n"
            "        acc += get_or(sl, k - 1, 0)\n"
            "        k -= 1\n"
            f"    return acc + {e1}"
        )
    else:
        body = f"    return ({e1} + {e2}) - {e3}"

    return (
        f"def fuzz_{idx}(a: int, b: int, d: int, i: int, xs: list[int]) -> int:\n"
        + body
        + "\n"
    )


def test_hypothesis_eval_order_and_printer_differential_fuzzer() -> None:
    """50 Hypothesis-generated pure total programs must match CPython vs. Lean 100%."""
    prog_strat = st.tuples(
        st.sampled_from(_LEAF_KINDS),
        st.sampled_from(_LEAF_KINDS),
        st.sampled_from(_LEAF_KINDS),
        st.sampled_from(
            [
                "kwarg_ctor",
                "short_circuit_and_or",
                "list_comp_elem",
                "list_comp_range",
                "ternary_ifexp",
                "tuple_swap_unpack",
                "chained_cmp",
                "slice_and_while",
                "arith",
            ]
        ),
        st.booleans(),
    )
    specs = _sample_hypothesis(prog_strat, count=50)

    header = (
        "from dataclasses import dataclass\n"
        "from pyspec.decorators import variant\n"
        "from pyspec.predicates import fdiv, fmod, get_or, slice_list\n\n"
        "@dataclass(frozen=True)\n"
        "class Triple:\n"
        "    a: int\n"
        "    b: int\n"
        "    c: int\n\n"
    )
    funcs = [
        _build_eval_order_program(idx, k1, k2, k3, pat, kw_rev)
        for idx, (k1, k2, k3, pat, kw_rev) in enumerate(specs)
    ]
    full_src = header + "\n".join(funcs)

    chk = check_source(full_src, run_stage1=False)
    assert chk.ok, [str(e) for e in chk.all_errors]
    lean_src = transpile_source(full_src, namespace="EvalOrderFuzz", run_stage1=False)
    lean_src = lean_src.replace(
        "namespace EvalOrderFuzz",
        "set_option linter.unusedVariables false\n\nnamespace EvalOrderFuzz",
        1,
    )

    input_vectors: list[tuple[int, int, int, int, list[int]]] = [
        (-7, 2, -2, 0, [10, 20, 30]),
        (7, 3, 0, 99, [10]),
        (5, -1, 0, -5, []),
        (-9, 4, 2, -1, [4, -5, 6]),
        (0, 1, 3, 2, [1, 2]),
    ]

    ns: dict[str, Any] = {}
    exec(compile(full_src, "<eval_order>", "exec"), ns)

    expected: list[str] = []
    eval_lines: list[str] = []
    for idx in range(len(specs)):
        fname = f"fuzz_{idx}"
        for a, b, d, i, xs in input_vectors:
            py_val = ns[fname](a, b, d, i, xs.copy())
            expected.append(f"{fname}:OK:{py_val}")
            call = (
                f"EvalOrderFuzz.{fname}_spec {_lean_int(a)} {_lean_int(b)} "
                f"{_lean_int(d)} {_lean_int(i)} {_lean_int_array(xs)}"
            )
            eval_lines.append(f'  IO.println s!"{fname}:OK:{{{call}}}"')

    harness = (
        lean_src
        + "\n#eval show IO Unit from do\n"
        + "\n".join(eval_lines)
        + "\n"
    )
    actual = _run_lean_eval_lines(harness)
    assert len(actual) == len(expected)
    for got, want in zip(actual, expected, strict=True):
        assert got == want, f"Eval-order divergence! Lean={got!r}, Python={want!r}"


# ---------------------------------------------------------------------------
# 5. `transpile_file_split` isolation & compilation check
# ---------------------------------------------------------------------------


SPLIT_MODULE_SOURCE = """
from dataclasses import dataclass
from typing import TypeAlias
from pyspec.decorators import ensures, oracle, requires, spec, target

@dataclass(frozen=True)
class Leaf:
    val: int

@dataclass(frozen=True)
class Branch:
    left: "Tree"
    right: "Tree"

Tree: TypeAlias = Leaf | Branch

@spec
def tree_sum(t: Tree) -> int:
    match t:
        case Leaf(v):
            return v
        case Branch(l, r):
            return tree_sum(l) + tree_sum(r)

@target
@requires(lambda t: tree_sum(t) >= 0)
@ensures(lambda t, res: res == tree_sum(t))
def compute_sum(t: Tree) -> int:
    ...

@oracle(for_="compute_sum")
def brute_sum(t: Tree) -> int:
    match t:
        case Leaf(v):
            out: int = v
        case Branch(l, r):
            out = brute_sum(l) + brute_sum(r)
    return out
"""


def test_transpile_file_split_isolation_and_lean_eval(tmp_path: Path) -> None:
    spec_path = tmp_path / "tree_spec.py"
    spec_path.write_text(SPLIT_MODULE_SOURCE, encoding="utf-8")

    # Note: quoted forward ref `"Tree"` is not supported by `lower_type_ast`; use `from __future__ import annotations`.
    src_with_future = "from __future__ import annotations\n" + SPLIT_MODULE_SOURCE.replace('"Tree"', "Tree")
    spec_path.write_text(src_with_future, encoding="utf-8")

    res = check_source(src_with_future, run_stage1=True)
    assert res.ok, [str(e) for e in res.all_errors]

    split = transpile_file_split(spec_path)
    assert split.types_lean is not None

    # Isolation invariants:
    assert "import " not in split.types_lean
    assert "inductive Tree where" in split.types_lean
    assert "import GeneratedTypes" in split.spec_lean
    assert "brute_sum" not in split.spec_lean

    # Compile and evaluate both split files together in Lean 4.36.0!
    lake_bin = shutil.which("lake")
    if lake_bin is None:
        pytest.skip("`lake` executable not found on PATH")

    lean_out = tmp_path / "lean_split"
    lean_out.mkdir()
    (lean_out / "GeneratedTypes.lean").write_text(split.types_lean, encoding="utf-8")
    (lean_out / "GeneratedSpec.lean").write_text(split.spec_lean, encoding="utf-8")

    # Compile each file into `.olean` using `lake env lean -o` in dependency order
    import os

    env = dict(os.environ)
    cur = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{lean_out}:{cur}" if cur else str(lean_out)

    for mod in ("GeneratedTypes", "GeneratedSpec"):
        proc = subprocess.run(
            [
                lake_bin,
                "env",
                "lean",
                f"--root={lean_out}",
                "-o",
                str(lean_out / f"{mod}.olean"),
                str(lean_out / f"{mod}.lean"),
            ],
            cwd=LEAN_DIR,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, (
            f"Compiling split module {mod}.lean failed:\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}\n"
            f"SOURCE:\n{(lean_out / f'{mod}.lean').read_text()}"
        )

    driver = (
        "import GeneratedTypes\n"
        "import GeneratedSpec\n"
        "open GeneratedTypes GeneratedSpec\n"
        "def sampleTree : Tree := Tree.Branch (Tree.Leaf 10) (Tree.Branch (Tree.Leaf 20) (Tree.Leaf 12))\n"
        '#eval show IO Unit from do\n'
        '  IO.println s!"{tree_sum sampleTree}"\n'
    )
    actual = _run_lean_eval_lines(driver, extra_lean_path=lean_out)
    assert actual == ["42"]


def test_int_literals_never_default_to_nat_in_concat_or_unannotated_locals() -> None:
    """`LEInt` emits `(n : Int)` so `#[1] ++ [1 if b else 0 ...]` and `x = 0; y = x - 1` never infer `Nat`."""
    src = """
def encode_bits(bits: list[bool]) -> list[int]:
    return [1] + [1 if b else 0 for b in bits]

def sub_zero() -> int:
    x = 0
    y = x - 1
    return y
"""
    chk = check_source(src, run_stage1=True)
    assert chk.ok, [str(e) for e in chk.all_errors]
    lean_src = transpile_source(src, namespace="IntLitMod", run_stage1=True)
    driver = (
        lean_src
        + "\n#eval show IO Unit from do\n"
        + '  IO.println s!"{IntLitMod.encode_bits_spec #[true, false, true]}|{IntLitMod.sub_zero_spec}"\n'
    )
    assert _run_lean_eval_lines(driver) == ["#[1, 1, 0, 1]|-1"]
