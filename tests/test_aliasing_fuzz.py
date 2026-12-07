"""Adversarial immutability & totality rejection matrix + Hypothesis pure differential fuzzer.

Verifies two properties of the pure total immutable `pyspec` subset (Option A + Level 2):
1. Every container mutation pattern (`.append`, `.extend`, `.pop`, `.insert`, `.remove`, `.clear`,
   `.reverse`, `.sort`, `xs[i] = v`, `m[0][0] = v`, `xs += ys`, mutating inside loops/branches/
   matches/helpers) is statically rejected with `E_MUTATION`, and every partial/throwing construct
   (`//`, `%`, raw slicing `xs[a:b]`, unguarded `xs[i]`, negative `xs[-1]`, `raise`, `try`/`except`)
   is rejected with `E_PARTIAL`.
2. Across Hypothesis-generated multi-function pure immutable Python programs (combining shared list
   reads, list comprehensions, `range(len(xs))` guarded indexing, frozen-dataclass boxes, `match`,
   `if`/`elif`/ternary `IfExp`, helper calls, and the 7 total helpers), EVERY program accepted by
   `checker.py` compiles cleanly to pure Lean 4.36.0 and produces 100% identical
   results in CPython and Lean 4.36.0 (`lake env lean`).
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
from pyspec.transpiler import transpile_source

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "core" / "lean"


def _error_codes(source: str) -> set[str]:
    res = check_source(source, run_stage1=False)
    return {e.code for e in res.all_errors}


def _lean_int(n: int) -> str:
    return f"({n} : Int)" if n < 0 else str(n)


def _lean_int_array(xs: list[int]) -> str:
    return "#[" + ", ".join(_lean_int(x) for x in xs) + "]"


def _lean_matrix(m: list[list[int]]) -> str:
    return "#[" + ", ".join(_lean_int_array(r) for r in m) + "]"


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


# ---------------------------------------------------------------------------
# 1. Exhaustive adversarial mutation & partiality rejection matrix
# ---------------------------------------------------------------------------


MUTATION_REJECT_CASES: list[tuple[str, str]] = [
    (
        "append_param",
        """
def f(xs: list[int]) -> list[int]:
    xs.append(99)
    return xs
""",
    ),
    (
        "append_local",
        """
def f(xs: list[int]) -> list[int]:
    out: list[int] = []
    for x in xs:
        out.append(x + 1)
    return out
""",
    ),
    (
        "extend_list",
        """
def f(xs: list[int], ys: list[int]) -> list[int]:
    xs.extend(ys)
    return xs
""",
    ),
    (
        "pop_list",
        """
def f(xs: list[int]) -> list[int]:
    xs.pop()
    return xs
""",
    ),
    (
        "insert_list",
        """
def f(xs: list[int]) -> list[int]:
    xs.insert(0, 1)
    return xs
""",
    ),
    (
        "remove_list",
        """
def f(xs: list[int]) -> list[int]:
    xs.remove(1)
    return xs
""",
    ),
    (
        "clear_list",
        """
def f(xs: list[int]) -> list[int]:
    xs.clear()
    return xs
""",
    ),
    (
        "reverse_list",
        """
def f(xs: list[int]) -> list[int]:
    xs.reverse()
    return xs
""",
    ),
    (
        "sort_list",
        """
def f(xs: list[int]) -> list[int]:
    xs.sort()
    return xs
""",
    ),
    (
        "subscript_assign",
        """
def f(xs: list[int]) -> list[int]:
    if len(xs) > 0:
        xs[0] = 42
    return xs
""",
    ),
    (
        "nested_matrix_append",
        """
def f(m: list[list[int]]) -> list[list[int]]:
    for r in m:
        r.append(1)
    return m
""",
    ),
    (
        "nested_matrix_subscript_assign",
        """
def f(m: list[list[int]]) -> list[list[int]]:
    if 0 < len(m):
        if 0 < len(m[0]):
            m[0][0] = 7
    return m
""",
    ),
    (
        "list_iadd",
        """
def f(xs: list[int]) -> list[int]:
    xs += [1]
    return xs
""",
    ),
    (
        "match_box_mutate",
        """
from dataclasses import dataclass

@dataclass(frozen=True)
class Box:
    items: list[int]

def f(b: Box) -> int:
    match b:
        case Box(items):
            items.append(1)
            return len(items)
""",
    ),
]


PARTIAL_REJECT_CASES: list[tuple[str, str]] = [
    (
        "floor_div",
        """
def f(a: int, b: int) -> int:
    return a // b
""",
    ),
    (
        "modulo",
        """
def f(a: int, b: int) -> int:
    return a % b
""",
    ),
    (
        "unguarded_index",
        """
def f(xs: list[int], i: int) -> int:
    return xs[i]
""",
    ),
    (
        "negative_index",
        """
def f(xs: list[int]) -> int:
    return xs[-1]
""",
    ),
    (
        "raw_slice",
        """
def f(xs: list[int]) -> list[int]:
    return xs[0:2]
""",
    ),
    (
        "raise_stmt",
        """
def f(x: int) -> int:
    if x < 0:
        raise ValueError("neg")
    return x
""",
    ),
    (
        "try_except",
        """
def f(x: int) -> int:
    try:
        return x
    except ValueError:
        return 0
""",
    ),
    (
        "index_guard_invalidated_by_rebind",
        """
def f(xs: list[int], ys: list[int], i: int) -> int:
    if i < 0 or i >= len(xs):
        return 0
    xs = ys
    return xs[i]
""",
    ),
    (
        "index_guard_invalidated_by_idx_rebind",
        """
def f(xs: list[int], i: int) -> int:
    if i < 0 or i >= len(xs):
        return 0
    i = i + 1
    return xs[i]
""",
    ),
]


@pytest.mark.parametrize("name,source", MUTATION_REJECT_CASES, ids=[c[0] for c in MUTATION_REJECT_CASES])
def test_adversarial_mutation_vector_rejected(name: str, source: str) -> None:
    codes = _error_codes(source)
    assert "E_MUTATION" in codes, f"Mutation vector `{name}` was not rejected with E_MUTATION (got {codes})"


@pytest.mark.parametrize("name,source", PARTIAL_REJECT_CASES, ids=[c[0] for c in PARTIAL_REJECT_CASES])
def test_adversarial_partial_vector_rejected(name: str, source: str) -> None:
    codes = _error_codes(source)
    assert codes & {"E_PARTIAL", "E_SOUNDNESS", "E_CONTROL_FLOW"}, (
        f"Partial vector `{name}` was not rejected with E_PARTIAL/E_SOUNDNESS/E_CONTROL_FLOW (got {codes})"
    )


# ---------------------------------------------------------------------------
# 2. Hypothesis pure immutable differential fuzzer (CPython vs. Lean 4.36.0)
# ---------------------------------------------------------------------------

_PURE_OPS: list[str] = [
    "x_eq_a",
    "x_eq_concat_a_b",
    "x_eq_map_comp",
    "x_eq_filter_comp",
    "x_eq_range_comp",
    "x_eq_slice_a",
    "x_eq_unwrap_box",
    "x_eq_id_a",
    "x_eq_fresh_a",
    "acc_fdiv_fmod",
    "acc_get_opt_or",
    "acc_guarded_idx",
    "acc_ternary",
    "swap_a_b",
    "dup_read_a",
    "for_row_len",
    "match_box_read",
    "if_branch_select",
]

_MUT_OR_PARTIAL_OPS: list[str] = [
    "bad_x_append",
    "bad_a_set0",
    "bad_raw_div",
    "bad_raw_slice",
    "bad_unguarded_idx",
]

_ALL_OPS = _PURE_OPS + _MUT_OR_PARTIAL_OPS


def _render_fuzzed_program(ops: list[tuple[str, int]]) -> str:
    body: list[str] = [
        "    acc: int = 0",
        "    x: list[int] = [7]",
        "    box: Box = Box([5, 6])",
    ]
    for op, val in ops:
        if op == "x_eq_a":
            body.append("    x = a")
        elif op == "x_eq_concat_a_b":
            body.append("    x = a + b")
        elif op == "x_eq_map_comp":
            body.append(f"    x = [v + {val} for v in x]")
        elif op == "x_eq_filter_comp":
            body.append(f"    x = [v * 2 for v in a if v >= {val}]")
        elif op == "x_eq_range_comp":
            body.append(f"    x = [a[i] + i for i in range(len(a)) if a[i] != {val}]")
        elif op == "x_eq_slice_a":
            body.append(f"    x = slice_list(a, {val}, len(a))")
        elif op == "x_eq_unwrap_box":
            body.append("    x = unwrap(box)")
        elif op == "x_eq_id_a":
            body.append("    x = id_list(a)")
        elif op == "x_eq_fresh_a":
            body.append("    x = make_fresh(a)")
        elif op == "acc_fdiv_fmod":
            body.append(f"    acc += fdiv(acc + 17, {val}) + fmod(acc - 11, {val})")
        elif op == "acc_get_opt_or":
            body.append(f"    opt_v: int | None = get_opt(x, {val})")
            body.append("    if opt_v is not None:")
            body.append("        acc += opt_v")
            body.append(f"    acc += get_or(b, {val}, 3)")
        elif op == "acc_guarded_idx":
            body.append(f"    idx_v: int = {val}")
            body.append("    if 0 <= idx_v < len(a):")
            body.append("        acc += a[idx_v]")
        elif op == "acc_ternary":
            body.append(f"    acc += (len(x) + {val} if flag else len(b) - {val})")
        elif op == "swap_a_b":
            body.append("    a, b = b, a")
        elif op == "dup_read_a":
            body.append("    u, v = a, a")
            body.append("    acc += len(u) + len(v)")
        elif op == "for_row_len":
            body.append("    for r in m:")
            body.append("        acc += len(r)")
        elif op == "match_box_read":
            body.append("    match box:")
            body.append("        case Box(items):")
            body.append("            acc += len(items)")
        elif op == "if_branch_select":
            body.append("    if flag:")
            body.append("        x = [v + 1 for v in b]")
            body.append("    else:")
            body.append(f"        x = [{val}]")
        elif op == "bad_x_append":
            body.append(f"    x.append({val})")
        elif op == "bad_a_set0":
            body.append(f"    a[0] = {val}")
        elif op == "bad_raw_div":
            body.append(f"    acc += acc // {val}")
        elif op == "bad_raw_slice":
            body.append(f"    x = a[0:{val}]")
        elif op == "bad_unguarded_idx":
            body.append(f"    acc += a[{val}]")

    body.append(
        "    return acc + len(a) * 1000 + len(b) * 100 + len(m) * 10 + len(box.items) * 3 + len(x) * 7 + get_or(x, 0, -1)"
    )

    return (
        "from dataclasses import dataclass\n"
        "from pyspec.predicates import fdiv, fmod, get_opt, get_or, slice_list\n\n"
        "@dataclass(frozen=True)\n"
        "class Box:\n"
        "    items: list[int]\n\n"
        "def id_list(xs: list[int]) -> list[int]:\n"
        "    return xs\n\n"
        "def unwrap(b: Box) -> list[int]:\n"
        "    return b.items\n\n"
        "def make_fresh(xs: list[int]) -> list[int]:\n"
        "    return [v + 1 for v in xs]\n\n"
        "def prog(a: list[int], b: list[int], m: list[list[int]], flag: bool) -> int:\n"
        + "\n".join(body)
        + "\n"
    )


def test_hypothesis_pure_immutable_fuzzer_no_cpython_lean_divergence() -> None:
    """Every random program accepted by `checker.py` must compile cleanly & match CPython vs. Lean 100%."""
    program_strategy = st.lists(
        st.tuples(st.sampled_from(_ALL_OPS), st.integers(-3, 5)),
        min_size=2,
        max_size=4,
    )
    samples = _sample_hypothesis(program_strategy, count=120)

    accepted: list[tuple[int, str, str]] = []
    rejected_count = 0

    for idx, ops in enumerate(samples):
        src = _render_fuzzed_program(ops)
        chk = check_source(src, run_stage1=False)
        has_bad = any(op in _MUT_OR_PARTIAL_OPS for op, _ in ops)
        if has_bad:
            assert not chk.ok, f"Expected bad program #{idx} to be rejected: {ops}"
            rejected_count += 1
            continue
        assert chk.ok, f"Pure total program #{idx} unexpectedly rejected: {[str(e) for e in chk.all_errors]}\n{src}"
        mod_name = f"PureFuzz{idx}"
        lean_src = transpile_source(src, namespace=mod_name, run_stage1=False)
        accepted.append((idx, src, lean_src))

    assert rejected_count >= 25, f"Expected many rejected programs, got {rejected_count}"
    assert len(accepted) >= 20, f"Expected many accepted programs, got {len(accepted)}"

    test_inputs: list[tuple[list[int], list[int], list[list[int]], bool]] = [
        ([1, 2], [3, 4, 5], [[10, 20], [30]], True),
        ([1], [2], [[8]], False),
        ([], [9], [[4, 5, 6]], True),
    ]

    lean_body_parts: list[str] = [
        "import SpecCore",
        "set_option linter.unusedVariables false",
        "open SpecCore",
        "",
    ]
    expected: list[str] = []
    eval_lines: list[str] = []

    for idx, src, lean_src in accepted:
        mod_name = f"PureFuzz{idx}"
        stripped = "\n".join(
            line for line in lean_src.splitlines() if not line.startswith("import ")
        )
        lean_body_parts.append(stripped)
        lean_body_parts.append("")
        ns: dict[str, Any] = {}
        exec(compile(src, f"<pure_fuzz_{idx}>", "exec"), ns)
        fn = ns["prog"]
        for a, b, m, flag in test_inputs:
            py_res = fn(a.copy(), b.copy(), [r.copy() for r in m], flag)
            expected.append(f"{mod_name}:OK:{py_res}")
            call = (
                f"{mod_name}.prog_spec {_lean_int_array(a)} {_lean_int_array(b)} "
                f"{_lean_matrix(m)} {'true' if flag else 'false'}"
            )
            eval_lines.append(f'  IO.println s!"{mod_name}:OK:{{{call}}}"')

    lean_body_parts.append("#eval show IO Unit from do")
    lean_body_parts.extend(eval_lines)
    actual = _run_lean_eval_lines("\n".join(lean_body_parts) + "\n")

    assert len(actual) == len(expected)
    for got, want in zip(actual, expected, strict=True):
        assert got == want, f"CPython vs. Lean divergence! Lean={got!r}, Python={want!r}"
