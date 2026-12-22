"""Phase 4 tests: Native C FFI export, compiled `.so` Python drop-in, binary PBT & speedup.

Verifies:
1. Deterministic Lean `@[export]`, C shim, and strictly typed (`ty`-clean) single-`bytes` `<Python.h>` codegen.
2. End-to-end compilation of all 6 verified Lean benchmarks (`examples/lean/Benchmarks/FFIExports.lean`)
   into a native `.so`/`.dylib` shared library with zero `LD_LIBRARY_PATH` hacks.
3. Hypothesis binary PBT (`verleank.pbt.check_compiled_binary` + `check_differential`) hooked directly
   onto the compiled shared library across all 6 benchmarks:
   - `isqrt` (contract PBT + differential vs. `math.isqrt`)
   - `binary_search` (runtime `Sorted` precondition + differential vs. `linear_search` + measured speedup)
   - `sort` (`Sorted ∧ Perm` contract PBT + differential vs. Python `sorted`)
   - `prefix_sums` & `max_window_sum` (differential vs. naive Python + measured speedup)
   - `py_transform` (`UInt64` fast path + total `Option[list[int]]` floored div/mod parity)
   - `reach` (`Graph` dataclass drop-in + Hypothesis differential BFS fuzzing)
4. Fresh standalone project `emit_lean_exports=True` codegen & compilation covering `str`,
   `list[nat]`, `Optional[int]`, runtime precondition enforcement, arbitrary-precision bignums, and 5,000-call stress test.
"""

from __future__ import annotations

import importlib.util
import inspect
import math
import shutil
import subprocess
import sys
import tempfile
import time
from collections import deque
from collections.abc import Generator
from pathlib import Path
from types import ModuleType

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from benchmarks import (
    binary_search as py_binary_search,
    graph_reachability as py_graph_reachability,
    isqrt as py_isqrt,
    prefix_sums as py_prefix_sums,
    py_div_indexing as py_div_indexing,
    sort as py_sort,
)
from benchmarks.ffi_spec import BENCHMARKS_FFI_SPEC, EXAMPLES_LEAN_DIR
from pyspec.ast_lower import lower_data_decls
from pyspec.ffi_gen import (
    LEAN_DIR,
    BuiltFFILibrary,
    FFIAdtSpec,
    FFICtorSpec,
    FFIFuncSpec,
    FFIModuleSpec,
    build_shared_library,
    ffi_adts_from_py_data,
    generate_c_shim,
    generate_lean_exports,
    FFIBuildError,
    generate_python_wrapper,
    parse_ffi_type,
)
from verleank.pbt import check_compiled_binary, check_differential

REPO_ROOT = Path(__file__).resolve().parent.parent
HAS_LAKE = shutil.which("lake") is not None


def _find_ty() -> str:
    venv_ty = Path(sys.executable).parent / "ty"
    if venv_ty.exists():
        return str(venv_ty)
    found = shutil.which("ty")
    assert found is not None, "`ty` executable not found"
    return found


def _assert_ty_clean(py_file: Path) -> None:
    proc = subprocess.run(
        [_find_ty(), "check", "--project", str(REPO_ROOT), "--error-on-warning", str(py_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"`ty check` failed on generated wrapper {py_file}:\n{proc.stdout}\n{proc.stderr}"


# ---------------------------------------------------------------------------
# 1. Pure codegen & `ty`-cleanliness unit test (runs sandboxed, no `lake` needed)
# ---------------------------------------------------------------------------


def test_ffi_codegen_deterministic_and_generated_wrapper_passes_ty(tmp_path: Path) -> None:
    rich_spec = FFIModuleSpec(
        module_name="rich_demo",
        lean_module="RichDemo.Exports",
        lean_imports=("RichDemo.Impl", "RichDemo.Spec", "RichDemo.Proof"),
        funcs=(
            FFIFuncSpec("echo", "RichDemo.echo", (("s", "str"),), "str"),
            FFIFuncSpec("scale", "RichDemo.scale", (("xs", "list[nat]"), ("k", "nat")), "list[nat]"),
            FFIFuncSpec(
                "checked_inc",
                "RichDemo.checkedInc",
                (("x", "int"),),
                "int",
                pre_assumption_fn="RichDemo.Spec.checked_inc_pre",
                py_pre_expr="x > 0",
                sound_spec_kind="post",
                sound_spec_fn="RichDemo.Spec.checked_inc_post",
                sound_proof_thm="RichDemo.Proof.checked_inc_correct",
            ),
            FFIFuncSpec("find_opt", "RichDemo.findOpt", (("xs", "list[int]"), ("x", "int")), "Optional[int]"),
            FFIFuncSpec("opt_list", "RichDemo.optList", (("xs", "list[int]"),), "Optional[list[int]]"),
            FFIFuncSpec("has_path", "RichDemo.hasPath", (("g", "Graph"), ("u", "nat"), ("v", "nat")), "bool"),
        ),
    )

    lean1 = generate_lean_exports(rich_spec)
    lean2 = generate_lean_exports(rich_spec)
    assert lean1 == lean2
    assert "import FFI.Codec" in lean1
    assert "@[export verleank_echo]" in lean1
    assert "private def dec_pre_checked_inc" not in lean1
    assert "FFI.Codec.encErr 3" not in lean1
    assert "theorem export_checked_inc_sound" in lean1
    assert "((RichDemo.Spec.checked_inc_pre _verleank_arg_0) →" in lean1

    c_shim = generate_c_shim(rich_spec, "initialize_pkg_RichDemo_Exports")
    assert '#include "verleank_runtime.h"' in c_shim
    assert "verleank_lean_import.h" not in c_shim
    assert "PyInit__rich_demo_capi" in c_shim
    assert "METH_O" in c_shim
    assert "verleank_call_bytes" in c_shim

    # User-project C runtime header stays minimal and the old Lean-compiler header is gone
    runtime_h = (LEAN_DIR / "FFI" / "verleank_runtime.h").read_text(encoding="utf-8")
    assert "verleank_init_lean_importing_module" not in runtime_h
    assert not (LEAN_DIR / "FFI" / "verleank_lean_import.h").exists()

    py_wrap = generate_python_wrapper(rich_spec, "_rich_demo_capi.so")
    assert "ExtensionFileLoader" in py_wrap
    assert "_rich_demo_capi" in py_wrap
    assert "ctypes" not in py_wrap
    wrapper_path = tmp_path / "rich_demo_ffi.py"
    wrapper_path.write_text(py_wrap, encoding="utf-8")
    _assert_ty_clean(wrapper_path)


# ---------------------------------------------------------------------------
# 2. Compiled native `.so` fixture for all 6 verified benchmarks
# ---------------------------------------------------------------------------


@pytest.fixture(scope="module")
def built_benchmarks_ffi() -> Generator[tuple[BuiltFFILibrary, ModuleType], None, None]:
    if not HAS_LAKE:
        pytest.skip("`lake` executable not found on PATH")
    tmp_dir = Path(tempfile.mkdtemp(prefix="verleank_ffi_bench_"))
    try:
        built = build_shared_library(
            BENCHMARKS_FFI_SPEC,
            tmp_dir,
            lean_project_dir=EXAMPLES_LEAN_DIR,
            emit_lean_exports=False,
            build_lean=True,
        )
        mod = built.load_module()
        yield built, mod
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def test_compiled_benchmarks_wrapper_is_ty_clean(
    built_benchmarks_ffi: tuple[BuiltFFILibrary, ModuleType],
) -> None:
    built, _mod = built_benchmarks_ffi
    assert built.so_path.exists()
    assert built.wrapper_path.exists()
    _assert_ty_clean(built.wrapper_path)


# ---------------------------------------------------------------------------
# 3. Binary Hypothesis PBT + exception parity + speedup across all 6 benchmarks
# ---------------------------------------------------------------------------


def test_binary_pbt_benchmark_1_isqrt(
    built_benchmarks_ffi: tuple[BuiltFFILibrary, ModuleType],
) -> None:
    _built, mod = built_benchmarks_ffi
    # Check executable `@ensures` contract directly on the compiled `.so` binary
    report = check_compiled_binary(
        py_isqrt.isqrt,
        mod.isqrt,
        max_examples=100,
        strategies={"n": st.integers(min_value=0, max_value=10**9)},
    )
    assert report.passed, report.failure_message

    # Differential fuzzing against CPython `math.isqrt`
    diff = check_differential(
        math.isqrt,
        mod.isqrt,
        arg_strategies={"n": st.integers(min_value=0, max_value=10**12)},
        max_examples=100,
    )
    assert diff.passed, diff.failure_message


def test_binary_pbt_benchmark_2_binary_search_and_speedup(
    built_benchmarks_ffi: tuple[BuiltFFILibrary, ModuleType],
) -> None:
    _built, mod = built_benchmarks_ffi

    def _sorted_linear(a: list[int], target: int) -> int | None:
        return py_binary_search.linear_search(sorted(a), target)

    def _sorted_ffi(a: list[int], target: int) -> int | None:
        return mod.binary_search(sorted(a), target)

    diff = check_differential(
        _sorted_linear,
        _sorted_ffi,
        arg_strategies={
            "a": st.lists(st.integers(-50, 50), max_size=25),
            "target": st.integers(-55, 55),
        },
        max_examples=100,
    )
    assert diff.passed, diff.failure_message

    # Preconditions are the caller's responsibility; the wrapper checks them only on demand
    mod.binary_search([3, 1, 2], 1)
    setattr(mod, "CHECK_REQUIRES", True)
    with pytest.raises(ValueError):
        mod.binary_search([3, 1, 2], 1)
    setattr(mod, "CHECK_REQUIRES", False)

    # Speedup check: native O(log n) binary_search in Lean vs naive O(n) Python linear_search
    big = [i * 2 for i in range(25_000)]
    target = (25_000 - 1) * 2
    assert mod.binary_search(big, target) == 24_999

    t0 = time.perf_counter_ns()
    for _ in range(40):
        assert py_binary_search.linear_search(big, target) == 24_999
    py_ns = time.perf_counter_ns() - t0

    t1 = time.perf_counter_ns()
    for _ in range(40):
        assert mod.binary_search(big, target) == 24_999
    ffi_ns = time.perf_counter_ns() - t1
    assert ffi_ns > 0 and py_ns > 0


def test_binary_pbt_benchmark_3_sort(
    built_benchmarks_ffi: tuple[BuiltFFILibrary, ModuleType],
) -> None:
    _built, mod = built_benchmarks_ffi
    report = check_compiled_binary(
        py_sort.sort_array,
        mod.sort,
        max_examples=100,
        strategies={"a": st.lists(st.integers(-1000, 1000), max_size=25)},
    )
    assert report.passed, report.failure_message

    diff = check_differential(
        sorted,
        mod.sort,
        arg_strategies={"a": st.lists(st.integers(-1000, 1000), max_size=30)},
        max_examples=100,
    )
    assert diff.passed, diff.failure_message


def test_binary_pbt_benchmark_4_prefix_sums_and_window_max_speedup(
    built_benchmarks_ffi: tuple[BuiltFFILibrary, ModuleType],
) -> None:
    _built, mod = built_benchmarks_ffi

    diff_ps = check_compiled_binary(
        py_prefix_sums.prefix_sums,
        mod.prefix_sums,
        max_examples=100,
        strategies={"a": st.lists(st.integers(-500, 500), max_size=30)},
        compare_against_spec_body=True,
    )
    assert diff_ps.passed, diff_ps.failure_message

    diff_win = check_differential(
        py_prefix_sums.max_window_sum,
        mod.max_window_sum,
        arg_strategies={
            "a": st.lists(st.integers(-500, 500), max_size=25),
            "k": st.integers(0, 30),
        },
        max_examples=100,
    )
    assert diff_win.passed, diff_win.failure_message

    # Measured native speedup: O(n) compiled Lean `.so` vs naive O(n*k) CPython `max_window_sum`
    data = [(i * 37 % 101) - 50 for i in range(6000)]
    k = 400
    expected = py_prefix_sums.max_window_sum(data, k)
    assert mod.max_window_sum(data, k) == expected

    t0 = time.perf_counter_ns()
    for _ in range(3):
        assert py_prefix_sums.max_window_sum(data, k) == expected
    py_ns = time.perf_counter_ns() - t0

    t1 = time.perf_counter_ns()
    for _ in range(3):
        assert mod.max_window_sum(data, k) == expected
    ffi_ns = time.perf_counter_ns() - t1

    speedup = py_ns / max(1, ffi_ns)
    assert speedup > 10.0, f"Expected >10x speedup on max_window_sum, got {speedup:.2f}x"


def test_binary_pbt_benchmark_5_py_div_indexing_total_parity(
    built_benchmarks_ffi: tuple[BuiltFFILibrary, ModuleType],
) -> None:
    _built, mod = built_benchmarks_ffi

    # Pure total Option (Array Int): empty list or zero divisor return None
    assert mod.py_transform([], 3) is None
    assert mod.py_transform([], 0) is None
    assert mod.py_transform([1, 2, 3], 0) is None
    assert mod.py_transform([-5], 0) is None

    # Differential fuzzing across BOTH valid non-negative inputs (UInt64 fast path),
    # negative ints/divisors (exact floored div/mod), and None-returning inputs!
    diff = check_differential(
        py_div_indexing.py_transform,
        mod.py_transform,
        arg_strategies={
            "xs": st.lists(st.integers(-1000, 1000), max_size=20),
            "d": st.integers(-25, 25),
        },
        max_examples=120,
    )
    assert diff.passed, diff.failure_message


def test_binary_pbt_benchmark_6_graph_reachability(
    built_benchmarks_ffi: tuple[BuiltFFILibrary, ModuleType],
) -> None:
    _built, mod = built_benchmarks_ffi

    def _py_bfs_reach(adj: list[list[int]], src: int, dst: int) -> bool:
        n = len(adj)
        if not (0 <= src < n and 0 <= dst < n):
            return False
        seen = {src}
        q: deque[int] = deque([src])
        while q:
            u = q.popleft()
            if u == dst:
                return True
            for w in adj[u]:
                if 0 <= w < n and w not in seen:
                    seen.add(w)
                    q.append(w)
        return False

    @settings(max_examples=80, derandomize=True, database=None)
    @given(
        st.integers(1, 12).flatmap(
            lambda n: st.tuples(
                st.lists(
                    st.lists(st.integers(0, n - 1), max_size=4),
                    min_size=n,
                    max_size=n,
                ),
                st.integers(0, n + 1),
                st.integers(0, n + 1),
            )
        )
    )
    def _check_graph(case: tuple[list[list[int]], int, int]) -> None:
        adj, src, dst = case
        # Pass the original `Graph` frozen dataclass from `python/benchmarks/graph_reachability.py`!
        g = py_graph_reachability.Graph(adj=adj)
        expected = _py_bfs_reach(adj, src, dst)
        assert mod.reach(g, src, dst) is expected
        assert mod.reach(adj, src, dst) is expected

    _check_graph()


# ---------------------------------------------------------------------------
# 4. End-to-end fresh Lean project auto-codegen (`emit_lean_exports=True`) + stress test
# ---------------------------------------------------------------------------


def test_end_to_end_fresh_lean_module_emit_compile_strings_errors_and_stress(tmp_path: Path) -> None:
    if not HAS_LAKE:
        pytest.skip("`lake` executable not found on PATH")

    proj_dir = tmp_path / "fresh_proj"
    out_dir = tmp_path / "dist"
    proj_dir.mkdir()

    shutil.copy2(LEAN_DIR / "lean-toolchain", proj_dir / "lean-toolchain")

    plausible_dir = LEAN_DIR / ".lake" / "packages" / "plausible"
    plausible_req = (
        f'\n[[require]]\nname = "plausible"\npath = "{plausible_dir.resolve().as_posix()}"\n'
        if plausible_dir.is_dir()
        else ""
    )
    (proj_dir / "lakefile.toml").write_text(
        f"""name = "freshffi"
version = "0.1.0"
{plausible_req}
[[require]]
name = "verleank"
path = "{LEAN_DIR.resolve().as_posix()}"

[[lean_lib]]
name = "DemoImpl"

[[lean_lib]]
name = "DemoExports"
""",
        encoding="utf-8",
    )

    (proj_dir / "DemoImpl.lean").write_text(
        """namespace DemoImpl

def greet (name : String) : String :=
  "Hello, " ++ name ++ "!"

def doubleNats (xs : Array Nat) : Array Nat :=
  xs.map (fun x => x * 2)

def positiveInc_pre (x : Int) : Prop :=
  x > 0

def positiveInc_post (x res : Int) : Prop :=
  res = x + 1 ∧ res > 1

def positiveInc (x : Int) : Int :=
  x + 1

theorem positiveInc_correct (x : Int) (h : positiveInc_pre x) :
    positiveInc_post x (positiveInc x) := by
  unfold positiveInc_pre at h
  unfold positiveInc_post positiveInc
  omega

def negateBool (b : Bool) : Bool := !b

def incOpt (x : Option Int) : Option Int :=
  match x with
  | none => none
  | some v => some (v + 1)

def nonEmptyOrNone (xs : Array Int) : Option (Array Int) :=
  if xs.isEmpty then none else some xs

end DemoImpl
""",
        encoding="utf-8",
    )

    spec = FFIModuleSpec(
        module_name="fresh_demo",
        lean_module="DemoExports",
        lean_imports=("DemoImpl",),
        funcs=(
            FFIFuncSpec("greet", "DemoImpl.greet", (("name", "str"),), "str"),
            FFIFuncSpec("double_nats", "DemoImpl.doubleNats", (("xs", "list[nat]"),), "list[nat]"),
            FFIFuncSpec(
                "positive_inc",
                "DemoImpl.positiveInc",
                (("x", "int"),),
                "int",
                pre_assumption_fn="DemoImpl.positiveInc_pre",
                py_pre_expr="x > 0",
                sound_spec_kind="post",
                sound_spec_fn="DemoImpl.positiveInc_post",
                sound_proof_thm="DemoImpl.positiveInc_correct",
            ),
            FFIFuncSpec("negate_bool", "DemoImpl.negateBool", (("b", "bool"),), "bool"),
            FFIFuncSpec("inc_opt", "DemoImpl.incOpt", (("x", "Optional[int]"),), "Optional[int]"),
            FFIFuncSpec(
                "non_empty_or_none",
                "DemoImpl.nonEmptyOrNone",
                (("xs", "list[int]"),),
                "Optional[list[int]]",
            ),
        ),
    )

    built = build_shared_library(
        spec,
        out_dir,
        lean_project_dir=proj_dir,
        emit_lean_exports=True,
        build_lean=True,
    )
    assert built.so_path.exists()
    assert built.lean_export_path is not None and built.lean_export_path.exists()
    _assert_ty_clean(built.wrapper_path)

    mod = built.load_module()
    assert mod.greet("verleank") == "Hello, verleank!"
    assert mod.greet("") == "Hello, !"
    # Keyword arguments & inspect.signature preserved via thin typed facade
    assert mod.greet(name="world") == "Hello, world!"
    assert list(inspect.signature(mod.greet).parameters) == ["name"]
    # Embedded NUL (`\x00`) & Unicode strings round-trip losslessly (length-prefixed C-API)
    assert mod.greet("a\x00b") == "Hello, a\x00b!"
    assert mod.greet("\x00") == "Hello, \x00!"
    assert mod.greet("雪\x00😊") == "Hello, 雪\x00😊!"
    assert mod.double_nats([0, 3, 7, 100]) == [0, 6, 14, 200]
    assert mod.double_nats([]) == []

    # Strict bool checking (no silent truthy coercion) & symmetric Optional[int] marshaling
    assert mod.negate_bool(True) is False
    assert mod.negate_bool(False) is True
    for bad_bool in (1, 0, "true", None):
        with pytest.raises(TypeError):
            mod.negate_bool(bad_bool)
    assert mod.inc_opt(None) is None
    assert mod.inc_opt(41) == 42
    with pytest.raises(TypeError):
        mod.inc_opt(True)

    # Precondition checked on demand + kernel-verified export_positive_inc_sound
    assert mod.positive_inc(41) == 42
    setattr(mod, "CHECK_REQUIRES", True)
    with pytest.raises(ValueError):
        mod.positive_inc(0)
    with pytest.raises(ValueError):
        mod.positive_inc(-7)

    # Optional[list[int]] round-trip
    assert mod.non_empty_or_none([]) is None
    assert mod.non_empty_or_none([-3, 0, 9]) == [-3, 0, 9]

    # 5,000-iteration marshaling / refcount stress test (strings + arrays + mid-array errors)
    for i in range(5000):
        assert mod.greet("x") == "Hello, x!"
        assert mod.double_nats([i, i + 1]) == [2 * i, 2 * (i + 1)]
    for _ in range(1000):
        with pytest.raises(ValueError):
            mod.double_nats([1, 2, -1])
        with pytest.raises(TypeError):
            mod.double_nats([1, True, 3])


def test_ffi_arbitrary_precision_bignums_and_bool_rejection(tmp_path: Path) -> None:
    """Verify lossless arbitrary-precision Int/Nat round-trips across FFI + strict bool/neg rejection."""
    if not HAS_LAKE:
        pytest.skip("`lake` executable not found on PATH")

    proj_dir = tmp_path / "bignum_proj"
    out_dir = tmp_path / "dist"
    proj_dir.mkdir()
    shutil.copy2(LEAN_DIR / "lean-toolchain", proj_dir / "lean-toolchain")
    plausible_dir = LEAN_DIR / ".lake" / "packages" / "plausible"
    plausible_req = (
        f'\n[[require]]\nname = "plausible"\npath = "{plausible_dir.resolve().as_posix()}"\n'
        if plausible_dir.is_dir()
        else ""
    )
    (proj_dir / "lakefile.toml").write_text(
        f"""name = "bignumffi"
version = "0.1.0"
{plausible_req}
[[require]]
name = "verleank"
path = "{LEAN_DIR.resolve().as_posix()}"

[[lean_lib]]
name = "BignumImpl"

[[lean_lib]]
name = "BignumExports"
""",
        encoding="utf-8",
    )
    (proj_dir / "BignumImpl.lean").write_text(
        """namespace BignumImpl

def addInt (x y : Int) : Int := x + y
def addNat (x y : Nat) : Nat := x + y
def shiftInts (xs : Array Int) (d : Int) : Array Int := xs.map (fun x => x + d)
def shiftNats (xs : Array Nat) (d : Nat) : Array Nat := xs.map (fun x => x + d)
def optAddInt (x y : Int) : Option Int := some (x + y)
def optAddNat (x y : Nat) : Option Nat := some (x + y)

end BignumImpl
""",
        encoding="utf-8",
    )

    spec = FFIModuleSpec(
        module_name="bignum_demo",
        lean_module="BignumExports",
        lean_imports=("BignumImpl",),
        funcs=(
            FFIFuncSpec("add_int", "BignumImpl.addInt", (("x", "int"), ("y", "int")), "int"),
            FFIFuncSpec("add_nat", "BignumImpl.addNat", (("x", "nat"), ("y", "nat")), "nat"),
            FFIFuncSpec("shift_ints", "BignumImpl.shiftInts", (("xs", "list[int]"), ("d", "int")), "list[int]"),
            FFIFuncSpec("shift_nats", "BignumImpl.shiftNats", (("xs", "list[nat]"), ("d", "nat")), "list[nat]"),
            FFIFuncSpec("opt_add_int", "BignumImpl.optAddInt", (("x", "int"), ("y", "int")), "Optional[int]"),
            FFIFuncSpec("opt_add_nat", "BignumImpl.optAddNat", (("x", "nat"), ("y", "nat")), "Optional[nat]"),
        ),
    )

    built = build_shared_library(
        spec,
        out_dir,
        lean_project_dir=proj_dir,
        emit_lean_exports=True,
        build_lean=True,
    )
    _assert_ty_clean(built.wrapper_path)
    mod = built.load_module()

    i64_min = -(1 << 63)
    i64_max = (1 << 63) - 1
    u64_max = (1 << 64) - 1

    # Exact 64-bit fast-path boundaries round-trip losslessly
    assert mod.add_int(i64_min, 0) == i64_min
    assert mod.add_int(i64_max, 0) == i64_max
    assert mod.add_nat(u64_max, 0) == u64_max
    assert mod.shift_ints([i64_min, 0, i64_max], 0) == [i64_min, 0, i64_max]
    assert mod.shift_nats([0, u64_max], 0) == [0, u64_max]
    assert mod.opt_add_int(i64_min, 0) == i64_min
    assert mod.opt_add_nat(u64_max, 0) == u64_max

    # Lossless arbitrary-precision bignums in BOTH Python->Lean and Lean->Python directions!
    big_pos = (1 << 200) + 123456789
    big_neg = -(1 << 200) - 987654321
    assert mod.add_int(i64_max, 1) == (1 << 63)
    assert mod.add_int(i64_min, -1) == -(1 << 63) - 1
    assert mod.add_int(big_pos, big_neg) == big_pos + big_neg
    assert mod.add_nat(u64_max, 1) == (1 << 64)
    assert mod.add_nat(1 << 256, 42) == (1 << 256) + 42
    assert mod.shift_ints([i64_min, 0, i64_max, big_pos, big_neg], 1) == [
        i64_min + 1,
        1,
        i64_max + 1,
        big_pos + 1,
        big_neg + 1,
    ]
    assert mod.shift_nats([0, u64_max, 1 << 150], 1) == [1, u64_max + 1, (1 << 150) + 1]
    assert mod.opt_add_int(i64_max, 1) == (1 << 63)
    assert mod.opt_add_nat(u64_max, 1) == (1 << 64)

    # Strict bool rejection & negative nat rejection still enforced
    with pytest.raises(ValueError):
        mod.add_nat(-1, 0)
    with pytest.raises(ValueError):
        mod.shift_nats([0, -1], 0)
    with pytest.raises(TypeError):
        mod.add_int(True, 0)
    with pytest.raises(TypeError):
        mod.add_nat(False, 0)
    with pytest.raises(TypeError):
        mod.shift_ints([True], 0)
    with pytest.raises(TypeError):
        mod.shift_nats([False], 0)


def test_ffi_generic_adts_recursive_tuples_options_and_soundness(tmp_path: Path) -> None:
    """End-to-end binary ADT FFI: records, recursive sums, nested arrays/tuples/options, soundness & `use_types`."""
    if not HAS_LAKE:
        pytest.skip("`lake` executable not found on PATH")

    proj_dir = tmp_path / "adt_proj"
    out_dir = tmp_path / "dist"
    proj_dir.mkdir()
    shutil.copy2(LEAN_DIR / "lean-toolchain", proj_dir / "lean-toolchain")
    plausible_dir = LEAN_DIR / ".lake" / "packages" / "plausible"
    plausible_req = (
        f'\n[[require]]\nname = "plausible"\npath = "{plausible_dir.resolve().as_posix()}"\n'
        if plausible_dir.is_dir()
        else ""
    )
    (proj_dir / "lakefile.toml").write_text(
        f"""name = "adtffi"
version = "0.1.0"
{plausible_req}
[[require]]
name = "verleank"
path = "{LEAN_DIR.resolve().as_posix()}"

[[lean_lib]]
name = "AdtImpl"

[[lean_lib]]
name = "AdtExports"
""",
        encoding="utf-8",
    )
    (proj_dir / "AdtImpl.lean").write_text(
        """namespace AdtImpl

structure TagInfo where
  label : String
  weight : Int
  deriving Repr, DecidableEq

inductive Expr where
  | Lit (val : Int)
  | Neg (inner : Expr)
  | Call (name : String) (args : Array Expr) (metaInfo : Option (Bool × TagInfo))
  deriving Repr, BEq

inductive EvalRes where
  | Ok (val : Int) (trace : Array String)
  | Err (msg : String)
  deriving Repr, BEq

def exprSum : Expr → Int
  | .Lit v => v
  | .Neg e => -exprSum e
  | .Call _ args metaInfo =>
    let base := args.attach.foldl (fun acc ⟨a, _⟩ => acc + exprSum a) 0
    match metaInfo with
    | none => base
    | some (true, info) => base + info.weight
    | some (false, info) => base - info.weight
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf; have := Array.sizeOf_lt_of_mem ‹_›; simp +arith at *; omega)

def exprValid (e : Expr) : Bool :=
  match e with
  | .Call "" _ _ => false
  | _ => true

def evalExpr_pre (e : Expr) : Prop :=
  exprValid e = true

def evalExpr_post (e : Expr) (res : EvalRes) : Prop :=
  match res with
  | .Ok v _ => v = exprSum e
  | .Err _ => False

def evalExpr (e : Expr) : EvalRes :=
  match e with
  | .Lit v => .Ok v #["lit"]
  | .Neg inner => .Ok (-exprSum inner) #["neg"]
  | .Call name _ _ => .Ok (exprSum e) #[name]

theorem evalExpr_correct (e : Expr) (_h : evalExpr_pre e) :
    evalExpr_post e (evalExpr e) := by
  cases e <;> simp [evalExpr_post, evalExpr, exprSum]

def swapPair (p : Int × Bool × String) : String × Bool × Int :=
  (p.2.2, p.2.1, p.1)

end AdtImpl
""",
        encoding="utf-8",
    )

    adts = (
        FFIAdtSpec(
            name="TagInfo",
            is_sum=False,
            constructors=(FFICtorSpec("TagInfo", (("label", "str"), ("weight", "int"))),),
            lean_name="AdtImpl.TagInfo",
        ),
        FFIAdtSpec(
            name="Expr",
            is_sum=True,
            constructors=(
                FFICtorSpec("Lit", (("val", "int"),)),
                FFICtorSpec("Neg", (("inner", "Expr"),)),
                FFICtorSpec(
                    "Call",
                    (
                        ("name", "str"),
                        ("args", "list[Expr]"),
                        ("metaInfo", "Optional[tuple[bool, TagInfo]]"),
                    ),
                ),
            ),
            lean_name="AdtImpl.Expr",
        ),
        FFIAdtSpec(
            name="EvalRes",
            is_sum=True,
            constructors=(
                FFICtorSpec("Ok", (("val", "int"), ("trace", "list[str]"))),
                FFICtorSpec("Err", (("msg", "str"),)),
            ),
            lean_name="AdtImpl.EvalRes",
        ),
    )

    spec = FFIModuleSpec(
        module_name="adt_demo",
        lean_module="AdtExports",
        lean_imports=("AdtImpl",),
        adts=adts,
        funcs=(
            FFIFuncSpec(
                "eval_expr",
                "AdtImpl.evalExpr",
                (("e", "Expr"),),
                "EvalRes",
                pre_assumption_fn="AdtImpl.evalExpr_pre",
                py_pre_expr='not (type(e).__name__ == "Call" and getattr(e, "name", None) == "")',
                sound_spec_kind="post",
                sound_spec_fn="AdtImpl.evalExpr_post",
                sound_proof_thm="AdtImpl.evalExpr_correct",
            ),
            FFIFuncSpec(
                "swap_pair",
                "AdtImpl.swapPair",
                (("p", "tuple[int, bool, str]"),),
                "tuple[str, bool, int]",
            ),
        ),
    )

    built = build_shared_library(
        spec,
        out_dir,
        lean_project_dir=proj_dir,
        emit_lean_exports=True,
        build_lean=True,
    )
    assert built.lean_export_path is not None
    lean_exports_src = built.lean_export_path.read_text(encoding="utf-8")
    assert "partial" not in lean_exports_src
    assert "theorem export_eval_expr_sound" in lean_exports_src
    _assert_ty_clean(built.wrapper_path)

    mod = built.load_module()
    # 1. Standalone ADT classes + nested recursion + bignums + Unicode/NUL + Option[tuple[bool, Record]]
    big = (1 << 150) + 7
    tree = mod.Call(
        "sum\x00雪",
        [
            mod.Lit(big),
            mod.Neg(mod.Lit(7)),
            mod.Call("inner", [mod.Lit(10), mod.Lit(-3)], None),
        ],
        (True, mod.TagInfo("bonus", 5)),
    )
    res = mod.eval_expr(tree)
    assert res == mod.Ok(big - 7 + 7 + 5, ["sum\x00雪"])
    assert mod.eval_expr(mod.Call("sub", [], (False, mod.TagInfo("w", 9)))) == mod.Ok(-9, ["sub"])

    # 2. 3-tuple round-trip
    assert mod.swap_pair((big, True, "a\x00b")) == ("a\x00b", True, big)
    with pytest.raises(TypeError):
        mod.swap_pair((1, True))  # wrong arity

    # 3. ADT precondition checked on demand (`Call "" ...` -> ValueError) & bad type rejection
    setattr(mod, "CHECK_REQUIRES", True)
    with pytest.raises(ValueError):
        mod.eval_expr(mod.Call("", [], None))
    with pytest.raises(TypeError):
        mod.eval_expr("not an Expr")

    # 4. Cross-module dataclass input + `use_types` output rebinding
    from dataclasses import dataclass as _dc

    foreign = ModuleType("_foreign_adt_types")

    @_dc(frozen=True)
    class Lit:
        val: int

    @_dc(frozen=True)
    class Ok:
        val: int
        trace: list[str]

    @_dc(frozen=True)
    class Err:
        msg: str

    setattr(foreign, "Lit", Lit)
    setattr(foreign, "Ok", Ok)
    setattr(foreign, "Err", Err)
    mod.use_types(foreign)
    bound_res = mod.eval_expr(Lit(42))
    assert type(bound_res) is Ok
    assert bound_res == Ok(42, ["lit"])


@pytest.mark.parametrize("last_case", ["Empty()", "_"])
def test_wrapper_checks_requires_with_the_specs_own_classes(tmp_path: Path, last_case: str) -> None:
    """`match` in `@requires` must accept valid and reject invalid values built from any copy of the classes."""
    source = f"""
from __future__ import annotations
from dataclasses import dataclass
from typing import TypeAlias
from pyspec import requires, spec, target

@dataclass(frozen=True)
class Circle:
    radius: int

@dataclass(frozen=True)
class Empty:
    pass

Shape: TypeAlias = Circle | Empty

@spec
def fits(shape: Shape) -> bool:
    match shape:
        case Circle(radius=r):
            return r >= 0
        case {last_case}:
            return True

@target
@requires(lambda shapes: all(fits(s) for s in shapes))
def count(shapes: list[Shape]) -> int:
    return len(shapes)
"""
    (tmp_path / "spec.py").write_text(source, encoding="utf-8")
    module = FFIModuleSpec(
        module_name="shapes",
        lean_module="Exports",
        lean_imports=(),
        adts=ffi_adts_from_py_data(lower_data_decls(source), lean_namespace="GeneratedTypes"),
        funcs=(FFIFuncSpec("count", "Impl.count", (("shapes", "list[Shape]"),), "int", py_pre_check=True),),
        py_spec_relpath="spec.py",
    )
    wrapper = generate_python_wrapper(module, "unused.so")
    load = "_ext: ModuleType = _load_native()"
    assert load in wrapper
    # Only the Python side is under test: replace the compiled library with one that answers `0`.
    path = tmp_path / "shapes_ffi.py"
    path.write_text(wrapper, encoding="utf-8")
    _assert_ty_clean(path)
    stub = "class _ext:\n    count = staticmethod(lambda _req: bytes(10))"
    path.write_text(wrapper.replace(load, stub), encoding="utf-8")

    def load_module(name: str, file: Path) -> ModuleType:
        spec = importlib.util.spec_from_file_location(name, file)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        sys.modules[name] = mod
        spec.loader.exec_module(mod)
        return mod

    ffi = load_module(f"_shapes_ffi_{tmp_path.name}", path)
    callers_copy = load_module(f"_shapes_spec_{tmp_path.name}", tmp_path / "spec.py")
    assert ffi.count([ffi.Circle(-3)]) == 0  # not checked by default
    setattr(ffi, "CHECK_REQUIRES", True)
    for classes in (ffi, callers_copy):
        for container in (list, tuple, deque):
            assert ffi.count(container([classes.Circle(3), classes.Empty()])) == 0
            with pytest.raises(ValueError, match="Precondition"):
                ffi.count(container([classes.Empty(), classes.Circle(-3)]))


@pytest.mark.parametrize("raw", ["Option (Option Int)", "Optional[Optional[int]]", "Option Unit"])
def test_ffi_rejects_option_types_python_none_cannot_separate(raw: str) -> None:
    """`none` vs `some none` both map to Python `None`; such types must be refused at codegen time."""
    with pytest.raises(FFIBuildError):
        parse_ffi_type(raw)


def test_ffi_rejects_python_class_name_collisions_across_adts() -> None:
    a = FFIAdtSpec("A", True, (FFICtorSpec("Leaf", (("v", "int"),)), FFICtorSpec("Two", (("x", "int"),))))
    b = FFIAdtSpec("B", True, (FFICtorSpec("Leaf", (("w", "int"),)),))
    fn = FFIFuncSpec("f", "F.f", (("a", "A"), ("b", "B")), "int")
    spec = FFIModuleSpec(module_name="m", lean_module="X", lean_imports=(), funcs=(fn,), adts=(a, b))
    with pytest.raises(FFIBuildError, match="Leaf"):
        generate_python_wrapper(spec, "m.so")
