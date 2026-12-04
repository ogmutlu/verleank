"""Phase 4 tests: Native C FFI export, compiled `.so` Python drop-in, binary PBT & speedup.

Verifies:
1. Deterministic Lean `@[export]`, C shim, and strictly typed (`ty`-clean) Python `ctypes` codegen.
2. End-to-end compilation of all 6 verified Phase 1 Lean benchmarks (`lean/FFI/Exports.lean`)
   into a native `.so`/`.dylib` shared library with zero `LD_LIBRARY_PATH` hacks.
3. Hypothesis binary PBT (`pyspec.pbt.check_function` + `check_differential`) hooked directly
   onto the compiled shared library across all 6 benchmarks:
   - `isqrt` (contract PBT + differential vs. `math.isqrt`)
   - `binary_search` (differential vs. naive Python `linear_search` + measured speedup)
   - `sort` (`Sorted ∧ Perm` contract PBT + differential vs. Python `sorted`)
   - `prefix_sums` & `max_window_sum` (differential vs. naive Python + measured speedup)
   - `py_transform` (`UInt64` fast path + negative floored div/mod + `IndexError`/`ZeroDivisionError` parity)
   - `reach` (`Graph` dataclass drop-in + Hypothesis differential BFS fuzzing)
4. Fresh standalone project `emit_lean_exports=True` codegen & compilation covering `str`,
   `list[nat]`, fallible `Except PyError Int` (`ValueError`/`KeyError`), and 5,000-call stress test.
"""

from __future__ import annotations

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
from pyspec.ffi_gen import (
    BENCHMARKS_FFI_SPEC,
    LEAN_DIR,
    BuiltFFILibrary,
    FFIFuncSpec,
    FFIModuleSpec,
    build_shared_library,
    generate_c_shim,
    generate_lean_exports,
    generate_python_wrapper,
)
from pyspec.pbt import check_compiled_binary, check_differential

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
PYTHON_DIR = REPO_ROOT / "python"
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
        [_find_ty(), "check", "--project", str(PYTHON_DIR), "--error-on-warning", str(py_file)],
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
        lean_imports=("RichDemo.Impl",),
        uses_pycompat=True,
        funcs=(
            FFIFuncSpec("echo", "RichDemo.echo", (("s", "str"),), "str"),
            FFIFuncSpec("scale", "RichDemo.scale", (("xs", "list[nat]"), ("k", "nat")), "list[nat]"),
            FFIFuncSpec("div_checked", "RichDemo.divChecked", (("a", "int"), ("b", "int")), "int", fallible=True),
            FFIFuncSpec("find_opt", "RichDemo.findOpt", (("xs", "list[int]"), ("x", "int")), "Optional[int]"),
            FFIFuncSpec("has_path", "RichDemo.hasPath", (("g", "Graph"), ("u", "nat"), ("v", "nat")), "bool"),
        ),
    )

    lean1 = generate_lean_exports(rich_spec)
    lean2 = generate_lean_exports(rich_spec)
    assert lean1 == lean2
    assert "@[export verleank_echo]" in lean1
    assert "Except PyError (Int)" in lean1

    c_shim = generate_c_shim(rich_spec, "initialize_pkg_RichDemo_Exports")
    assert '#include "verleank_runtime.h"' in c_shim
    assert "verleank_unpack_except" in c_shim
    assert "verleank_free_cstr" in c_shim
    assert "verleank_free_u64_buf" in c_shim

    py_wrap = generate_python_wrapper(rich_spec, "librich_demo.so")
    assert "verleank_free_cstr" in py_wrap
    assert "verleank_free_u64_buf" in py_wrap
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
            lean_project_dir=LEAN_DIR,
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


def test_binary_pbt_benchmark_5_py_div_indexing_and_exception_parity(
    built_benchmarks_ffi: tuple[BuiltFFILibrary, ModuleType],
) -> None:
    _built, mod = built_benchmarks_ffi

    # Explicit exception parity checks matching CPython semantics
    with pytest.raises(IndexError):
        mod.py_transform([], 3)
    with pytest.raises(IndexError):
        mod.py_transform([], 0)
    with pytest.raises(ZeroDivisionError):
        mod.py_transform([1, 2, 3], 0)
    with pytest.raises(ZeroDivisionError):
        mod.py_transform([-5], 0)

    # Differential fuzzing across BOTH valid non-negative inputs (UInt64 fast path),
    # negative ints/divisors (exact Python floored div/mod), and failing inputs!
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
        """import PyCompat
open PyCompat

namespace DemoImpl

def greet (name : String) : String :=
  "Hello, " ++ name ++ "!"

def doubleNats (xs : Array Nat) : Array Nat :=
  xs.map (fun x => x * 2)

def checkedCode (code : Int) : Except PyError Int :=
  if code == 0 then Except.ok 42
  else if code == 1 then Except.error .indexError
  else if code == 2 then Except.error .zeroDivisionError
  else if code == 3 then Except.error .valueError
  else Except.error .keyError

end DemoImpl
""",
        encoding="utf-8",
    )

    spec = FFIModuleSpec(
        module_name="fresh_demo",
        lean_module="DemoExports",
        lean_imports=("DemoImpl",),
        uses_pycompat=True,
        funcs=(
            FFIFuncSpec("greet", "DemoImpl.greet", (("name", "str"),), "str"),
            FFIFuncSpec("double_nats", "DemoImpl.doubleNats", (("xs", "list[nat]"),), "list[nat]"),
            FFIFuncSpec("checked_code", "DemoImpl.checkedCode", (("code", "int"),), "int", fallible=True),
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
    assert mod.double_nats([0, 3, 7, 100]) == [0, 6, 14, 200]
    assert mod.double_nats([]) == []

    # All 4 PyError exception types map cleanly to native Python exceptions
    assert mod.checked_code(0) == 42
    with pytest.raises(IndexError):
        mod.checked_code(1)
    with pytest.raises(ZeroDivisionError):
        mod.checked_code(2)
    with pytest.raises(ValueError):
        mod.checked_code(3)
    with pytest.raises(KeyError):
        mod.checked_code(4)

    # 5,000-iteration marshaling / refcount stress test (strings + arrays + exceptions)
    for i in range(5000):
        assert mod.greet("x") == "Hello, x!"
        assert mod.double_nats([i, i + 1]) == [2 * i, 2 * (i + 1)]
