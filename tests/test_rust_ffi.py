"""Tests for M4: Rust PyO3 + `rust-numpy` FFI codegen and build/audit integration."""

from __future__ import annotations

import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from pyspec.ffi_gen import FFIBuildError
from verleank.aeneas import AeneasError, resolve_aeneas_toolchain
from verleank.audit import AuditReport, audit_project
from verleank.ffi_cmd import build_project_ffi
from verleank.manifest import ProjectManifest, TargetSpec
from verleank.pbt import Counterexample, save_counterexamples
from verleank.rust_audit import _populate_tcb
from verleank.rust_ffi import (
    build_rust_pyo3_library,
    generate_pyo3_cargo_toml,
    generate_pyo3_lib_rs,
    generate_rust_python_wrapper,
)
from verleank.rust_scaffold import init_rust_project, sync_rust_project


def _has_e2e_toolchain() -> bool:
    if shutil.which("cargo") is None or shutil.which("lake") is None or shutil.which("bwrap") is None:
        return False
    try:
        resolve_aeneas_toolchain()
        return True
    except AeneasError:
        return False


def _numpy_manifest() -> ProjectManifest:
    return ProjectManifest(
        name="numpy_verified",
        spec_lang="python",
        impl_lang="rust",
        rust_crate_name="numpy_verified",
        rust_namespace="NumpyVerified",
        targets=[
            TargetSpec(
                name="take_wrap",
                body="stub",
                contract="bool",
                params=[("a", "&[i64]"), ("indices", "&[i64]")],
                ret_type="Vec<i64>",
                lean_params=[("a", "Slice I64"), ("indices", "Slice I64")],
                lean_ret_type="alloc.vec.Vec I64",
                spec_lean_params=[("a", "Array (Int)"), ("indices", "Array (Int)")],
                spec_lean_ret_type="Array (Int)",
                impl="rust",
                ffi=True,
                has_pre=True,
                pre_decidable=True,
                has_post=True,
            ),
            TargetSpec(
                name="arange_i64",
                body="stub",
                contract="bool",
                params=[("start", "i64"), ("stop", "i64"), ("step", "i64"), ("max_len", "usize")],
                ret_type="Vec<i64>",
                lean_params=[("start", "I64"), ("stop", "I64"), ("step", "I64"), ("max_len", "Usize")],
                lean_ret_type="alloc.vec.Vec I64",
                spec_lean_params=[("start", "Int"), ("stop", "Int"), ("step", "Int"), ("max_len", "Int")],
                spec_lean_ret_type="Array (Int)",
                impl="rust",
                ffi=True,
                has_pre=True,
                pre_decidable=True,
                has_post=True,
            ),
        ],
    )


def test_pyo3_cargo_toml_and_lib_rs_codegen_for_numpy_targets() -> None:
    m = _numpy_manifest()
    cargo_toml = generate_pyo3_cargo_toml(m, m.targets)
    assert 'crate-type = ["cdylib"]' in cargo_toml
    assert 'numpy_verified = { path = "../../rust" }' in cargo_toml
    assert 'pyo3 = { version = "0.25", features = ["extension-module"] }' in cargo_toml
    assert 'numpy = "0.25"' in cargo_toml

    lib_rs = generate_pyo3_lib_rs(m, m.targets)
    assert "unsafe" not in lib_rs.replace("Zero handwritten `unsafe`", "")
    assert "PyReadonlyArray1<'py, i64>" in lib_rs
    assert "PyResult<Bound<'py, PyArray1<i64>>>" in lib_rs
    assert "numpy_verified::take_wrap(_a_slice, _indices_slice)" in lib_rs
    assert "numpy_verified::arange_i64(start, stop, step, max_len)" in lib_rs
    assert "Ok(_res.into_pyarray(py))" in lib_rs
    assert "fn _numpy_verified_py" in lib_rs

    # Without the specification every array is converted; `take_wrap` only needs the length of `a`.
    so_name = "_numpy_verified_py.cpython-313.so"
    assert "_check_requires('take_wrap', (_a_arr.tolist(), _indices_arr.tolist()))" in generate_rust_python_wrapper(
        m, m.targets, so_name
    )
    rule = "@requires(lambda a, indices: len(a) > 0)\ndef take_wrap(a, indices): ...\n"
    py_wrapper = generate_rust_python_wrapper(m, m.targets, so_name, spec_source=rule)
    assert "import numpy as np" in py_wrapper
    assert "_as_c_array(a, np.int64, 'a')" in py_wrapper
    assert "_check_requires('take_wrap', (_a_arr, _indices_arr))" in py_wrapper
    assert "_check_requires('arange_i64', (_start_val, _stop_val, _step_val, _max_len_val))" in py_wrapper


def test_pyo3_scalar_only_omits_numpy_dependency() -> None:
    m = ProjectManifest(
        name="scalar_demo",
        spec_lang="lean",
        impl_lang="rust",
        rust_crate_name="scalar_demo",
        rust_namespace="ScalarDemo",
        targets=[
            TargetSpec(
                name="isqrt",
                body="stub",
                contract="prop",
                params=[("n", "u64")],
                ret_type="u64",
                lean_params=[("n", "U64")],
                lean_ret_type="U64",
                impl="rust",
                ffi=True,
                has_post=True,
            )
        ],
    )
    cargo_toml = generate_pyo3_cargo_toml(m, m.targets)
    assert 'numpy = ' not in cargo_toml
    lib_rs = generate_pyo3_lib_rs(m, m.targets)
    assert "use numpy::" not in lib_rs
    assert "fn isqrt(n: u64) -> PyResult<u64>" in lib_rs


def test_pyo3_rejects_unsupported_custom_struct_type() -> None:
    m = ProjectManifest(
        name="bad",
        spec_lang="lean",
        impl_lang="rust",
        rust_crate_name="bad",
        rust_namespace="Bad",
        targets=[
            TargetSpec(
                name="f",
                body="stub",
                contract="prop",
                params=[("x", "crate::types::Custom")],
                ret_type="u64",
                lean_params=[("x", "Bad.types.Custom")],
                lean_ret_type="U64",
                impl="rust",
                ffi=True,
            )
        ],
    )
    with pytest.raises(FFIBuildError, match="not supported"):
        generate_pyo3_lib_rs(m, m.targets)


def test_rust_audit_names_the_speccore_predicates_it_trusts(tmp_path: Path) -> None:
    lean = tmp_path / "lean"
    lean.mkdir()
    (lean / "GeneratedSpec.lean").write_text("def p := SpecCore.SumRange xs 0 1 = 0\n", encoding="utf-8")
    (lean / "Spec.lean").write_text("def q := SpecCore.Sorted xs\n", encoding="utf-8")
    report = AuditReport(project_name="numpy_verified", origin="python->rust")
    _populate_tcb(report, tmp_path, _numpy_manifest())
    assert report.tcb.speccore_symbols_in_tcb == ["SumRange"]
    assert report.tcb.speccore_symbols_in_idiomatic == ["Sorted"]


@pytest.mark.skipif(shutil.which("cargo") is None, reason="Requires cargo")
def test_pyo3_bridge_compiles_for_a_function_named_like_its_crate(tmp_path: Path) -> None:
    m = ProjectManifest(
        name="double",
        spec_lang="lean",
        impl_lang="rust",
        rust_crate_name="double",
        rust_namespace="Double",
        targets=[
            TargetSpec(
                name="double",
                body="stub",
                contract="prop",
                params=[("x", "u64")],
                ret_type="u64",
                lean_params=[("x", "U64")],
                lean_ret_type="U64",
                impl="rust",
                ffi=True,
            )
        ],
    )
    src = tmp_path / "rust" / "src"
    src.mkdir(parents=True)
    (src / "lib.rs").write_text("pub fn double(x: u64) -> u64 { 2 * x }\n", encoding="utf-8")
    (tmp_path / "rust" / "Cargo.toml").write_text(
        '[package]\nname = "double"\nversion = "0.1.0"\nedition = "2021"\n', encoding="utf-8"
    )
    built = build_rust_pyo3_library(tmp_path, m, m.targets)
    assert built.load_module().double(21) == 42


@pytest.mark.skipif(not _has_e2e_toolchain(), reason="Requires cargo, lake, bwrap, and built Aeneas")
def test_e2e_rust_pyo3_ffi_build_precondition_audit_and_tamper(tmp_path: Path) -> None:
    proj = tmp_path / "scalar_ffi_demo"
    init_rust_project(proj, spec_lang="python", spec_mode="direct")

    (proj / "spec" / "spec.py").write_text(
        """
from __future__ import annotations
from pyspec import ensures, requires, target

@target
@requires(lambda x: x >= -1000 and x <= 1000)
@ensures(lambda x, res: res == x + 1)
def inc_i64(x: int) -> int: ...
""",
        encoding="utf-8",
    )
    (proj / "rust" / "src" / "lib.rs").write_text(
        """
pub mod types;

pub fn inc_i64(x: i64) -> i64 {
    x + 1
}
""",
        encoding="utf-8",
    )
    (proj / "rust" / "tests" / "domain_pbt.rs").write_text(
        """
#[test]
fn inc_basic() {
    assert_eq!(scalar_ffi_demo::inc_i64(41), 42);
}
""",
        encoding="utf-8",
    )

    sync_rust_project(proj)
    assert (proj / "pbt" / "test_spec_pbt.py").exists()

    (proj / "lean" / "Proof.lean").write_text(
        """
import Aeneas
import ScalarFfiDemo.Types
import ScalarFfiDemo.Funs
import GeneratedSpec
import RustBridge

open Aeneas Aeneas.Std Result

theorem inc_i64_correct (x : I64) (h_pre : GeneratedSpec.inc_i64_pre (RustBridge.toSpecInt_I64 x)) :
    ScalarFfiDemo.inc_i64 x ⦃ res => GeneratedSpec.inc_i64_post (RustBridge.toSpecInt_I64 x) (RustBridge.toSpecInt_I64 res) ⦄ := by
  unfold ScalarFfiDemo.inc_i64 GeneratedSpec.inc_i64_pre GeneratedSpec.inc_i64_post at *
  simp only [RustBridge.toSpecInt_I64] at *
  step*
""",
        encoding="utf-8",
    )

    save_counterexamples(
        proj,
        [Counterexample(target="inc_i64", kind="postcondition", args=[1000], sut_outcome="returned 999")],
    )

    ffi_rep = build_project_ffi(proj, run_pbt=True)
    assert ffi_rep.built.so_path.exists()
    assert ffi_rep.built.wrapper_path.exists()
    assert ffi_rep.pbt_outcome is not None and ffi_rep.pbt_outcome.passed, ffi_rep.pbt_outcome

    native_mod = ffi_rep.built.load_module()
    assert native_mod.inc_i64(41) == 42
    setattr(native_mod, "CHECK_REQUIRES", True)
    with pytest.raises(ValueError, match="Precondition"):
        native_mod.inc_i64(5000)

    # Auto-generated playground.py imports the drop-in naturally and runs cleanly + replays counterexample
    pg = proj / "playground.py"
    assert pg.exists()
    pg_src = pg.read_text(encoding="utf-8")
    assert "import scalar_ffi_demo_ffi as verified" in pg_src
    pg_run = subprocess.run([sys.executable, str(pg)], capture_output=True, text=True, check=False)
    assert pg_run.returncode == 0, pg_run.stderr
    assert "inc_i64(3) -> 4" in pg_run.stdout
    assert "verified.inc_i64(1000) -> 1001" in pg_run.stdout

    audit = audit_project(proj)
    assert audit.passed, audit.format_text()
    cmap = {c.name: c for c in audit.checks}
    assert cmap["ffi_binary_integrity"].passed and not cmap["ffi_binary_integrity"].skipped

    # Rust code or a specification that changed after the proof is never built as verified.
    lib_rs = proj / "rust" / "src" / "lib.rs"
    spec_py = proj / "spec" / "spec.py"
    for path, old, new, reason in (
        (lib_rs, "x + 1", "if x == 777 { 0 } else { x + 1 }", "ScalarFfiDemo/Funs.lean` differs"),
        (spec_py, "x <= 1000", "x <= 2000", "Locked file modified: spec/spec.py"),
    ):
        mode, original = path.stat().st_mode, path.read_text(encoding="utf-8")
        path.chmod(0o644)
        path.write_text(original.replace(old, new), encoding="utf-8")
        with pytest.raises(FFIBuildError, match=reason):
            build_project_ffi(proj, run_pbt=False)
        path.write_text(original, encoding="utf-8")
        path.chmod(mode)

    # Tampering with generated PyO3 bridge must fail `verleank audit`.
    bridge_lib = proj / "dist" / "py_bridge" / "src" / "lib.rs"
    bridge_lib.write_text(bridge_lib.read_text(encoding="utf-8") + "\n// tampered\n", encoding="utf-8")
    tampered = audit_project(proj, skip_pbt=True)
    assert not tampered.passed
    tmap = {c.name: c for c in tampered.checks}
    assert not tmap["ffi_binary_integrity"].passed
