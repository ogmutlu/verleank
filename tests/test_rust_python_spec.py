"""Tests for `--spec python --impl rust` + `RustBridge.lean` + `--spec-mode {idiomatic,extend,direct}`."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from verleank.aeneas import (
    AeneasError,
    render_aeneas_lakefile,
    render_rust_bridge_lean,
    resolve_aeneas_toolchain,
    rust_bridge_expr,
    rust_bridge_fn,
)
from verleank.audit import audit_project
from verleank.cli import main as cli_main
from verleank.manifest import ProjectManifest, PropSpec, TargetSpec, load_locks
from verleank.rust_scaffold import (
    init_rust_project,
    render_rust_challenge,
    render_rust_idiomatic_spec_stub,
    render_rust_proof_stub,
    render_rust_spec_equiv_stub,
    rust_challenge_def_names,
    sync_rust_project,
)


def _has_e2e_toolchain() -> bool:
    if shutil.which("cargo") is None or shutil.which("lake") is None or shutil.which("bwrap") is None:
        return False
    try:
        resolve_aeneas_toolchain()
        return True
    except AeneasError:
        return False


def test_rust_bridge_fn_mappings_and_rejections() -> None:
    assert rust_bridge_fn("I64", "Int") == "RustBridge.toSpecInt_I64"
    assert rust_bridge_fn("Std.U64", "Int") == "RustBridge.toSpecInt_U64"
    assert rust_bridge_fn("Usize", "Int") == "RustBridge.toSpecInt_Usize"
    assert rust_bridge_fn("U64", "Nat") == "RustBridge.toSpecNat_U64"
    assert rust_bridge_fn("Bool", "Bool") == "RustBridge.toSpecBool"
    assert rust_bridge_fn("Slice I64", "Array (Int)") == "(RustBridge.toSpecSlice RustBridge.toSpecInt_I64)"
    assert (
        rust_bridge_fn("alloc.vec.Vec I64", "Array Int")
        == "(RustBridge.toSpecVec RustBridge.toSpecInt_I64)"
    )
    assert (
        rust_bridge_fn("Option Usize", "Option (Int)")
        == "(RustBridge.toSpecOption RustBridge.toSpecInt_Usize)"
    )
    assert rust_bridge_expr("Bool", "Bool", "b") == "b"
    assert rust_bridge_expr("I64", "Int", "x") == "(RustBridge.toSpecInt_I64 x)"

    with pytest.raises(AeneasError):
        rust_bridge_fn("Bool", "Int")
    with pytest.raises(AeneasError):
        rust_bridge_fn("I64", "Nat")
    with pytest.raises(AeneasError):
        rust_bridge_fn("I64", "Array Int")


def test_render_lakefile_and_challenge_for_rust_python_spec() -> None:
    lf = render_aeneas_lakefile(
        "demo",
        "Demo",
        aeneas_path="../aeneas/backends/lean",
        with_spec=False,
        verleank_path="../core/lean",
        with_types=False,
        with_time=True,
    )
    assert 'name = "aeneas"' in lf
    assert 'name = "verleank"' in lf
    assert 'name = "GeneratedSpec"' in lf
    assert 'name = "RustBridge"' in lf
    assert 'name = "TimeM"' in lf
    assert "toSpecSlice_getElem?" in render_rust_bridge_lean()

    lf_idiomatic = render_aeneas_lakefile(
        "demo",
        "Demo",
        aeneas_path="../aeneas/backends/lean",
        with_spec=True,
        verleank_path="../core/lean",
        with_types=False,
        with_spec_equiv=True,
        with_time=True,
    )
    assert 'name = "Spec"' in lf_idiomatic
    assert 'name = "SpecEquiv"' in lf_idiomatic

    direct_manifest = ProjectManifest(
        name="demo",
        spec_lang="python",
        impl_lang="rust",
        spec_mode="direct",
        rust_crate_name="demo",
        rust_namespace="Demo",
        targets=[
            TargetSpec(
                name="inc",
                body="stub",
                contract="bool",
                params=[("x", "i64")],
                ret_type="i64",
                lean_params=[("x", "I64")],
                lean_ret_type="I64",
                spec_lean_params=[("x", "Int")],
                spec_lean_ret_type="Int",
                impl="rust",
                has_pre=True,
                has_post=True,
            )
        ],
    )
    chal, thms = render_rust_challenge(direct_manifest)
    assert thms == ["inc_correct"]
    assert rust_challenge_def_names(direct_manifest) == []
    assert "import GeneratedSpec" in chal
    assert "import RustBridge" in chal
    assert "import Spec" not in chal
    assert "(h_pre : GeneratedSpec.inc_pre (RustBridge.toSpecInt_I64 x))" in chal
    assert "Demo.inc x ⦃ res => GeneratedSpec.inc_post (RustBridge.toSpecInt_I64 x) (RustBridge.toSpecInt_I64 res) ⦄" in chal

    idiomatic_manifest = ProjectManifest(
        name="demo",
        spec_lang="python",
        impl_lang="rust",
        spec_mode="idiomatic",
        rust_crate_name="demo",
        rust_namespace="Demo",
        targets=direct_manifest.targets,
    )
    ichal, ithms = render_rust_challenge(idiomatic_manifest)
    assert ithms == ["SpecEquiv.inc_pre_equiv", "SpecEquiv.inc_post_equiv", "inc_correct"]
    assert rust_challenge_def_names(idiomatic_manifest) == ["Spec.inc_pre", "Spec.inc_post"]
    assert "import Spec" not in ichal
    assert "namespace Spec" in ichal
    assert "namespace SpecEquiv" in ichal
    assert "Spec.inc_pre x ↔ GeneratedSpec.inc_pre (RustBridge.toSpecInt_I64 x)" in ichal
    assert "(h_pre : Spec.inc_pre x)" in ichal
    assert "Demo.inc x ⦃ res => Spec.inc_post x res ⦄" in ichal
    spec_stub = render_rust_idiomatic_spec_stub(idiomatic_manifest)
    assert "import Aeneas" in spec_stub
    assert "import GeneratedSpec" not in spec_stub
    assert "import RustBridge" not in spec_stub
    assert "def inc_pre (x : I64) : Prop := sorry" in spec_stub
    assert "def inc_post (x : I64) (res : I64) : Prop := sorry" in spec_stub
    equiv_stub = render_rust_spec_equiv_stub(idiomatic_manifest)
    assert "import RustBridge" in equiv_stub
    assert "theorem inc_post_equiv" in equiv_stub
    proof_stub = render_rust_proof_stub(idiomatic_manifest)
    assert "import Spec\n" in proof_stub
    assert "import SpecEquiv\n" in proof_stub
    assert "import GeneratedSpec" not in proof_stub
    assert "import RustBridge" not in proof_stub

    # `extend` mode: `Challenge.lean` directly imports locked `Spec.lean` (zero `Spec.* := sorry` holes),
    # proves one-way `_implies` theorems for primary targets, skips `SpecEquiv` for `lean_only` targets,
    # and emits standalone `Spec.<name>_prop` obligations!
    extend_manifest = ProjectManifest(
        name="demo",
        spec_lang="python",
        impl_lang="rust",
        spec_mode="extend",
        rust_crate_name="demo",
        rust_namespace="Demo",
        targets=[
            *direct_manifest.targets,
            TargetSpec(
                name="extra_fn",
                body="stub",
                contract="prop",
                params=[("y", "u64")],
                ret_type="u64",
                lean_params=[("y", "U64")],
                lean_ret_type="U64",
                impl="rust",
                ffi=False,
                has_pre=False,
                has_post=True,
                lean_only=True,
            ),
        ],
        props=[PropSpec(name="inc_unique_prop", lean_params=[("x", "I64")])],
    )
    echal, ethms = render_rust_challenge(extend_manifest)
    assert ethms == [
        "SpecEquiv.inc_pre_implies",
        "SpecEquiv.inc_post_implies",
        "inc_correct",
        "extra_fn_correct",
        "inc_unique_prop",
    ]
    assert rust_challenge_def_names(extend_manifest) == []
    assert "import Spec\n" in echal
    assert "namespace Spec\n" not in echal
    assert "GeneratedSpec.inc_pre (RustBridge.toSpecInt_I64 x) → Spec.inc_pre x" in echal
    assert "Spec.inc_post x res → GeneratedSpec.inc_post (RustBridge.toSpecInt_I64 x) (RustBridge.toSpecInt_I64 res)" in echal
    assert "theorem inc_unique_prop (x : I64) :" in echal
    assert "Spec.inc_unique_prop x" in echal

    # `--spec rust --impl rust --spec-mode extend`: one-way implication against `Demo.spec.*`
    rs_ext_manifest = ProjectManifest(
        name="demo",
        spec_lang="rust",
        impl_lang="rust",
        spec_mode="extend",
        rust_crate_name="demo",
        rust_namespace="Demo",
        targets=[
            TargetSpec(
                name="isqrt",
                body="stub",
                contract="bool",
                params=[("n", "u64")],
                ret_type="u64",
                lean_params=[("n", "U64")],
                lean_ret_type="U64",
                impl="rust",
                has_pre=False,
                has_post=True,
                has_source_pre=False,
                has_source_post=True,
            )
        ],
    )
    rs_echal, rs_ethms = render_rust_challenge(rs_ext_manifest)
    assert rs_ethms == ["SpecEquiv.isqrt_post_implies", "isqrt_correct"]
    assert rust_challenge_def_names(rs_ext_manifest) == []
    assert "import Spec\n" in rs_echal
    assert "Spec.isqrt_post n res → Demo.spec.isqrt_post n res ⦃ holds => holds = true ⦄" in rs_echal
    assert "Demo.isqrt n ⦃ res => Spec.isqrt_post n res ⦄" in rs_echal

    timed_manifest = ProjectManifest(
        name="demo",
        spec_lang="python",
        impl_lang="rust",
        spec_mode="idiomatic",
        rust_crate_name="demo",
        rust_namespace="Demo",
        targets=[
            TargetSpec(
                name="inc",
                body="stub",
                contract="bool",
                params=[("x", "i64")],
                ret_type="i64",
                lean_params=[("x", "I64")],
                lean_ret_type="I64",
                spec_lean_params=[("x", "Int")],
                spec_lean_ret_type="Int",
                impl="rust",
                has_pre=True,
                has_post=True,
                has_time_bound=True,
            )
        ],
    )
    tchal, tthms = render_rust_challenge(timed_manifest)
    assert tthms == [
        "SpecEquiv.inc_pre_equiv",
        "SpecEquiv.inc_post_equiv",
        "SpecEquiv.inc_time_bound_equiv",
        "inc_correct",
        "inc_time_bound",
    ]
    assert rust_challenge_def_names(timed_manifest) == [
        "Spec.inc_pre",
        "Spec.inc_post",
        "Spec.inc_time_bound",
    ]
    assert "Spec.inc_time_bound x = (GeneratedSpec.inc_time_bound (RustBridge.toSpecInt_I64 x)).toNat" in tchal
    assert "Demo.Timed.inc (Spec.inc_time_bound x + 1) x ⦃ tm => tm.time ≤ Spec.inc_time_bound x ⦄" in tchal


def test_cli_init_rust_python_spec_modes_and_rejections(tmp_path: Path) -> None:
    p_default = tmp_path / "rust_py_default"
    assert cli_main(["init", str(p_default), "--spec", "python", "--impl", "rust"]) == 0
    toml_default = (p_default / "verleank.toml").read_text(encoding="utf-8")
    assert 'spec = "python"' in toml_default
    assert 'impl = "rust"' in toml_default
    assert 'spec_mode = "idiomatic"' in toml_default

    p_direct = tmp_path / "rust_py_direct"
    assert cli_main(["init", str(p_direct), "--spec", "python", "--impl", "rust", "--spec-mode", "direct"]) == 0
    assert 'spec_mode = "direct"' in (p_direct / "verleank.toml").read_text(encoding="utf-8")

    p_extend = tmp_path / "rust_py_extend"
    assert cli_main(["init", str(p_extend), "--spec", "python", "--impl", "rust", "--spec-mode", "extend"]) == 0
    assert 'spec_mode = "extend"' in (p_extend / "verleank.toml").read_text(encoding="utf-8")
    assert (p_extend / "lean" / "Spec.lean").exists()
    assert (p_extend / "spec" / "spec.py").exists()

    p_lean_mode = tmp_path / "rust_lean_mode"
    assert cli_main(["init", str(p_lean_mode), "--spec", "lean", "--impl", "rust", "--spec-mode", "direct"]) == 1


@pytest.mark.skipif(not _has_e2e_toolchain(), reason="Requires cargo, lake, bwrap, and built Aeneas")
def test_e2e_rust_with_python_spec_sync_prove_and_audit(tmp_path: Path) -> None:
    proj = tmp_path / "py_rust_demo"
    init_rust_project(proj, spec_lang="python", spec_mode="direct")

    (proj / "spec" / "spec.py").write_text(
        """
from __future__ import annotations
from pyspec import ensures, requires, target

@target
@requires(lambda x: x >= 0 and x < 1000000)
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
fn inc_works() {
    assert_eq!(py_rust_demo::inc_i64(41), 42);
}
""",
        encoding="utf-8",
    )

    sync_rep = sync_rust_project(proj)
    assert sync_rep.manifest.effective_spec_source == "python"
    assert (proj / "lean" / "GeneratedSpec.lean").exists()
    assert (proj / "lean" / "RustBridge.lean").exists()

    (proj / "lean" / "Proof.lean").write_text(
        """
import Aeneas
import PyRustDemo.Types
import PyRustDemo.Funs
import GeneratedSpec
import RustBridge

open Aeneas Aeneas.Std Result

theorem inc_i64_correct (x : I64) (h_pre : GeneratedSpec.inc_i64_pre (RustBridge.toSpecInt_I64 x)) :
    PyRustDemo.inc_i64 x ⦃ res => GeneratedSpec.inc_i64_post (RustBridge.toSpecInt_I64 x) (RustBridge.toSpecInt_I64 res) ⦄ := by
  unfold PyRustDemo.inc_i64 GeneratedSpec.inc_i64_pre GeneratedSpec.inc_i64_post at *
  simp only [RustBridge.toSpecInt_I64] at *
  step*
""",
        encoding="utf-8",
    )

    audit = audit_project(proj)
    assert audit.passed, audit.format_text()
    check_map = {c.name: c for c in audit.checks}
    assert check_map["retranspile_determinism"].passed
    assert check_map["retranslate_determinism"].passed
    assert check_map["lake_comparator"].passed
    assert check_map["lean_sandbox"].passed

    # Tampering with spec/spec.py fails both spec_locks and retranspile_determinism
    (proj / "spec" / "spec.py").write_text(
        """
from __future__ import annotations
from pyspec import ensures, requires, target

@target
@requires(lambda x: x >= 0 and x < 1000000)
@ensures(lambda x, res: res == x + 2)
def inc_i64(x: int) -> int: ...
""",
        encoding="utf-8",
    )
    tampered = audit_project(proj)
    assert not tampered.passed
    t_map = {c.name: c for c in tampered.checks}
    assert not t_map["spec_locks"].passed
    assert not t_map["retranspile_determinism"].passed


@pytest.mark.skipif(not _has_e2e_toolchain(), reason="Requires cargo, lake, bwrap, and built Aeneas")
def test_e2e_rust_with_idiomatic_python_spec_and_spec_equiv_audit(tmp_path: Path) -> None:
    proj = tmp_path / "py_rust_idiom"
    m = init_rust_project(proj, spec_lang="python")
    assert m.is_idiomatic is True

    (proj / "spec" / "spec.py").write_text(
        """
from __future__ import annotations
from pyspec import ensures, requires, target

@target
@requires(lambda x: x >= 0 and x < 1000000)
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
fn inc_works() {
    assert_eq!(py_rust_idiom::inc_i64(41), 42);
}
""",
        encoding="utf-8",
    )

    sync_rep = sync_rust_project(proj)
    assert sync_rep.manifest.is_idiomatic is True
    assert (proj / "lean" / "Spec.lean").exists()
    assert (proj / "lean" / "SpecEquiv.lean").exists()
    assert (proj / "playground.py").exists()

    (proj / "lean" / "Spec.lean").write_text(
        """
import Aeneas

open Aeneas Aeneas.Std

namespace Spec

def inc_i64_pre (x : I64) : Prop :=
  0 ≤ x.val ∧ x.val < 1000000

def inc_i64_post (x : I64) (res : I64) : Prop :=
  res.val = x.val + 1

end Spec
""",
        encoding="utf-8",
    )
    (proj / "lean" / "SpecEquiv.lean").write_text(
        """
import Aeneas
import PyRustIdiom.Types
import GeneratedSpec
import RustBridge
import Spec

open Aeneas Aeneas.Std

namespace SpecEquiv

theorem inc_i64_pre_equiv (x : I64) :
    Spec.inc_i64_pre x ↔ GeneratedSpec.inc_i64_pre (RustBridge.toSpecInt_I64 x) := by
  unfold Spec.inc_i64_pre GeneratedSpec.inc_i64_pre
  simp only [RustBridge.toSpecInt_I64]

theorem inc_i64_post_equiv (x : I64) (res : I64) (_h_pre : Spec.inc_i64_pre x) :
    Spec.inc_i64_post x res ↔
      GeneratedSpec.inc_i64_post (RustBridge.toSpecInt_I64 x) (RustBridge.toSpecInt_I64 res) := by
  unfold Spec.inc_i64_post GeneratedSpec.inc_i64_post
  simp only [RustBridge.toSpecInt_I64]

end SpecEquiv
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Proof.lean").write_text(
        """
import Aeneas
import PyRustIdiom.Types
import PyRustIdiom.Funs
import Spec
import SpecEquiv

open Aeneas Aeneas.Std Result

theorem inc_i64_correct (x : I64) (h_pre : Spec.inc_i64_pre x) :
    PyRustIdiom.inc_i64 x ⦃ res => Spec.inc_i64_post x res ⦄ := by
  unfold PyRustIdiom.inc_i64 Spec.inc_i64_pre Spec.inc_i64_post at *
  step*
""",
        encoding="utf-8",
    )

    audit = audit_project(proj)
    assert audit.passed, audit.format_text()
    cmap = {c.name: c for c in audit.checks}
    assert "SpecEquiv" in cmap["spec_equiv_and_axioms"].summary
    assert cmap["lake_comparator"].passed
    assert audit.tcb.auditable_spec_file is not None
    assert audit.tcb.auditable_spec_file[0] == "lean/Spec.lean"

    # Anti-cheat: importing `GeneratedSpec`, `RustBridge`, or `<Crate>.Funs` inside idiomatic `Spec.lean` is rejected
    for forbidden in ("GeneratedSpec", "RustBridge", "PyRustIdiom.Funs"):
        (proj / "lean" / "Spec.lean").write_text(
            f"import Aeneas\nimport {forbidden}\nopen Aeneas Aeneas.Std\nnamespace Spec\n"
            "def inc_i64_pre (x : I64) : Prop := 0 ≤ x.val ∧ x.val < 1000000\n"
            "def inc_i64_post (x : I64) (res : I64) : Prop := res.val = x.val + 1\nend Spec\n",
            encoding="utf-8",
        )
        bad = audit_project(proj, skip_pbt=True)
        assert not bad.passed, f"Expected audit failure when Spec.lean imports {forbidden}"
        bmap = {c.name: c for c in bad.checks}
        assert not bmap["source_escape_scan"].passed


@pytest.mark.skipif(not _has_e2e_toolchain(), reason="Requires cargo, lake, bwrap, and built Aeneas")
def test_e2e_rust_python_spec_extend_mode_with_extra_target_and_prop(tmp_path: Path) -> None:
    """`--spec python --impl rust --spec-mode extend`: locked `Spec.lean` directly imported by `Challenge.lean`,
    one-way `SpecEquiv` implication, extra Lean-only Rust target, and standalone `Spec.*_prop` theorem.
    """
    proj = tmp_path / "py_rust_ext"
    m = init_rust_project(proj, spec_lang="python", spec_mode="extend")
    assert m.is_extend is True
    assert m.has_user_locked_spec_lean is True

    (proj / "spec" / "spec.py").write_text(
        """
from __future__ import annotations
from pyspec import ensures, requires, target

@target
@requires(lambda x: x >= 0 and x < 1000)
@ensures(lambda x, res: res > x)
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

pub fn dec_i64(x: i64) -> i64 {
    x - 1
}
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Spec.lean").write_text(
        """
import Aeneas
import PyRustExt.Types

open Aeneas Aeneas.Std

namespace Spec

def inc_i64_pre (x : I64) : Prop :=
  0 ≤ x.val ∧ x.val < 1000

-- Strictly stronger than Python's `res > x`!
def inc_i64_post (x : I64) (res : I64) : Prop :=
  res.val = x.val + 1

-- Extra Rust target specified ONLY in locked `lean/Spec.lean` (no `SpecEquiv` needed).
def dec_i64_pre (x : I64) : Prop :=
  0 < x.val

def dec_i64_post (x : I64) (res : I64) : Prop :=
  res.val = x.val - 1

-- Standalone property obligation (`Spec.<name>_prop : Prop`).
def inc_i64_unique_prop (x r1 r2 : I64) : Prop :=
  inc_i64_post x r1 → inc_i64_post x r2 → r1 = r2

end Spec
""",
        encoding="utf-8",
    )
    (proj / "rust" / "tests" / "domain_pbt.rs").write_text(
        """
#[test]
fn inc_and_dec_work() {
    assert_eq!(py_rust_ext::inc_i64(41), 42);
    assert_eq!(py_rust_ext::dec_i64(42), 41);
}
""",
        encoding="utf-8",
    )

    sync_rep = sync_rust_project(proj)
    assert sync_rep.manifest.is_extend is True
    assert [t.name for t in sync_rep.manifest.targets] == ["inc_i64", "dec_i64"]
    assert sync_rep.manifest.targets[0].lean_only is False
    assert sync_rep.manifest.targets[1].lean_only is True
    assert [p.name for p in sync_rep.manifest.props] == ["inc_i64_unique_prop"]

    # `Challenge.lean` imports locked `Spec` directly (no `Spec.* := sorry` holes) and locks `lean/Spec.lean`.
    chal_src = (proj / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    assert "import Spec\n" in chal_src
    assert "namespace Spec\n" not in chal_src
    assert "theorem inc_i64_pre_implies" in chal_src
    assert "theorem inc_i64_post_implies" in chal_src
    assert "dec_i64_post_implies" not in chal_src
    assert "theorem dec_i64_correct" in chal_src
    assert "theorem inc_i64_unique_prop" in chal_src
    assert "lean/Spec.lean" in load_locks(proj).files

    (proj / "lean" / "SpecEquiv.lean").write_text(
        """
import Aeneas
import PyRustExt.Types
import GeneratedSpec
import RustBridge
import Spec

open Aeneas Aeneas.Std Result

namespace SpecEquiv

theorem inc_i64_pre_implies (x : I64) :
    GeneratedSpec.inc_i64_pre (RustBridge.toSpecInt_I64 x) → Spec.inc_i64_pre x := by
  intro h
  unfold GeneratedSpec.inc_i64_pre at h
  unfold Spec.inc_i64_pre
  simp only [RustBridge.toSpecInt_I64] at h
  exact h

theorem inc_i64_post_implies (x : I64) (res : I64)
    (_h_pre : GeneratedSpec.inc_i64_pre (RustBridge.toSpecInt_I64 x)) :
    Spec.inc_i64_post x res →
      GeneratedSpec.inc_i64_post (RustBridge.toSpecInt_I64 x) (RustBridge.toSpecInt_I64 res) := by
  intro h
  unfold Spec.inc_i64_post at h
  unfold GeneratedSpec.inc_i64_post
  simp only [RustBridge.toSpecInt_I64]
  omega

end SpecEquiv
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Proof.lean").write_text(
        """
import Aeneas
import PyRustExt.Types
import PyRustExt.Funs
import Spec
import SpecEquiv

open Aeneas Aeneas.Std Result

theorem inc_i64_correct (x : I64) (h_pre : Spec.inc_i64_pre x) :
    PyRustExt.inc_i64 x ⦃ res => Spec.inc_i64_post x res ⦄ := by
  unfold PyRustExt.inc_i64 Spec.inc_i64_pre Spec.inc_i64_post at *
  step*

theorem dec_i64_correct (x : I64) (h_pre : Spec.dec_i64_pre x) :
    PyRustExt.dec_i64 x ⦃ res => Spec.dec_i64_post x res ⦄ := by
  unfold PyRustExt.dec_i64 Spec.dec_i64_pre Spec.dec_i64_post at *
  step*

theorem inc_i64_unique_prop (x : I64) (r1 : I64) (r2 : I64) :
    Spec.inc_i64_unique_prop x r1 r2 := by
  intro h1 h2
  unfold Spec.inc_i64_post at h1 h2
  scalar_tac
""",
        encoding="utf-8",
    )

    audit = audit_project(proj)
    assert audit.passed, audit.format_text()
    cmap = {c.name: c for c in audit.checks}
    assert "one-way `SpecEquiv`" in cmap["spec_equiv_and_axioms"].summary
    assert cmap["lake_comparator"].passed
    assert any(r == ("inc_i64", "extended (locked Spec.lean): Spec → GeneratedSpec") for r in audit.tcb.spec_relations)
    assert any(r == ("dec_i64", "Lean-only in locked Spec.lean") for r in audit.tcb.spec_relations)

    # Anti-cheat: tampering with user-locked `lean/Spec.lean` is rejected by `spec_locks`!
    spec_path = proj / "lean" / "Spec.lean"
    spec_path.write_text(spec_path.read_text(encoding="utf-8") + "\n-- tampered\n", encoding="utf-8")
    tampered = audit_project(proj, skip_pbt=True)
    assert not tampered.passed
    assert not {c.name: c for c in tampered.checks}["spec_locks"].passed
