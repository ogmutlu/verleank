"""End-to-end tests for the `verleank` CLI (`init`, `sync`, `pbt`, `prompt`, `ffi`, `audit`, `guide`).

Covers:
1. Python-origin mixed spec (`@spec`, `@target` stub with `Prop`, `@oracle(for_=...)`):
   verifies deterministic classification, line-level `Prop` cause reporting + `forall_in_range`
   hint, Step 0 Hypothesis PBT on the oracle, prompt generation, and `verleank guide`.
2. Python-origin executable + `bool` spec full lifecycle in real Lean 4.36.0:
   `init -> sync -> pbt (Step 0) -> idiomatic Spec + biconditional SpecEquiv + Impl + Proof
   -> pbt --lean -> ffi --bench -> audit PASS` + 4 anti-cheating audit rejection tests
   (tampered `spec.py`, `sorry`/`native_decide` escape, weakened one-way `SpecEquiv`, stale `.so`).
3. Lean-origin full lifecycle in real Lean 4.36.0:
   `init --from lean -> sync -> agent Impl + Proof -> pbt -> audit PASS` (verifying
   `bwrap` `lake comparator`, `Plausible`, and TCB footprint reporting).
"""

from __future__ import annotations

import importlib.util
import json
import os
import shutil
import stat
import subprocess
import sys
from pathlib import Path

import pytest

from verleank.analyze import AnalysisError, analyze_lean_spec, analyze_python_spec
from verleank.cli import main as cli_main
from verleank.manifest import LockState, load_locks, load_manifest, spec_fingerprint


def test_cli_guide_and_python_mixed_spec_step0(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Test `guide`, `init`, `sync` (mixed `@target` + `@oracle` + `Prop` cause), `pbt`, `prompt`."""
    assert cli_main(["guide"]) == 0
    guide_out = capsys.readouterr().out
    assert "verleank Spec Writing Guide" in guide_out
    assert "@oracle" in guide_out

    proj = tmp_path / "mixed_demo"
    assert cli_main(["init", str(proj), "--spec", "python", "--impl", "lean"]) == 0
    capsys.readouterr()

    # `init` must NOT copy `SpecCore/` or `vendor/`; it uses Lake `[[require]] path = ...`
    assert not (proj / "lean" / "SpecCore").exists()
    assert not (proj / "lean" / "vendor").exists()
    lakefile_toml = (proj / "lean" / "lakefile.toml").read_text(encoding="utf-8")
    assert 'name = "verleank"' in lakefile_toml
    assert 'name = "plausible"' in lakefile_toml

    (proj / "spec" / "spec.py").write_text(
        '''"""Mixed spec with stub @target (Prop) and executable @oracle."""
from __future__ import annotations

from pyspec import PropLike, ensures, forall, implies, oracle, requires, spec, target


@spec
def is_min_bound(n: int, res: int) -> PropLike:
    return res <= n and forall(int, lambda k: implies(k > n, res < k))


@target
@requires(lambda n: n >= 0)
@ensures(lambda n, res: is_min_bound(n, res))
def find_bound(n: int) -> int:
    ...


@oracle(for_="find_bound")
def naive_bound(n: int) -> int:
    # Arbitrary Python is allowed in Python-only @oracle (set, dict, .append, //, %)
    seen: set[int] = {n}
    cache: dict[int, int] = {k: k for k in seen}
    out: list[int] = []
    out.append(cache[n] + (n // 1) - n + (n % 1))
    return out[0]
''',
        encoding="utf-8",
    )

    assert cli_main(["sync", str(proj), "--no-compile"]) == 0
    sync_out = capsys.readouterr().out
    assert "Target: find_bound" in sync_out
    assert "body:     stub" in sync_out
    assert "contract: prop" in sync_out
    assert "forall" in sync_out
    assert "forall_in_range" in sync_out
    assert "oracle:   naive_bound (Python-only)" in sync_out

    manifest = load_manifest(proj)
    assert manifest.spec_lang == "python" and manifest.impl_lang == "lean"
    assert manifest.mode_summary == "spec=python, impl=lean (spec_mode=idiomatic)"
    assert len(manifest.targets) == 1
    assert manifest.targets[0].oracle == "naive_bound"
    assert manifest.targets[0].pbt_relation == "contract_and_status"
    assert (proj / "lean" / "GeneratedSpec.lean").exists()
    assert not (proj / "lean" / "GeneratedTypes.lean").exists()
    assert not (proj / "lean" / "GeneratedOracle.lean").exists()
    gen_spec_src = (proj / "lean" / "GeneratedSpec.lean").read_text(encoding="utf-8")
    spec_stub_src = (proj / "lean" / "Spec.lean").read_text(encoding="utf-8")
    assert "naive_bound" not in gen_spec_src
    assert "import GeneratedSpec" not in spec_stub_src
    assert (proj / "lean" / "Challenge.lean").exists()
    assert (proj / "lean" / "SpecEquiv.lean").exists()
    pbt_src = (proj / "pbt" / "test_spec_pbt.py").read_text(encoding="utf-8")
    assert "@given(" in pbt_src
    assert 'relation="contract_and_status"' in pbt_src
    assert "import mixed_demo_ffi as verified" in pbt_src

    # Separate agent/user-owned `pbt/test_domain_pbt.py` must be discovered by `verleank pbt --python`
    (proj / "pbt" / "test_domain_pbt.py").write_text(
        "def test_domain_edge_zero() -> None:\n    assert 0 <= 0\n",
        encoding="utf-8",
    )

    # Step 0 Python PBT runs Hypothesis on `@oracle` (`naive_bound`) + `test_domain_pbt.py`
    assert cli_main(["pbt", str(proj), "--python"]) == 0
    pbt_out = capsys.readouterr().out
    assert "[PASS] pbt (python):" in pbt_out
    assert "2 passed" in pbt_out

    # Prompt mentions biconditional SpecEquiv, locked files, and separate domain PBT files
    assert cli_main(["prompt", str(proj), "--print"]) == 0
    prompt_out = capsys.readouterr().out
    assert "SpecEquiv.lean" in prompt_out
    assert "↔" in prompt_out
    assert "find_bound_correct" in prompt_out
    assert "pbt/test_domain_pbt.py" in prompt_out
    assert "lean/DomainPBT.lean" in prompt_out


def test_cli_splits_generated_types_for_custom_adts(tmp_path: Path) -> None:
    """Custom ADTs emit locked `GeneratedTypes.lean`; `Spec.lean` & `Impl.lean` never import `GeneratedSpec`."""
    proj = tmp_path / "adt_demo"
    assert cli_main(["init", str(proj), "--spec", "python", "--impl", "lean"]) == 0
    (proj / "spec" / "spec.py").write_text(
        '''"""Boxed integer spec testing `GeneratedTypes.lean` split."""
from __future__ import annotations

from dataclasses import dataclass

from pyspec import ensures, target


@dataclass(frozen=True)
class Box:
    val: int


@target(ffi=False)
@ensures(lambda b, res: res.val == b.val + 1)
def inc_box(b: Box) -> Box:
    ...
''',
        encoding="utf-8",
    )
    assert cli_main(["sync", str(proj), "--no-compile"]) == 0

    manifest = load_manifest(proj)
    assert manifest.has_types is True
    locks = load_locks(proj)
    assert "lean/GeneratedTypes.lean" in locks.files

    types_src = (proj / "lean" / "GeneratedTypes.lean").read_text(encoding="utf-8")
    gen_spec_src = (proj / "lean" / "GeneratedSpec.lean").read_text(encoding="utf-8")
    spec_stub = (proj / "lean" / "Spec.lean").read_text(encoding="utf-8")
    impl_stub = (proj / "lean" / "Impl.lean").read_text(encoding="utf-8")

    assert "structure Box where" in types_src
    assert "import SpecCore" not in types_src
    assert "import GeneratedTypes" in gen_spec_src
    assert "structure Box where" not in gen_spec_src
    assert "import GeneratedTypes" in spec_stub
    assert "import GeneratedSpec" not in spec_stub
    assert "import Spec" in impl_stub
    assert "import GeneratedSpec" not in impl_stub


def test_cli_python_end_to_end_idiomatic_ffi_audit_and_anticheat(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Full Python-origin lifecycle in real Lean 4.36.0 + FFI `.so` + zero-trust audit + tampering."""
    if shutil.which("lake") is None:
        pytest.skip("lake not available on PATH (run outside sandbox)")

    proj = tmp_path / "tri_sum"
    assert cli_main(["init", str(proj), "--spec", "python", "--impl", "lean"]) == 0
    capsys.readouterr()

    # Executable `@target` with decidable `bool` contract (`O(n)` naive loop -> agent refines to `O(1)`)
    spec_source = '''"""Sum of integers 0 .. n-1."""
from __future__ import annotations

from pyspec import ensures, requires, target


@target
@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, r: 2 * r == n * (n - 1), label="gauss_formula")
def tri_sum(n: int) -> int:
    total: int = 0
    for i in range(n):
        total = total + i
    return total
'''
    (proj / "spec" / "spec.py").write_text(spec_source, encoding="utf-8")

    # 1. Sync with Python backend, then re-sync with compiled native Lean transpiler and verify parity
    assert cli_main(["sync", str(proj)]) == 0
    sync_out = capsys.readouterr().out
    assert "body:     executable" in sync_out
    assert "contract: bool" in sync_out
    # Nothing is proved about a body next to `@ensures`, so `sync` points to `@oracle`.
    assert "warning:  `tri_sum` has a body and `@ensures`" in sync_out
    assert "ground-truth spec compiled cleanly" in sync_out
    py_generated = (proj / "lean" / "GeneratedSpec.lean").read_text(encoding="utf-8")

    # Legacy autogenerated `sandbox.py` is cleaned up on sync, and `playground.py` works pre-FFI
    (proj / "sandbox.py").write_text(
        "# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)\n",
        encoding="utf-8",
    )
    assert cli_main(["sync", str(proj), "--transpiler", "native"]) == 0
    native_sync_out = capsys.readouterr().out
    assert "transpiler: native" in native_sync_out
    assert (proj / "lean" / "GeneratedSpec.lean").read_text(encoding="utf-8") == py_generated
    assert not (proj / "sandbox.py").exists()
    assert (proj / "playground.py").exists()
    pre_ffi_pg = subprocess.run(
        [sys.executable, str(proj / "playground.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert pre_ffi_pg.returncode == 0, pre_ffi_pg.stderr
    assert "[python] spec.tri_sum(3) -> 3" in pre_ffi_pg.stdout
    assert "not built yet" in pre_ffi_pg.stdout

    # `comparator.json` must lock Spec holes, Impl holes, SpecEquiv biconditionals, and *_correct
    cmp_cfg = json.loads((proj / "lean" / "comparator.json").read_text(encoding="utf-8"))
    assert "Spec.tri_sum_pre" in cmp_cfg["definition_names"]
    assert "Spec.tri_sum_post" in cmp_cfg["definition_names"]
    assert "Impl.tri_sum" in cmp_cfg["definition_names"]
    assert "SpecEquiv.tri_sum_pre_equiv" in cmp_cfg["theorem_names"]
    assert "SpecEquiv.tri_sum_post_equiv" in cmp_cfg["theorem_names"]
    assert "tri_sum_correct" in cmp_cfg["theorem_names"]

    # 2. Step 0 Python PBT on the naive executable target
    assert cli_main(["pbt", str(proj), "--python"]) == 0
    capsys.readouterr()

    # 3. Simulate external agent writing clean functional Spec.lean, biconditional SpecEquiv.lean,
    #    fast O(1) Impl.lean, and verified Proof.lean
    (proj / "lean" / "Spec.lean").write_text(
        """namespace Spec

def tri_sum_pre (n : Int) : Prop :=
  0 ≤ n

def tri_sum_post (n res : Int) : Prop :=
  2 * res = n * (n - 1)

end Spec
""",
        encoding="utf-8",
    )

    (proj / "lean" / "SpecEquiv.lean").write_text(
        """import GeneratedSpec
import Spec

namespace SpecEquiv

theorem tri_sum_pre_equiv (n : Int) :
    Spec.tri_sum_pre n ↔ GeneratedSpec.tri_sum_pre n := by
  unfold Spec.tri_sum_pre GeneratedSpec.tri_sum_pre
  omega

theorem tri_sum_post_equiv (n : Int) (res : Int) (_h_pre : GeneratedSpec.tri_sum_pre n) :
    Spec.tri_sum_post n res ↔ GeneratedSpec.tri_sum_post n res := by
  unfold Spec.tri_sum_post GeneratedSpec.tri_sum_post
  constructor <;> intro h <;> exact h

end SpecEquiv
""",
        encoding="utf-8",
    )

    (proj / "lean" / "Impl.lean").write_text(
        """namespace Impl

def tri_sum (n : Int) : Int :=
  (n * (n - 1)) / 2

end Impl
""",
        encoding="utf-8",
    )

    (proj / "lean" / "Proof.lean").write_text(
        """import Spec
import SpecEquiv
import Impl

private theorem two_mul_ediv_two_of_consecutive (n : Int) :
    2 * ((n * (n - 1)) / 2) = n * (n - 1) := by
  have hmod : (n * (n - 1)) % 2 = 0 := by
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · have : (n * (n - 1)) % 2 = ((n % 2) * ((n - 1) % 2)) % 2 := Int.mul_emod n (n - 1) 2
      rw [this, h0]; simp
    · have hm1 : (n - 1) % 2 = 0 := by omega
      have : (n * (n - 1)) % 2 = ((n % 2) * ((n - 1) % 2)) % 2 := Int.mul_emod n (n - 1) 2
      rw [this, hm1]; simp
  omega

theorem tri_sum_correct (n : Int) (_h_pre : Spec.tri_sum_pre n) :
    Spec.tri_sum_post n (Impl.tri_sum n) := by
  unfold Spec.tri_sum_post Impl.tri_sum
  exact two_mul_ediv_two_of_consecutive n
""",
        encoding="utf-8",
    )

    # 4. Run Lean Plausible PBT on Impl
    assert cli_main(["pbt", str(proj), "--lean"]) == 0
    lean_pbt_out = capsys.readouterr().out
    assert "[PASS] pbt (lean):" in lean_pbt_out

    # 5. Build native FFI `.so` + run binary PBT + speedup benchmark
    assert cli_main(["ffi", str(proj), "--bench"]) == 0
    ffi_out = capsys.readouterr().out
    assert "[PASS] FFI binary PBT:" in ffi_out
    assert "[BENCH] tri_sum:" in ffi_out
    assert (proj / "dist" / "tri_sum_ffi.py").exists()

    # A specification that changed after `sync` is not the one that was proved.
    spec_py = proj / "spec" / "spec.py"
    spec_mode, spec_text = spec_py.stat().st_mode, spec_py.read_text(encoding="utf-8")
    spec_py.chmod(0o644)
    spec_py.write_text(spec_text + "\n# changed\n", encoding="utf-8")
    assert cli_main(["ffi", str(proj)]) == 1
    assert "Locked file modified: spec/spec.py" in capsys.readouterr().err
    spec_py.write_text(spec_text, encoding="utf-8")
    spec_py.chmod(spec_mode)

    # 5a. Generated FFIExports.lean does NOT check preconditions in Lean; it proves the
    # weakened conditional `export_tri_sum_sound`; Python `tri_sum_ffi.py` checks `@requires` on demand.
    ffi_exports_src = (proj / "lean" / "FFIExports.lean").read_text(encoding="utf-8")
    assert "dec_pre_tri_sum" not in ffi_exports_src
    assert "FFI.Codec.encErr 3" not in ffi_exports_src
    assert "theorem export_tri_sum_sound" in ffi_exports_src
    assert "((GeneratedSpec.tri_sum_pre _verleank_arg_0) →" in ffi_exports_src
    ffi_wrapper_src = (proj / "dist" / "tri_sum_ffi.py").read_text(encoding="utf-8")
    assert "_check_requires('tri_sum'" in ffi_wrapper_src
    tri_spec = importlib.util.spec_from_file_location(
        "_test_tri_sum_pre_ffi", proj / "dist" / "tri_sum_ffi.py"
    )
    assert tri_spec is not None and tri_spec.loader is not None
    tri_mod = importlib.util.module_from_spec(tri_spec)
    tri_spec.loader.exec_module(tri_mod)
    assert tri_mod.tri_sum(5) == 10
    setattr(tri_mod, "CHECK_REQUIRES", True)
    with pytest.raises(ValueError):
        tri_mod.tri_sum(-1)

    # 5b. Autogenerated Python playground (spec + FFI) and Lean sandbox run cleanly; no duplicate sandbox.py
    assert not (proj / "sandbox.py").exists()
    assert (proj / "playground.py").exists()
    assert (proj / "lean" / "Sandbox.lean").exists()
    py_pg = subprocess.run(
        [sys.executable, str(proj / "playground.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert py_pg.returncode == 0, py_pg.stderr
    assert "[python] spec.tri_sum(3) -> 3" in py_pg.stdout
    assert "[ffi]    tri_sum(3) -> 3" in py_pg.stdout
    lean_sb = subprocess.run(
        ["lake", "env", "lean", "Sandbox.lean"],
        cwd=proj / "lean",
        capture_output=True,
        text=True,
        check=False,
    )
    assert lean_sb.returncode == 0, lean_sb.stderr
    assert "3" in lean_sb.stdout

    # 6. Run full zero-trust audit (`--json` and text) -> MUST PASS 100%
    assert cli_main(["audit", str(proj), "--json"]) == 0
    audit_data = json.loads(capsys.readouterr().out)
    assert audit_data["passed"] is True
    by_name = {c["name"]: c for c in audit_data["checks"]}
    assert by_name["spec_locks"]["passed"] is True
    assert by_name["retranspile_determinism"]["passed"] is True
    assert by_name["source_escape_scan"]["passed"] is True
    assert by_name["lake_build"]["passed"] is True
    assert "lake_check_kernel" not in by_name
    assert by_name["spec_equiv_and_axioms"]["passed"] is True
    assert by_name["lake_comparator"]["passed"] is True
    assert by_name["lean_plausible_pbt"]["passed"] is True
    assert by_name["python_hypothesis_pbt"]["passed"] is True
    assert by_name["ffi_binary_integrity"]["passed"] is True
    assert audit_data["tcb"]["auditable_spec_file"]["path"] == "lean/Spec.lean"
    tcb_paths = [entry["path"] for entry in audit_data["tcb"]["tcb_files"]]
    assert "lean/Spec.lean" in tcb_paths
    assert "lean/FFIExports.lean" in tcb_paths
    assert "dist/tri_sum_shim.c" in tcb_paths
    assert "lean/Spec.lean" not in audit_data["tcb"]["untrusted_verified_files"]
    assert audit_data["tcb"]["speccore_symbols_in_tcb"] == []
    assert audit_data["tcb"]["ffi_preconditions"] == [
        {"target": "tri_sum", "status": "caller's responsibility (assumed by the proof; the Python wrapper can check it, off by default)"}
    ]

    # 7. Anti-cheating checks:
    # (a) Tamper `spec/spec.py` -> audit MUST reject on spec_locks & retranspile_determinism
    (proj / "spec" / "spec.py").write_text(spec_source + "\n# tampered\n", encoding="utf-8")
    assert cli_main(["audit", str(proj), "--json", "--skip-pbt"]) == 1
    tamper_data = json.loads(capsys.readouterr().out)
    tamper_by_name = {c["name"]: c for c in tamper_data["checks"]}
    assert tamper_by_name["spec_locks"]["passed"] is False
    (proj / "spec" / "spec.py").write_text(spec_source, encoding="utf-8")

    # (b) Sneak `native_decide` into Proof.lean -> audit MUST reject on source_escape_scan
    good_proof = (proj / "lean" / "Proof.lean").read_text(encoding="utf-8")
    (proj / "lean" / "Proof.lean").write_text(
        good_proof + "\nprivate theorem sneak : 1 + 1 = 2 := by native_decide\n",
        encoding="utf-8",
    )
    assert cli_main(["audit", str(proj), "--json", "--skip-pbt"]) == 1
    esc_data = json.loads(capsys.readouterr().out)
    assert {c["name"]: c for c in esc_data["checks"]}["source_escape_scan"]["passed"] is False
    (proj / "lean" / "Proof.lean").write_text(good_proof, encoding="utf-8")

    # (c) Weaken SpecEquiv.lean from biconditional (`↔`) to one-way (`→`) -> MUST reject!
    good_equiv = (proj / "lean" / "SpecEquiv.lean").read_text(encoding="utf-8")
    (proj / "lean" / "SpecEquiv.lean").write_text(
        good_equiv.replace("Spec.tri_sum_pre n ↔ GeneratedSpec.tri_sum_pre n", "GeneratedSpec.tri_sum_pre n → Spec.tri_sum_pre n")
        .replace("unfold Spec.tri_sum_pre GeneratedSpec.tri_sum_pre\n  omega", "intro h; unfold Spec.tri_sum_pre GeneratedSpec.tri_sum_pre at *; omega"),
        encoding="utf-8",
    )
    assert cli_main(["audit", str(proj), "--json", "--skip-pbt"]) == 1
    eq_data = json.loads(capsys.readouterr().out)
    assert {c["name"]: c for c in eq_data["checks"]}["spec_equiv_and_axioms"]["passed"] is False
    (proj / "lean" / "SpecEquiv.lean").write_text(good_equiv, encoding="utf-8")

    # (d) Tamper generated FFI facade after `verleank ffi` -> artifact hash mismatch detected!
    good_wrapper = (proj / "dist" / "tri_sum_ffi.py").read_text(encoding="utf-8")
    (proj / "dist" / "tri_sum_ffi.py").write_text(
        good_wrapper + "\n# tampered wrapper\n",
        encoding="utf-8",
    )
    assert cli_main(["audit", str(proj), "--json", "--skip-pbt"]) == 1
    tamper_ffi_data = json.loads(capsys.readouterr().out)
    assert {c["name"]: c for c in tamper_ffi_data["checks"]}["ffi_binary_integrity"]["passed"] is False
    (proj / "dist" / "tri_sum_ffi.py").write_text(good_wrapper, encoding="utf-8")

    # (e) Modify Impl.lean after `verleank ffi` -> stale `.so` detected by audit!
    good_impl = (proj / "lean" / "Impl.lean").read_text(encoding="utf-8")
    (proj / "lean" / "Impl.lean").write_text(good_impl + "\n-- edited after ffi\n", encoding="utf-8")
    assert cli_main(["audit", str(proj), "--json", "--skip-pbt"]) == 1
    stale_data = json.loads(capsys.readouterr().out)
    assert {c["name"]: c for c in stale_data["checks"]}["ffi_binary_integrity"]["passed"] is False


def test_cli_lean_origin_end_to_end_and_audit(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Full Lean-origin lifecycle: `init --from lean -> sync -> Impl+Proof -> pbt -> audit PASS`."""
    if shutil.which("lake") is None:
        pytest.skip("lake not available on PATH (run outside sandbox)")

    proj = tmp_path / "lean_isqrt"
    assert cli_main(["init", str(proj), "--spec", "lean", "--impl", "lean"]) == 0
    capsys.readouterr()

    assert not (proj / "spec").exists()
    assert not (proj / "pbt").exists()

    # Sync starter `lean/Spec.lean` (`isqrt_pre`, `isqrt_post`)
    assert cli_main(["sync", str(proj)]) == 0
    sync_out = capsys.readouterr().out
    assert "Target: isqrt" in sync_out
    assert not (proj / "lean" / "GeneratedSpec.lean").exists()
    assert not (proj / "lean" / "SpecEquiv.lean").exists()

    # Simulate agent writing verified Impl.lean + Proof.lean
    (proj / "lean" / "Impl.lean").write_text(
        """namespace Impl

def isqrt (n : Nat) : Nat :=
  Nat.sqrt n

end Impl
""",
        encoding="utf-8",
    )

    (proj / "lean" / "Proof.lean").write_text(
        """import Spec
import Impl

theorem isqrt_correct (n : Nat) (_h_pre : Spec.isqrt_pre n) :
    Spec.isqrt_post n (Impl.isqrt n) := by
  unfold Spec.isqrt_post Impl.isqrt
  exact ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩
""",
        encoding="utf-8",
    )

    # Agent adds a separate domain-specific Lean `Plausible` check in `lean/DomainPBT.lean`
    assert (proj / "lean" / "DomainPBT.lean").exists()
    (proj / "lean" / "DomainPBT.lean").write_text(
        """import SpecCore.PBT
import Spec
import Impl

namespace DomainPBT

open SpecCore.PBT

def checks : List (IO Bool) := [
  checkPropIO "domain: isqrt 0 = 0" (Impl.isqrt 0 = 0)
]

end DomainPBT
""",
        encoding="utf-8",
    )

    # `verleank pbt` on Lean-origin runs BOTH auto-generated `PBT.lean` AND `DomainPBT.checks`
    assert cli_main(["pbt", str(proj)]) == 0
    pbt_out = capsys.readouterr().out
    assert "[PASS] pbt (lean):" in pbt_out
    assert "2 passed, 0 failed" in pbt_out
    assert "pbt (python)" not in pbt_out

    # `verleank ffi` works directly on Lean-origin projects (no `spec/spec.py` needed!)
    assert cli_main(["ffi", str(proj)]) == 0
    ffi_out = capsys.readouterr().out
    assert "Built native FFI library:" in ffi_out
    wrapper_path = proj / "dist" / "lean_isqrt_ffi.py"
    assert wrapper_path.exists()
    mod_spec = importlib.util.spec_from_file_location("_test_lean_origin_isqrt_ffi", wrapper_path)
    assert mod_spec is not None and mod_spec.loader is not None
    ffi_mod = importlib.util.module_from_spec(mod_spec)
    mod_spec.loader.exec_module(ffi_mod)
    assert ffi_mod.isqrt(0) == 0
    assert ffi_mod.isqrt(15) == 3
    assert ffi_mod.isqrt(10**12) == 10**6
    assert ffi_mod.isqrt(1 << 100) == 1 << 50
    with pytest.raises(ValueError):
        ffi_mod.isqrt(-1)
    with pytest.raises(TypeError):
        ffi_mod.isqrt(True)

    # Full audit passes (including `bwrap` `lake comparator`, FFI integrity, + TCB footprint)
    assert cli_main(["audit", str(proj)]) == 0
    audit_text = capsys.readouterr().out
    assert "— PASS ===" in audit_text
    assert "[PASS] ffi_binary_integrity:" in audit_text
    assert "TCB Footprint" in audit_text
    assert "lean/Spec.lean" in audit_text
    assert "SpecCore predicates used in TCB: none" in audit_text


def test_cli_analyze_lean_spec_multiline_comments_and_inductive(tmp_path: Path) -> None:
    """`analyze_lean_spec` handles comments with fake `def`s, multiline decls, deep `∀`, and inductives."""
    proj = tmp_path / "lean_complex_spec"
    assert cli_main(["init", str(proj), "--spec", "lean", "--impl", "lean"]) == 0
    spec_path = proj / "lean" / "Spec.lean"
    padding = "\n  ".join([f"n + {i} ≥ {i} ∧" for i in range(45)])
    spec_path.write_text(
        f"""/-!
Fake commented-out declarations must be ignored:
def ghost_post (x : Nat) (r : Nat) : Prop := x = r
sorry
-/

namespace Spec

private abbrev helperBound (n r : Nat) : Prop :=
  r ≤ n

def dec_ok_pre (n : Nat) : Prop :=
  n ≥ 0

def dec_ok_post
    (n : Nat)
    (r : Nat)
    : Prop :=
  helperBound n r ∧ r * 2 ≤ n * 2

inductive EvenProp : Nat → Prop where
  | zero : EvenProp 0
  | step : EvenProp n → EvenProp (n + 2)

def deep_prop_pre (n : Nat) : Prop := True

def deep_prop_post (n : Nat) (res : Bool) : Prop :=
  {padding}
  ((res = true) ↔ ∀ k : Nat, EvenProp (n + k) → k ≥ 0)

def double_spec : Nat → Nat :=
  fun n => n + n

end Spec
""",
        encoding="utf-8",
    )

    # 1. Offline comment-stripped multiline fallback (`use_lean=False`)
    fb = analyze_lean_spec(spec_path, project_name="lean_complex_spec", use_lean=False).manifest
    fb_by_name = {t.name: t for t in fb.targets}
    assert "ghost" not in fb_by_name
    assert fb_by_name["dec_ok"].lean_params == [("n", "Nat")]
    assert fb_by_name["dec_ok"].lean_ret_type == "Nat"
    assert fb_by_name["dec_ok"].contract == "bool"
    assert fb_by_name["deep_prop"].contract == "prop"

    # 2. Real Lean 4.36.0 Environment inspection (`use_lean=True`)
    if shutil.which("lake") is not None:
        real = analyze_lean_spec(spec_path, project_name="lean_complex_spec", use_lean=True).manifest
        real_by_name = {t.name: t for t in real.targets}
        assert "ghost" not in real_by_name
        assert real_by_name["dec_ok"].lean_params == [("n", "Nat")]
        assert real_by_name["dec_ok"].lean_ret_type == "Nat"
        assert real_by_name["dec_ok"].contract == "bool"
        assert real_by_name["deep_prop"].lean_params == [("n", "Nat")]
        assert real_by_name["deep_prop"].lean_ret_type == "Bool"
        assert real_by_name["deep_prop"].contract == "prop"
        # Arrow-type `double_spec : Nat → Nat` gets sanitized parameter name via Lean Environment!
        assert real_by_name["double"].body == "executable"
        assert len(real_by_name["double"].lean_params) == 1
        assert real_by_name["double"].lean_params[0][1] == "Nat"
        assert real_by_name["double"].lean_ret_type == "Nat"


def test_cli_sync_says_that_a_body_without_ensures_is_the_specification(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    proj = tmp_path / "double"
    assert cli_main(["init", str(proj), "--spec", "python", "--impl", "lean"]) == 0
    (proj / "spec" / "spec.py").write_text(
        """from __future__ import annotations

from pyspec import target


@target
def double(n: int) -> int:
    return n + n
""",
        encoding="utf-8",
    )
    capsys.readouterr()
    assert cli_main(["sync", str(proj), "--no-compile"]) == 0
    sync_out = capsys.readouterr().out
    assert "contract: the body (the implementation must return the same result)" in sync_out
    assert "oracle:   the body" in sync_out
    assert "warning:" not in sync_out


def test_cli_target_impl_python_and_oracle_validation(tmp_path: Path) -> None:
    """Analyzer rejects invalid `@target(impl=...)` and `@oracle(...)` specs early."""
    # 1. `@target(impl="python")` on a `...` stub is rejected
    p1 = tmp_path / "stub_py.py"
    p1.write_text(
        """from __future__ import annotations
from pyspec import ensures, target

@target(impl="python")
@ensures(lambda x, r: r == x + 1)
def inc(x: int) -> int:
    ...
""",
        encoding="utf-8",
    )
    with pytest.raises(AnalysisError, match="fully executable Python body"):
        analyze_python_spec(p1, project_name="stub_py")

    # 2. `@target(impl="python")` without `@ensures` is rejected
    p2 = tmp_path / "no_post_py.py"
    p2.write_text(
        """from __future__ import annotations
from pyspec import target

@target(impl="python")
def inc(x: int) -> int:
    return x + 1
""",
        encoding="utf-8",
    )
    with pytest.raises(AnalysisError, match="at least one `@ensures` contract"):
        analyze_python_spec(p2, project_name="no_post_py")

    # 3. Removed `@oracle(for_=..., verify=True)` option is rejected
    p3 = tmp_path / "removed_verify_opt.py"
    p3.write_text(
        """from __future__ import annotations
from pyspec import ensures, oracle, target

@target
@ensures(lambda x, r: r == x + 1)
def inc(x: int) -> int:
    ...

@oracle(for_="inc", verify=True)
def inc_ora(x: int) -> int:
    return x + 1
""",
        encoding="utf-8",
    )
    with pytest.raises(AnalysisError, match="Unknown @oracle option"):
        analyze_python_spec(p3, project_name="removed_verify_opt", run_stage1=False)

    # 4. `@target` referencing an `@oracle` function directly is rejected
    p4 = tmp_path / "calls_ora.py"
    p4.write_text(
        """from __future__ import annotations
from pyspec import ensures, oracle, target

@oracle(for_="inc")
def inc_ora(x: int) -> int:
    return x + 1

@target(impl="python")
@ensures(lambda x, r: r == x + 1)
def inc(x: int) -> int:
    return inc_ora(x)
""",
        encoding="utf-8",
    )
    with pytest.raises(AnalysisError, match="Python-only @oracle"):
        analyze_python_spec(p4, project_name="calls_ora")


def test_cli_target_impl_python_idiomatic_direct_ffi_and_audit(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """End-to-end `--spec python --impl python` in real Lean 4.36.0 (`idiomatic` + `direct` + FFI + audit)."""
    if shutil.which("lake") is None:
        pytest.skip("lake not available on PATH (run outside sandbox)")

    spec_source = '''"""Direct Python verification target (`--impl python`)."""
from __future__ import annotations

from pyspec import ensures, requires, target


@target
@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, r: r == 2 * n + 1, label="odd_linear")
def double_plus_one(n: int) -> int:
    return n + n + 1
'''

    # --- Part A: Default idiomatic mode (Spec + SpecEquiv + Proof, NO Impl.lean) ---
    proj = tmp_path / "py_verify_idiomatic"
    assert cli_main(["init", str(proj), "--spec", "python", "--impl", "python"]) == 0
    (proj / "spec" / "spec.py").write_text(spec_source, encoding="utf-8")
    capsys.readouterr()

    assert cli_main(["sync", str(proj)]) == 0
    sync_out = capsys.readouterr().out
    assert "spec=python, impl=python (spec_mode=idiomatic)" in sync_out
    assert "impl:     python" in sync_out
    assert "warning:" not in sync_out  # here the body is what is proved
    assert not (proj / "lean" / "Impl.lean").exists()

    manifest = load_manifest(proj)
    assert manifest.needs_lean_impl is False
    assert manifest.has_python_impl is True
    assert manifest.targets[0].impl == "python"

    challenge_src = (proj / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    assert "namespace Impl" not in challenge_src
    assert "GeneratedSpec.double_plus_one_spec" in challenge_src
    cmp_cfg = json.loads((proj / "lean" / "comparator.json").read_text(encoding="utf-8"))
    assert "Impl.double_plus_one" not in cmp_cfg["definition_names"]
    assert "Spec.double_plus_one_pre" in cmp_cfg["definition_names"]
    assert "Spec.double_plus_one_post" in cmp_cfg["definition_names"]
    assert "double_plus_one_correct" in cmp_cfg["theorem_names"]

    # Prompt omits Impl.lean and points to GeneratedSpec.double_plus_one_spec
    assert cli_main(["prompt", str(proj), "--print"]) == 0
    prompt_out = capsys.readouterr().out
    assert "GeneratedSpec.double_plus_one_spec" in prompt_out
    assert "**`lean/Impl.lean`**" not in prompt_out

    # Both Python and Lean Plausible PBT work immediately (no Impl.lean needed)
    assert cli_main(["pbt", str(proj)]) == 0
    pbt_out = capsys.readouterr().out
    assert "[PASS] pbt (python):" in pbt_out
    assert "[PASS] pbt (lean):" in pbt_out

    # Write idiomatic Spec, biconditional SpecEquiv, and Proof directly for the Python body
    (proj / "lean" / "Spec.lean").write_text(
        """namespace Spec

def double_plus_one_pre (n : Int) : Prop :=
  0 ≤ n

def double_plus_one_post (n res : Int) : Prop :=
  res = 2 * n + 1

end Spec
""",
        encoding="utf-8",
    )
    (proj / "lean" / "SpecEquiv.lean").write_text(
        """import GeneratedSpec
import Spec

namespace SpecEquiv

theorem double_plus_one_pre_equiv (n : Int) :
    Spec.double_plus_one_pre n ↔ GeneratedSpec.double_plus_one_pre n := by
  unfold Spec.double_plus_one_pre GeneratedSpec.double_plus_one_pre
  omega

theorem double_plus_one_post_equiv (n : Int) (res : Int) (_h_pre : GeneratedSpec.double_plus_one_pre n) :
    Spec.double_plus_one_post n res ↔ GeneratedSpec.double_plus_one_post n res := by
  unfold Spec.double_plus_one_post GeneratedSpec.double_plus_one_post
  constructor <;> intro h <;> exact h

end SpecEquiv
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Proof.lean").write_text(
        """import Spec
import SpecEquiv
import GeneratedSpec

theorem double_plus_one_correct (n : Int) (_h_pre : Spec.double_plus_one_pre n) :
    Spec.double_plus_one_post n (GeneratedSpec.double_plus_one_spec n) := by
  unfold Spec.double_plus_one_post GeneratedSpec.double_plus_one_spec
  omega
""",
        encoding="utf-8",
    )

    # FFI exports `GeneratedSpec.double_plus_one_spec` directly into a verified `.so`
    assert cli_main(["ffi", str(proj), "--bench"]) == 0
    ffi_out = capsys.readouterr().out
    assert "[PASS] FFI binary PBT:" in ffi_out
    assert "[BENCH] double_plus_one:" in ffi_out

    # Full zero-trust audit passes (locks, determinism, axioms, bwrap comparator, PBT, FFI)
    assert cli_main(["audit", str(proj), "--json"]) == 0
    audit_data = json.loads(capsys.readouterr().out)
    assert audit_data["passed"] is True
    by_name = {c["name"]: c for c in audit_data["checks"]}
    assert by_name["spec_equiv_and_axioms"]["passed"] is True
    assert by_name["lake_comparator"]["passed"] is True
    assert by_name["ffi_binary_integrity"]["passed"] is True
    assert "lean/Impl.lean" not in audit_data["tcb"]["untrusted_verified_files"]

    # --- Part B: `--spec-mode direct` with `--impl python` (zero definition holes) ---
    proj_direct = tmp_path / "py_verify_direct"
    assert cli_main(["init", str(proj_direct), "--spec", "python", "--impl", "python", "--spec-mode", "direct"]) == 0
    (proj_direct / "spec" / "spec.py").write_text(spec_source, encoding="utf-8")
    capsys.readouterr()

    assert cli_main(["sync", str(proj_direct)]) == 0
    capsys.readouterr()
    assert not (proj_direct / "lean" / "Impl.lean").exists()
    direct_cmp = json.loads((proj_direct / "lean" / "comparator.json").read_text(encoding="utf-8"))
    assert direct_cmp["definition_names"] == []
    assert direct_cmp["theorem_names"] == ["double_plus_one_correct"]

    (proj_direct / "lean" / "Proof.lean").write_text(
        """import GeneratedSpec

open GeneratedSpec

theorem double_plus_one_correct (n : Int) (_h_pre : GeneratedSpec.double_plus_one_pre n) :
    GeneratedSpec.double_plus_one_post n (GeneratedSpec.double_plus_one_spec n) := by
  unfold GeneratedSpec.double_plus_one_post GeneratedSpec.double_plus_one_spec
  omega
""",
        encoding="utf-8",
    )

    assert cli_main(["audit", str(proj_direct), "--json"]) == 0
    direct_audit = json.loads(capsys.readouterr().out)
    assert direct_audit["passed"] is True
    assert {c["name"]: c for c in direct_audit["checks"]}["lake_comparator"]["passed"] is True


def test_cli_python_only_arbitrary_oracle_end_to_end(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """End-to-end Python-only `@oracle` using arbitrary Python (`dict`, `set`, `.append`, `//`, `%`)."""
    if shutil.which("lake") is None:
        pytest.skip("lake not available on PATH (run outside sandbox)")

    proj = tmp_path / "python_oracle_demo"
    assert cli_main(["init", str(proj), "--spec", "python", "--impl", "lean"]) == 0
    (proj / "spec" / "spec.py").write_text(
        '''"""Stub @target paired with an arbitrary-Python @oracle and private oracle helper."""
from __future__ import annotations

from pyspec import ensures, oracle, requires, target


@target
@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, r: r == 2 * n, label="is_double")
def fast_double(n: int) -> int:
    ...


def _oracle_double_helper(n: int) -> int:
    seen: set[int] = {n}
    memo: dict[int, int] = {k: (k * 4) // 2 + (k % 1) for k in seen}
    acc: list[int] = []
    acc.append(memo[n])
    return acc[0]


@oracle(for_="fast_double")
def slow_double(n: int) -> int:
    return _oracle_double_helper(n)
''',
        encoding="utf-8",
    )
    capsys.readouterr()

    assert cli_main(["sync", str(proj)]) == 0
    sync_out = capsys.readouterr().out
    assert "oracle:   slow_double (Python-only)" in sync_out

    manifest = load_manifest(proj)
    assert manifest.targets[0].oracle == "slow_double"
    assert not (proj / "lean" / "GeneratedOracle.lean").exists()
    gen_spec = (proj / "lean" / "GeneratedSpec.lean").read_text(encoding="utf-8")
    assert "slow_double" not in gen_spec
    assert "_oracle_double_helper" not in gen_spec

    locks = load_locks(proj)
    assert "lean/GeneratedOracle.lean" not in locks.files

    cmp_cfg = json.loads((proj / "lean" / "comparator.json").read_text(encoding="utf-8"))
    assert "fast_double_correct" in cmp_cfg["theorem_names"]
    assert "slow_double_correct" not in cmp_cfg["theorem_names"]

    # Step 0 Python PBT runs Hypothesis against the arbitrary-Python `@oracle`
    assert cli_main(["pbt", str(proj), "--python"]) == 0
    assert "[PASS] pbt (python):" in capsys.readouterr().out

    (proj / "lean" / "Spec.lean").write_text(
        """namespace Spec

def fast_double_pre (n : Int) : Prop :=
  0 ≤ n

def fast_double_post (n res : Int) : Prop :=
  res = 2 * n

end Spec
""",
        encoding="utf-8",
    )
    (proj / "lean" / "SpecEquiv.lean").write_text(
        """import GeneratedSpec
import Spec

namespace SpecEquiv

theorem fast_double_pre_equiv (n : Int) :
    Spec.fast_double_pre n ↔ GeneratedSpec.fast_double_pre n := by
  unfold Spec.fast_double_pre GeneratedSpec.fast_double_pre
  omega

theorem fast_double_post_equiv (n : Int) (res : Int) (_h_pre : GeneratedSpec.fast_double_pre n) :
    Spec.fast_double_post n res ↔ GeneratedSpec.fast_double_post n res := by
  unfold Spec.fast_double_post GeneratedSpec.fast_double_post
  constructor <;> intro h <;> exact h

end SpecEquiv
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Impl.lean").write_text(
        """namespace Impl

def fast_double (n : Int) : Int :=
  2 * n

end Impl
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Proof.lean").write_text(
        """import Spec
import SpecEquiv
import Impl

theorem fast_double_correct (n : Int) (_h_pre : Spec.fast_double_pre n) :
    Spec.fast_double_post n (Impl.fast_double n) := by
  unfold Spec.fast_double_post Impl.fast_double
  rfl
""",
        encoding="utf-8",
    )

    # FFI build + differential PBT + benchmark against the Python-only `@oracle`
    assert cli_main(["ffi", str(proj), "--bench"]) == 0
    ffi_out = capsys.readouterr().out
    assert "Built native FFI library:" in ffi_out
    assert "[PASS] FFI binary PBT:" in ffi_out
    assert "[BENCH] fast_double:" in ffi_out

    # Full audit passes with zero `GeneratedOracle.lean` in TCB
    assert cli_main(["audit", str(proj), "--json"]) == 0
    audit_data = json.loads(capsys.readouterr().out)
    assert audit_data["passed"] is True
    by_name = {c["name"]: c for c in audit_data["checks"]}
    assert by_name["spec_locks"]["passed"] is True
    assert by_name["retranspile_determinism"]["passed"] is True
    assert by_name["spec_equiv_and_axioms"]["passed"] is True
    assert by_name["lake_comparator"]["passed"] is True
    tcb_paths = [entry["path"] for entry in audit_data["tcb"]["tcb_files"]]
    assert "lean/GeneratedOracle.lean" not in tcb_paths


def test_cli_extend_mode_locked_spec_props_and_lean_spec_python_impl(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """End-to-end `--spec-mode extend` (locked `Spec.lean` directly imported, extra target + `_prop`),
    `--spec lean --impl python`, and `--spec lean --impl lean --lock-impl`."""
    if shutil.which("lake") is None:
        pytest.skip("lake not available on PATH (run outside sandbox)")

    # --- Part A: `--spec python --impl lean --spec-mode extend` ---
    proj = tmp_path / "hybrid_extend"
    assert cli_main(["init", str(proj), "--spec", "python", "--impl", "lean", "--spec-mode", "extend"]) == 0
    (proj / "spec" / "spec.py").write_text(
        '''"""Weak executable Python check strengthened in locked `lean/Spec.lean`."""
from __future__ import annotations

from pyspec import ensures, requires, target


@target
@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, r: r >= 0, label="nonneg_result")
def find_even(n: int) -> int:
    ...
''',
        encoding="utf-8",
    )
    # User owns & locks `lean/Spec.lean`:
    # 1) strengthens `find_even_post` (`0 ≤ res ∧ res = 2 * n`)
    # 2) adds an extra Lean-only target `triple` (no `SpecEquiv` needed)
    # 3) adds a standalone property `find_even_unique_prop`
    (proj / "lean" / "Spec.lean").write_text(
        """namespace Spec

def find_even_pre (n : Int) : Prop :=
  0 ≤ n

def find_even_post (n res : Int) : Prop :=
  0 ≤ res ∧ res = 2 * n

def triple_post (n res : Int) : Prop :=
  res = 3 * n

def find_even_unique_prop (n r1 r2 : Int) : Prop :=
  find_even_post n r1 → find_even_post n r2 → r1 = r2

end Spec
""",
        encoding="utf-8",
    )
    capsys.readouterr()

    assert cli_main(["sync", str(proj)]) == 0
    sync_out = capsys.readouterr().out
    assert "spec_mode=extend" in sync_out
    assert "extended in locked lean/Spec.lean" in sync_out
    assert "Spec.find_even_unique_prop" in sync_out

    manifest = load_manifest(proj)
    assert manifest.is_extend is True
    assert manifest.has_user_locked_spec_lean is True
    assert manifest.needs_spec_equiv is True
    assert [t.name for t in manifest.targets] == ["find_even", "triple"]
    assert manifest.targets[0].lean_only is False
    assert manifest.targets[1].lean_only is True
    assert [p.name for p in manifest.props] == ["find_even_unique_prop"]
    assert "lean/Spec.lean" in load_locks(proj).files

    # Challenge directly imports locked `Spec` — ZERO `Spec.* := sorry` holes!
    chal_src = (proj / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    assert "import Spec\n" in chal_src
    assert "namespace Spec\n" not in chal_src

    cmp_cfg = json.loads((proj / "lean" / "comparator.json").read_text(encoding="utf-8"))
    assert cmp_cfg["definition_names"] == ["Impl.find_even", "Impl.triple"]
    assert cmp_cfg["theorem_names"] == [
        "SpecEquiv.find_even_pre_implies",
        "SpecEquiv.find_even_post_implies",
        "find_even_correct",
        "triple_correct",
        "find_even_unique_prop",
    ]

    (proj / "lean" / "SpecEquiv.lean").write_text(
        """import GeneratedSpec
import Spec

namespace SpecEquiv

theorem find_even_pre_implies (n : Int) :
    GeneratedSpec.find_even_pre n → Spec.find_even_pre n := by
  intro h
  unfold GeneratedSpec.find_even_pre at h
  unfold Spec.find_even_pre
  omega

theorem find_even_post_implies (n : Int) (res : Int) (_h_pre : GeneratedSpec.find_even_pre n) :
    Spec.find_even_post n res → GeneratedSpec.find_even_post n res := by
  intro h
  unfold Spec.find_even_post at h
  unfold GeneratedSpec.find_even_post
  omega

end SpecEquiv
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Impl.lean").write_text(
        """namespace Impl

def find_even (n : Int) : Int :=
  2 * n

def triple (n : Int) : Int :=
  3 * n

end Impl
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Proof.lean").write_text(
        """import Spec
import SpecEquiv
import Impl

theorem find_even_correct (n : Int) (h_pre : Spec.find_even_pre n) :
    Spec.find_even_post n (Impl.find_even n) := by
  unfold Spec.find_even_pre at h_pre
  unfold Spec.find_even_post Impl.find_even
  omega

theorem triple_correct (n : Int) :
    Spec.triple_post n (Impl.triple n) := by
  unfold Spec.triple_post Impl.triple
  rfl

theorem find_even_unique_prop (n : Int) (r1 : Int) (r2 : Int) :
    Spec.find_even_unique_prop n r1 r2 := by
  intro h1 h2
  unfold Spec.find_even_post at h1 h2
  omega
""",
        encoding="utf-8",
    )

    assert cli_main(["audit", str(proj), "--json"]) == 0
    audit_data = json.loads(capsys.readouterr().out)
    assert audit_data["passed"] is True
    by_name = {c["name"]: c for c in audit_data["checks"]}
    assert by_name["spec_equiv_and_axioms"]["passed"] is True
    assert by_name["lake_comparator"]["passed"] is True
    tcb_paths = [entry["path"] for entry in audit_data["tcb"]["tcb_files"]]
    assert "lean/Spec.lean" in tcb_paths
    assert "lean/Spec.lean" not in audit_data["tcb"]["untrusted_verified_files"]
    assert audit_data["tcb"]["spec_relations"] == [
        {"target": "find_even", "relation": "extended (locked Spec.lean): Spec → GeneratedSpec"},
        {"target": "triple", "relation": "Lean-only in locked Spec.lean"},
    ]

    # Anti-cheat: tampering with user-locked `lean/Spec.lean` is rejected immediately by `spec_locks`!
    good_spec = (proj / "lean" / "Spec.lean").read_text(encoding="utf-8")
    (proj / "lean" / "Spec.lean").write_text(
        good_spec.replace("0 ≤ n", "False"), encoding="utf-8"
    )
    assert cli_main(["audit", str(proj), "--json", "--skip-pbt"]) == 1
    tampered_data = json.loads(capsys.readouterr().out)
    assert {c["name"]: c for c in tampered_data["checks"]}["spec_locks"]["passed"] is False

    # --- Part B: `--spec lean --impl python` (executable Python + locked `lean/Spec.lean` + `_prop`) ---
    proj_py = tmp_path / "lean_spec_py_impl"
    assert cli_main(["init", str(proj_py), "--spec", "lean", "--impl", "python"]) == 0
    (proj_py / "spec" / "spec.py").write_text(
        '''"""Pure Python implementation verified solely against locked `lean/Spec.lean`."""
from __future__ import annotations

from pyspec import target


@target
def double_plus_one(n: int) -> int:
    return n + n + 1
''',
        encoding="utf-8",
    )
    (proj_py / "lean" / "Spec.lean").write_text(
        """namespace Spec

def double_plus_one_post (n res : Int) : Prop :=
  res = 2 * n + 1

def double_plus_one_odd_prop (n res : Int) : Prop :=
  double_plus_one_post n res → res % 2 = 1

end Spec
""",
        encoding="utf-8",
    )
    capsys.readouterr()

    assert cli_main(["sync", str(proj_py)]) == 0
    sync_py_out = capsys.readouterr().out
    assert "spec=lean, impl=python" in sync_py_out
    assert not (proj_py / "lean" / "Impl.lean").exists()
    assert not (proj_py / "lean" / "SpecEquiv.lean").exists()
    py_chal = (proj_py / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    assert "import Spec\n" in py_chal
    assert "import GeneratedSpec\n" in py_chal
    py_cmp = json.loads((proj_py / "lean" / "comparator.json").read_text(encoding="utf-8"))
    assert py_cmp["definition_names"] == []
    assert py_cmp["theorem_names"] == ["double_plus_one_correct", "double_plus_one_odd_prop"]

    (proj_py / "lean" / "Proof.lean").write_text(
        """import Spec
import GeneratedSpec

theorem double_plus_one_correct (n : Int) :
    Spec.double_plus_one_post n (GeneratedSpec.double_plus_one_spec n) := by
  unfold Spec.double_plus_one_post GeneratedSpec.double_plus_one_spec
  omega

theorem double_plus_one_odd_prop (n : Int) (res : Int) :
    Spec.double_plus_one_odd_prop n res := by
  intro h
  unfold Spec.double_plus_one_post at h
  omega
""",
        encoding="utf-8",
    )

    assert cli_main(["ffi", str(proj_py)]) == 0
    capsys.readouterr()
    assert cli_main(["audit", str(proj_py), "--json"]) == 0
    py_audit = json.loads(capsys.readouterr().out)
    assert py_audit["passed"] is True
    assert {c["name"]: c for c in py_audit["checks"]}["lake_comparator"]["passed"] is True
    assert "lean/Spec.lean" in [e["path"] for e in py_audit["tcb"]["tcb_files"]]
    assert py_audit["tcb"]["untrusted_verified_files"] == ["lean/Proof.lean"]

    # --- Part C: `--spec lean --impl lean --lock-impl` ---
    proj_lock = tmp_path / "lean_locked_impl"
    assert cli_main(["init", str(proj_lock), "--spec", "lean", "--impl", "lean", "--lock-impl"]) == 0
    capsys.readouterr()
    assert cli_main(["sync", str(proj_lock)]) == 0
    capsys.readouterr()
    lock_cmp = json.loads((proj_lock / "lean" / "comparator.json").read_text(encoding="utf-8"))
    assert lock_cmp["definition_names"] == []
    assert "lean/Impl.lean" in load_locks(proj_lock).files
    (proj_lock / "lean" / "Proof.lean").write_text(
        """import Spec
import Impl

theorem isqrt_correct (n : Nat) (_h_pre : Spec.isqrt_pre n) :
    Spec.isqrt_post n (Impl.isqrt n) := by
  unfold Spec.isqrt_post Impl.isqrt
  exact ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩
""",
        encoding="utf-8",
    )
    assert cli_main(["audit", str(proj_lock), "--json"]) == 0
    lock_audit = json.loads(capsys.readouterr().out)
    assert lock_audit["passed"] is True
    assert lock_audit["tcb"]["untrusted_verified_files"] == ["lean/Proof.lean"]
    assert "lean/Impl.lean" in [e["path"] for e in lock_audit["tcb"]["tcb_files"]]


def test_cli_lean_origin_adt_ffi_lifecycle(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Lean-origin project with custom `structure`/`inductive` ADTs compiles & audits via binary ADT FFI."""
    if shutil.which("lake") is None:
        pytest.skip("`lake` executable not found on PATH")

    proj = tmp_path / "lean_adt_proj"
    assert cli_main(["init", str(proj), "--spec", "lean", "--impl", "lean"]) == 0
    capsys.readouterr()

    (proj / "lean" / "Spec.lean").write_text(
        """namespace Spec

structure Query where
  items : Array Int
  bias : Int
  deriving Repr, DecidableEq

inductive Answer where
  | Found (total : Int)
  | Empty
  deriving Repr, BEq

def eval_query_pre (q : Query) : Prop :=
  0 ≤ q.bias

def eval_query_post (q : Query) (res : Answer) : Prop :=
  match res with
  | .Empty => q.items.isEmpty = true
  | .Found total => q.items.isEmpty = false ∧ total = q.items.foldl (· + ·) q.bias

end Spec
""",
        encoding="utf-8",
    )

    assert cli_main(["sync", str(proj)]) == 0
    capsys.readouterr()

    (proj / "lean" / "Impl.lean").write_text(
        """import Spec

namespace Impl

open Spec

def eval_query (q : Query) : Answer :=
  if q.items.isEmpty then .Empty
  else .Found (q.items.foldl (· + ·) q.bias)

end Impl
""",
        encoding="utf-8",
    )
    (proj / "lean" / "Proof.lean").write_text(
        """import Spec
import Impl

open Spec

theorem eval_query_correct (q : Query) (_h_pre : Spec.eval_query_pre q) :
    Spec.eval_query_post q (Impl.eval_query q) := by
  unfold Impl.eval_query Spec.eval_query_post
  cases h : q.items.isEmpty
  · simp
  · simp
""",
        encoding="utf-8",
    )

    assert cli_main(["ffi", str(proj)]) == 0
    capsys.readouterr()

    wrapper_path = proj / "dist" / "lean_adt_proj_ffi.py"
    assert wrapper_path.exists()
    spec_load = importlib.util.spec_from_file_location("_verleank_lean_adt_ffi", wrapper_path)
    assert spec_load is not None and spec_load.loader is not None
    ffi_mod = importlib.util.module_from_spec(spec_load)
    sys.modules["_verleank_lean_adt_ffi"] = ffi_mod
    spec_load.loader.exec_module(ffi_mod)

    assert ffi_mod.eval_query(ffi_mod.Query([], 5)) == ffi_mod.Empty()
    assert ffi_mod.eval_query(ffi_mod.Query([10, -3, 8], 5)) == ffi_mod.Found(20)

    # Lean-origin FFI does not check preconditions in Lean; it proves the weakened conditional theorem.
    ffi_exports_src = (proj / "lean" / "FFIExports.lean").read_text(encoding="utf-8")
    assert "dec_pre_eval_query" not in ffi_exports_src
    assert "FFI.Codec.encErr 3" not in ffi_exports_src
    assert "((Spec.eval_query_pre _verleank_arg_0) →" in ffi_exports_src

    assert cli_main(["audit", str(proj), "--json"]) == 0
    audit_data = json.loads(capsys.readouterr().out)
    assert audit_data["passed"] is True
    by_name = {c["name"]: c for c in audit_data["checks"]}
    assert by_name["spec_equiv_and_axioms"]["passed"] is True
    assert by_name["lake_comparator"]["passed"] is True
    assert by_name["ffi_binary_integrity"]["passed"] is True
    assert audit_data["tcb"]["ffi_preconditions"] == [
        {"target": "eval_query", "status": "caller's responsibility (assumed by the proof; not checked)"}
    ]


def test_spec_fingerprint_tracks_locked_contents_and_lock_set(tmp_path: Path) -> None:
    """The fingerprint is the human trust anchor: it must change when a locked file or the lock set changes."""
    (tmp_path / "spec.py").write_text("a\n", encoding="utf-8")
    (tmp_path / "Spec.lean").write_text("b\n", encoding="utf-8")
    locks = LockState(files={"spec.py": "x", "Spec.lean": "y"})
    base = spec_fingerprint(tmp_path, locks)
    assert base == spec_fingerprint(tmp_path, locks)
    # Recorded lock hashes are irrelevant (agent-writable); only current contents count.
    assert base == spec_fingerprint(tmp_path, LockState(files={"spec.py": "z", "Spec.lean": "w"}))
    (tmp_path / "spec.py").write_text("a2\n", encoding="utf-8")
    changed = spec_fingerprint(tmp_path, locks)
    assert changed != base
    assert spec_fingerprint(tmp_path, LockState(files={"Spec.lean": "y"})) != changed
    assert spec_fingerprint(tmp_path, LockState(files=dict(locks.files), rust_locked_decls={"T": "h"})) != changed
