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

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from verleank.cli import main as cli_main
from verleank.manifest import LockState, load_locks, load_manifest


def test_cli_sync_migrates_legacy_project_files(tmp_path: Path) -> None:
    proj = tmp_path / "existing_project"
    assert cli_main(["init", str(proj)]) == 0
    new_manifest = proj / "verleank.toml"
    old_manifest = new_manifest.rename(proj / "pyverean.toml")
    old_lock = proj / ".pyverean" / "locks.json"
    old_lock.parent.mkdir()
    old_state = LockState(ffi_impl_sha256="b" * 64)
    old_lock.write_text(old_state.to_json(), encoding="utf-8")

    impl = proj / "lean" / "Impl.lean"
    impl.write_text("-- pyverean:placeholder\n", encoding="utf-8")
    proof = proj / "lean" / "Proof.lean"
    proof.write_text("-- existing proof work\n", encoding="utf-8")
    pbt = proj / "pbt" / "test_spec_pbt.py"
    pbt.write_text(
        "# pyverean:autogen (remove this line to preserve manual edits on `pyverean sync`)\n",
        encoding="utf-8",
    )

    assert load_manifest(proj).name == proj.name
    assert load_locks(proj) == old_state
    assert cli_main(["init", str(proj)]) == 1
    assert cli_main(["sync", str(proj), "--no-compile"]) == 0

    new_lock = proj / ".verleank" / "locks.json"
    assert new_manifest.exists()
    assert old_manifest.exists()
    assert old_lock.read_text(encoding="utf-8") == old_state.to_json()
    new_state = load_locks(proj)
    assert new_state.ffi_impl_sha256 == old_state.ffi_impl_sha256
    assert "lean/GeneratedSpec.lean" in new_state.files
    assert impl.read_text(encoding="utf-8").startswith("-- verleank:placeholder")
    assert "VERLEANK_TEST_FFI" in pbt.read_text(encoding="utf-8")
    assert proof.read_text(encoding="utf-8") == "-- existing proof work\n"

    new_lock.unlink()
    with pytest.raises(FileNotFoundError, match=r"\.verleank/locks\.json"):
        load_locks(proj)


def test_cli_guide_and_python_mixed_spec_step0(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Test `guide`, `init`, `sync` (mixed `@target` + `@oracle` + `Prop` cause), `pbt`, `prompt`."""
    assert cli_main(["guide"]) == 0
    guide_out = capsys.readouterr().out
    assert "verleank Spec Writing Guide" in guide_out
    assert "@oracle" in guide_out

    proj = tmp_path / "mixed_demo"
    assert cli_main(["init", str(proj), "--from", "python"]) == 0
    capsys.readouterr()

    # `init` must NOT copy `SpecCore/`, `PyCompat/`, or `vendor/`; it uses Lake `[[require]] path = ...`
    assert not (proj / "lean" / "SpecCore").exists()
    assert not (proj / "lean" / "PyCompat").exists()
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
    return n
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
    assert "oracle:   naive_bound" in sync_out

    manifest = load_manifest(proj)
    assert manifest.origin == "python"
    assert manifest.mode_summary == "mixed (with oracle)"
    assert len(manifest.targets) == 1
    assert manifest.targets[0].oracle == "naive_bound"
    assert manifest.targets[0].pbt_relation == "contract_and_status"
    assert (proj / "lean" / "GeneratedSpec.lean").exists()
    assert not (proj / "lean" / "GeneratedTypes.lean").exists()
    assert (proj / "lean" / "GeneratedOracle.lean").exists()
    gen_spec_src = (proj / "lean" / "GeneratedSpec.lean").read_text(encoding="utf-8")
    gen_oracle_src = (proj / "lean" / "GeneratedOracle.lean").read_text(encoding="utf-8")
    spec_stub_src = (proj / "lean" / "Spec.lean").read_text(encoding="utf-8")
    assert "naive_bound" not in gen_spec_src
    assert "naive_bound_spec" in gen_oracle_src
    assert "import GeneratedSpec" in gen_oracle_src
    assert "import GeneratedSpec" not in spec_stub_src
    assert (proj / "lean" / "Challenge.lean").exists()
    assert (proj / "lean" / "SpecEquiv.lean").exists()
    pbt_src = (proj / "pbt" / "test_spec_pbt.py").read_text(encoding="utf-8")
    assert "@given(" in pbt_src
    assert "_status_tag" in pbt_src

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
    assert cli_main(["init", str(proj), "--from", "python"]) == 0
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
    assert "import PyCompat" not in types_src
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
    assert cli_main(["init", str(proj), "--from", "python"]) == 0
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
    assert "ground-truth spec compiled cleanly" in sync_out
    py_generated = (proj / "lean" / "GeneratedSpec.lean").read_text(encoding="utf-8")

    assert cli_main(["sync", str(proj), "--transpiler", "native"]) == 0
    native_sync_out = capsys.readouterr().out
    assert "transpiler: native" in native_sync_out
    assert (proj / "lean" / "GeneratedSpec.lean").read_text(encoding="utf-8") == py_generated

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

    # 5b. Autogenerated Python & Lean sandboxes run cleanly and expose Impl / spec / FFI
    assert (proj / "sandbox.py").exists()
    assert (proj / "lean" / "Sandbox.lean").exists()
    py_sb = subprocess.run(
        [sys.executable, str(proj / "sandbox.py")],
        capture_output=True,
        text=True,
        check=False,
    )
    assert py_sb.returncode == 0, py_sb.stderr
    assert "[python] tri_sum(3) = 3" in py_sb.stdout
    assert "[ffi]    ffi_tri_sum(3) = 3" in py_sb.stdout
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
    assert audit_data["tcb"]["speccore_symbols_in_tcb"] == []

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

    # (d) Modify Impl.lean after `verleank ffi` -> stale `.so` detected by audit!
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
    assert cli_main(["init", str(proj), "--from", "lean"]) == 0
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

    # Full audit passes (including `bwrap` `lake comparator` + TCB footprint)
    assert cli_main(["audit", str(proj)]) == 0
    audit_text = capsys.readouterr().out
    assert "— PASS ===" in audit_text
    assert "TCB Footprint" in audit_text
    assert "lean/Spec.lean" in audit_text
    assert "SpecCore predicates used in TCB: none" in audit_text
