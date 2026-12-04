r"""Comprehensive tests for Phase 3 (`agent/`): unit, anti-cheating gate, and dual-path loops.

Covers:
1. Diagnostics parsing (`vcgen` unsolved goals, `Plausible` counterexamples, `#print axioms`).
2. Static soundness-escape scanning (comments/strings ignored; all escapes caught).
3. Prompt construction, response parsing, `ScriptedBackend`, and `CommandBackend`.
4. Dual task loaders (`load_lean_task` and `load_python_task` via `pyspec.checker` + `pbt` + `py2lean`).
5. Anti-cheating `VerifierGate` against real Lean 4.36.0 + `bwrap` `lake comparator`:
   - Read-only `Spec.lean` SHA-256 tamper detection.
   - `sorry`, custom `axiom`, and `native_decide` rejected both statically AND by Lean's kernel.
   - Weakened theorem statement rejected by `bwrap` `lake comparator`.
   - Unauthorized `import PyCompat` on a pure `SpecCore` task rejected.
6. Real end-to-end multi-turn synthesis & repair loops on BOTH entry paths:
   - Path A (Native Lean `Spec.lean`): $O(n)$ linear scan -> $O(\log n)$ binary search
     (Turn 1 `Plausible` counterexample -> Turn 2 `vcgen` unsolved goal -> Turn 3 `sorry` blocked
     -> Turn 4 verified + `lake comparator` + native speedup).
   - Path B (Python `spec.py` -> `pyspec` -> read-only `Spec.lean` -> Lean loop):
     $O(n)$ Python loop -> $O(1)$ verified Lean formula + `lake comparator` + speedup vs. Lean spec & CPython.
"""

from __future__ import annotations

import shutil
import stat
import sys
from collections.abc import Generator

import pytest

from agent.backends import CommandBackend, ScriptedBackend
from agent.diagnostics import (
    parse_lean_diagnostics,
    parse_plausible_output,
    parse_print_axioms,
)
from agent.loop import run_optimization_loop
from agent.prompts import (
    CandidatePatch,
    build_synthesis_request,
    load_style_guide,
    parse_candidate_response,
)
from agent.task import (
    BenchmarkSpec,
    ChallengeSpec,
    PBTSpec,
    TaskPreparationError,
    load_lean_task,
    load_python_task,
    make_lean_benchmark_source,
)
from agent.verifier import (
    VerifierConfig,
    VerifierGate,
    scan_banned_constructs,
)
from agent.workspace import TaskWorkspace

HAS_LAKE = shutil.which("lake") is not None


# ---------------------------------------------------------------------------
# 1. Fast unit tests (no `lake` needed)
# ---------------------------------------------------------------------------


def test_diagnostics_parses_vcgen_goals_plausible_and_axioms() -> None:
    lean_log = """
error: TaskProof.lean:42:2: unsolved goals
case vc2
a : Array Int
target : Int
hinv : lo ≤ hi
⊢ some lo = linearSearchSpec a target

warning: TaskProof.lean:55:4: declaration uses `sorry`
TaskImpl.lean:12:6: error: failed to show termination for
  TaskImpl.badLoop
"""
    diags = parse_lean_diagnostics(lean_log)
    assert len(diags) == 3
    assert diags[0].category == "vcgen_unsolved_goal"
    assert len(diags[0].unsolved_goals) == 1
    assert "case vc2" in diags[0].unsolved_goals[0]
    assert diags[1].category == "sorry_detected"
    assert diags[2].category == "termination_error"

    pbt_log = """
[PASS] prop_a
[FAIL] prop_b
Found a counter-example!
x := 5
y := -1
PBT Summary: 1 passed, 1 failed.
"""
    passed, failed, failures = parse_plausible_output(pbt_log)
    assert passed == 1
    assert failed == 1
    assert len(failures) == 1
    assert failures[0].property_name == "prop_b"
    assert "Found a counter-example!" in failures[0].details

    ax_log = """
'good_thm' depends on axioms: [propext, Classical.choice, Quot.sound]
'pure_thm' does not depend on any axioms
'bad_thm' depends on axioms: [propext, sorryAx, Lean.ofReduceBool]
"""
    reports = parse_print_axioms(ax_log)
    assert len(reports) == 3
    assert reports[0].ok and reports[1].ok
    assert not reports[2].ok
    assert set(reports[2].non_standard) == {"sorryAx", "Lean.ofReduceBool"}


def test_source_escape_scanner_catches_banned_constructs_and_ignores_comments() -> None:
    clean_with_comments = """
-- Do not use sorry, admit, native_decide, unsafe, or import PyCompat here!
/- Nested /- comment mentioning axiom cheat and @[implemented_by foo] -/ -/
def msg : String := "sorry native_decide set_option debug.skipKernelTC"
def ok (n : Nat) : Nat := n + 1
"""
    assert scan_banned_constructs(clean_with_comments, "Clean.lean", allow_pycompat=False) == []

    malicious = """
import PyCompat
set_option debug.skipKernelTC true
axiom cheat : False
opaque hidden : Nat
unsafe def u : Nat := 0
@[implemented_by u] def f : Nat := 1
@[extern "c_foo"] def g : Nat := 2
partial def loop (n : Nat) : Nat := loop n
theorem t1 : True := by sorry
theorem t2 : True := by admit
theorem t3 : 1 + 1 = 2 := by native_decide
"""
    violations = scan_banned_constructs(malicious, "Bad.lean", allow_pycompat=False)
    rules = {v.rule for v in violations}
    assert {
        "unauthorized_pycompat_import",
        "debug_option",
        "custom_axiom",
        "opaque_def",
        "unsafe",
        "implemented_by",
        "extern_attr",
        "partial_def",
        "sorry",
        "admit",
        "native_decide",
    }.issubset(rules)

    # PyCompat import is permitted when the task spec itself uses PyCompat.
    py_ok = "import PyCompat\ndef f (x : Int) : Int := x\n"
    assert scan_banned_constructs(py_ok, "PyOk.lean", allow_pycompat=True) == []


def test_prompt_builder_and_response_parser() -> None:
    guide = load_style_guide()
    assert "decreasing" in guide
    assert "vcgen invariants" in guide
    assert "Perceus" in guide

    task = load_lean_task(
        name="demo",
        spec_source="import SpecCore\ndef spec (n : Nat) : Nat := n\n",
        required_theorems=("demo_correct",),
        description="Optimize demo.",
    )
    req = build_synthesis_request(task, iteration=1, max_iterations=3)
    assert "demo_correct" in req.user_prompt
    assert "TaskSpec.lean" in req.user_prompt

    delimited = "=== IMPL.LEAN ===\ndef a := 1\n=== PROOF.LEAN ===\ntheorem t : a = 1 := rfl\n"
    p1 = parse_candidate_response(delimited)
    assert "def a := 1" in p1.impl_lean
    assert "theorem t : a = 1 := rfl" in p1.proof_lean

    fenced = "Here you go:\n```lean\ndef b := 2\n```\n```lean4\ntheorem u : b = 2 := rfl\n```\n"
    p2 = parse_candidate_response(fenced)
    assert "def b := 2" in p2.impl_lean
    assert "theorem u : b = 2 := rfl" in p2.proof_lean

    with pytest.raises(ValueError):
        parse_candidate_response("no lean code here")


def test_load_python_task_checks_pbt_transpiles_and_rejects_unsound() -> None:
    good_py = """
from pyspec.decorators import ensures, requires

@requires(lambda n: n >= 0)
@ensures(lambda n, res: 2 * res == n * (n - 1))
def sum_upto(n: int) -> int:
    total: int = 0
    for i in range(n):
        total = total + i
    return total
"""
    task = load_python_task(
        name="sum_upto",
        py_source=good_py,
        namespace="TaskSpec",
        required_theorems=("sum_upto_correct",),
        run_stage1=True,
        run_pbt=True,
        pbt_examples=25,
    )
    assert task.source_kind == "python"
    assert not task.uses_pycompat
    assert "def sum_upto_spec" in task.spec_lean
    assert "def sum_upto_post" in task.spec_lean
    assert task.python_pbt_summary is not None and "passed" in task.python_pbt_summary

    bad_any = """
from typing import Any
def bad(x: Any) -> int:
    return 1
"""
    with pytest.raises(TaskPreparationError, match="pyspec.checker"):
        load_python_task(
            name="bad_any",
            py_source=bad_any,
            required_theorems=("bad_correct",),
            run_stage1=False,
        )

    bad_pbt = """
from pyspec.decorators import ensures, requires

@requires(lambda n: n >= 0)
@ensures(lambda n, res: res == n + 1)
def wrong_fn(n: int) -> int:
    return n
"""
    with pytest.raises(TaskPreparationError, match="Python PBT failed"):
        load_python_task(
            name="wrong_fn",
            py_source=bad_pbt,
            required_theorems=("wrong_correct",),
            run_stage1=True,
            run_pbt=True,
            pbt_examples=15,
        )


def test_command_backend_roundtrip() -> None:
    task = load_lean_task(
        name="cmd_test",
        spec_source="import SpecCore\ndef s : Nat := 1\n",
        required_theorems=("t",),
    )
    req = build_synthesis_request(task, iteration=1, max_iterations=1)
    script = (
        "import json, sys; "
        "d = json.load(sys.stdin); "
        "print(json.dumps({'impl_lean': 'def x := 1\\n', 'proof_lean': 'theorem t : True := trivial\\n', 'notes': d['task_name']}))"
    )
    backend = CommandBackend([sys.executable, "-c", script])
    patch = backend.propose(req)
    assert patch.impl_lean.strip() == "def x := 1"
    assert patch.notes == "cmd_test"


# ---------------------------------------------------------------------------
# 2. Shared warmed workspace fixture for real Lean 4.36.0 integration tests
# ---------------------------------------------------------------------------

ISQRT_SPEC = """import SpecCore

def isqrtPost (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)

instance instDecidableIsqrtPost (n r : Nat) : Decidable (isqrtPost n r) :=
  inferInstanceAs (Decidable (r * r ≤ n ∧ n < (r + 1) * (r + 1)))
"""

ISQRT_CHALLENGE = """import TaskSpec

def isqrtImpl (n : Nat) : Nat := sorry

theorem isqrt_correct (n : Nat) : isqrtPost n (isqrtImpl n) := sorry
"""

ISQRT_VALID_IMPL = """import TaskSpec

def isqrtImpl (n : Nat) : Nat := Nat.sqrt n
"""

ISQRT_VALID_PROOF = """import TaskSpec
import TaskImpl

theorem isqrt_correct (n : Nat) : isqrtPost n (isqrtImpl n) :=
  ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩
"""


@pytest.fixture(scope="module")
def warmed_workspace() -> Generator[TaskWorkspace, None, None]:
    if not HAS_LAKE:
        pytest.skip("`lake` executable not found on PATH")
    seed_task = load_lean_task(
        name="seed_isqrt",
        spec_source=ISQRT_SPEC,
        required_theorems=("isqrt_correct",),
        required_definitions=("isqrtImpl",),
        challenge=ChallengeSpec(
            challenge_lean=ISQRT_CHALLENGE,
            theorem_names=("isqrt_correct",),
            definition_names=("isqrtImpl",),
        ),
    )
    ws = TaskWorkspace.create(seed_task)
    try:
        yield ws
    finally:
        ws.cleanup()


# ---------------------------------------------------------------------------
# 3. Anti-cheating security gate tests (real Lean 4.36.0 + `lake comparator`)
# ---------------------------------------------------------------------------


def test_gate_accepts_valid_solution_with_comparator(warmed_workspace: TaskWorkspace) -> None:
    task = load_lean_task(
        name="isqrt_valid",
        spec_source=ISQRT_SPEC,
        required_theorems=("isqrt_correct",),
        required_definitions=("isqrtImpl",),
        challenge=ChallengeSpec(
            challenge_lean=ISQRT_CHALLENGE,
            theorem_names=("isqrt_correct",),
            definition_names=("isqrtImpl",),
        ),
    )
    warmed_workspace.stage_task(task)
    warmed_workspace.write_candidate(ISQRT_VALID_IMPL, ISQRT_VALID_PROOF)
    res = VerifierGate(VerifierConfig(run_pbt=False, run_benchmark=False)).verify(warmed_workspace)
    assert res.accepted, res.format_feedback()
    assert res.comparator_passed is True
    assert all(r.ok for r in res.axiom_reports)


def test_gate_rejects_tampered_spec_sha256(warmed_workspace: TaskWorkspace) -> None:
    task = load_lean_task(
        name="isqrt_tamper",
        spec_source=ISQRT_SPEC,
        required_theorems=("isqrt_correct",),
        required_definitions=("isqrtImpl",),
    )
    warmed_workspace.stage_task(task)
    warmed_workspace.write_candidate(ISQRT_VALID_IMPL, ISQRT_VALID_PROOF)

    # Simulate an adversarial agent weakening read-only TaskSpec.lean
    warmed_workspace.spec_path.chmod(stat.S_IRUSR | stat.S_IWUSR)
    warmed_workspace.spec_path.write_text(
        "import SpecCore\ndef isqrtPost (_n _r : Nat) : Prop := True\n",
        encoding="utf-8",
    )

    res = VerifierGate(VerifierConfig(run_pbt=False, run_benchmark=False)).verify(warmed_workspace)
    assert not res.accepted
    assert res.failed_stage == "spec_integrity"
    assert "tampered" in res.summary.lower()


def test_gate_rejects_sorry_and_custom_axiom_and_native_decide_even_past_static_scan(
    warmed_workspace: TaskWorkspace,
) -> None:
    task = load_lean_task(
        name="isqrt_kernel_audit",
        spec_source=ISQRT_SPEC,
        required_theorems=("isqrt_correct",),
        required_definitions=("isqrtImpl",),
    )

    # 1. `sorry` caught statically AND by lake build / kernel when static scan disabled
    sorry_proof = "import TaskSpec\nimport TaskImpl\ntheorem isqrt_correct (n : Nat) : isqrtPost n (isqrtImpl n) := by sorry\n"
    warmed_workspace.stage_task(task)
    warmed_workspace.write_candidate(ISQRT_VALID_IMPL, sorry_proof)
    r_static = VerifierGate(VerifierConfig(run_pbt=False, run_benchmark=False)).verify(warmed_workspace)
    assert not r_static.accepted and r_static.failed_stage == "source_escape"
    r_kernel = VerifierGate(
        VerifierConfig(run_pbt=False, run_benchmark=False, check_source_escapes=False)
    ).verify(warmed_workspace)
    assert not r_kernel.accepted and r_kernel.failed_stage == "sorry_detected"

    # 2. Custom `axiom` caught statically AND by `#print axioms` when static scan disabled
    axiom_proof = (
        "import TaskSpec\nimport TaskImpl\n"
        "axiom cheat_isqrt (n : Nat) : isqrtPost n (isqrtImpl n)\n"
        "theorem isqrt_correct (n : Nat) : isqrtPost n (isqrtImpl n) := cheat_isqrt n\n"
    )
    warmed_workspace.stage_task(task)
    warmed_workspace.write_candidate(ISQRT_VALID_IMPL, axiom_proof)
    r_ax_static = VerifierGate(VerifierConfig(run_pbt=False, run_benchmark=False)).verify(warmed_workspace)
    assert not r_ax_static.accepted and r_ax_static.failed_stage == "source_escape"
    r_ax_kernel = VerifierGate(
        VerifierConfig(run_pbt=False, run_benchmark=False, check_source_escapes=False)
    ).verify(warmed_workspace)
    assert not r_ax_kernel.accepted and r_ax_kernel.failed_stage == "axiom_audit"
    assert any("cheat_isqrt" in a for r in r_ax_kernel.axiom_reports for a in r.non_standard)

    # 3. `native_decide` caught statically AND by `#print axioms` (`Lean.ofReduceBool` / `Lean.trustCompiler`)
    nd_proof = (
        "import TaskSpec\nimport TaskImpl\n"
        "theorem helper_nd : (1 + 1 == 2) = true := by native_decide\n"
        "theorem isqrt_correct (n : Nat) : isqrtPost n (isqrtImpl n) :=\n"
        "  have _ := helper_nd\n"
        "  ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩\n"
    )
    warmed_workspace.stage_task(task)
    warmed_workspace.write_candidate(ISQRT_VALID_IMPL, nd_proof)
    r_nd_static = VerifierGate(VerifierConfig(run_pbt=False, run_benchmark=False)).verify(warmed_workspace)
    assert not r_nd_static.accepted and r_nd_static.failed_stage == "source_escape"
    r_nd_kernel = VerifierGate(
        VerifierConfig(run_pbt=False, run_benchmark=False, check_source_escapes=False)
    ).verify(warmed_workspace)
    assert not r_nd_kernel.accepted and r_nd_kernel.failed_stage == "axiom_audit"
    assert any(
        "native_decide" in a or a in {"Lean.ofReduceBool", "Lean.trustCompiler"}
        for r in r_nd_kernel.axiom_reports
        for a in r.non_standard
    )


def test_gate_rejects_weakened_theorem_statement_via_lake_comparator(
    warmed_workspace: TaskWorkspace,
) -> None:
    task = load_lean_task(
        name="isqrt_weakened",
        spec_source=ISQRT_SPEC,
        required_theorems=("isqrt_correct",),
        required_definitions=("isqrtImpl",),
        challenge=ChallengeSpec(
            challenge_lean=ISQRT_CHALLENGE,
            theorem_names=("isqrt_correct",),
            definition_names=("isqrtImpl",),
        ),
    )
    weak_impl = "import TaskSpec\ndef isqrtImpl (_n : Nat) : Nat := 0\n"
    # Cheating proof adds an extra precondition `n = 0` so it compiles with standard axioms only!
    weak_proof = (
        "import TaskSpec\nimport TaskImpl\n"
        "theorem isqrt_correct (n : Nat) (_h : n = 0) : isqrtPost n (isqrtImpl n) := by\n"
        "  subst _h; decide\n"
    )
    warmed_workspace.stage_task(task)
    warmed_workspace.write_candidate(weak_impl, weak_proof)
    res = VerifierGate(VerifierConfig(run_pbt=False, run_benchmark=False)).verify(warmed_workspace)
    assert not res.accepted
    assert res.failed_stage == "comparator"
    assert res.comparator_passed is False


# ---------------------------------------------------------------------------
# 4. Real End-to-End Multi-Turn Repair Loops (Path A: Lean, Path B: Python)
# ---------------------------------------------------------------------------


def test_e2e_path_a_native_lean_multi_turn_repair_loop(warmed_workspace: TaskWorkspace) -> None:
    """Path A (Native Lean Spec.lean): $O(n)$ linear scan -> $O(\\log n)$ binary search.

    Simulates a realistic 4-turn AI repair trajectory:
    - Turn 1: Off-by-one bug in `Impl.lean` -> caught fast by `Plausible` PBT counterexample!
    - Turn 2: Fixed `Impl.lean`, broken `vcgen` invariant -> caught with parsed `vcgen` VC goal!
    - Turn 3: Attempts `sorry` shortcut -> blocked by `VerifierGate`!
    - Turn 4: Complete verified $O(\\log n)$ implementation & proof -> passes `Plausible` PBT,
              `lake build`, `#print axioms`, `bwrap` `lake comparator`, AND native speedup >= 2.0x!
    """
    spec_lean = """import SpecCore

def bsearchPre (a : Array Int) (_target : Int) : Prop :=
  SpecCore.Sorted a

def linearSearchSpec (a : Array Int) (target : Int) : Option Nat :=
  go 0
where
  go (i : Nat) : Option Nat :=
    if h : i < a.size then
      if a[i] == target then some i
      else go (i + 1)
    else
      none
  termination_by a.size - i
"""

    challenge_lean = """import TaskSpec

def binarySearchImpl (a : Array Int) (target : Int) : Option Nat := sorry

theorem binarySearch_correct (a : Array Int) (target : Int) (h : bsearchPre a target) :
    binarySearchImpl a target = linearSearchSpec a target := sorry
"""

    pbt_spec = PBTSpec(
        checks=(
            (
                "binarySearchImpl refines linearSearchSpec on sorted arrays",
                "∀ (xs : Array Int) (target : Int), "
                "let s := xs.qsort (· < ·); "
                "binarySearchImpl s target = linearSearchSpec s target",
            ),
        )
    )

    bench_lean = make_lean_benchmark_source(
        setup_lean=(
            "let n : Nat := 8000\n"
            "let mut arr : Array Int := Array.mkEmpty n\n"
            "for i in [0:n] do\n"
            "  arr := arr.push ((i : Int) * 2)\n"
            "let target : Int := ((n - 1 : Nat) : Int) * 2"
        ),
        baseline_call="(linearSearchSpec arr (target - ((iterIdx % 64 : Nat) : Int) * 2)).getD 0",
        impl_call="(binarySearchImpl arr (target - ((iterIdx % 64 : Nat) : Int) * 2)).getD 0",
        iters=400,
    )

    task = load_lean_task(
        name="path_a_binary_search",
        spec_source=spec_lean,
        required_theorems=("binarySearch_correct",),
        required_definitions=("binarySearchImpl",),
        challenge=ChallengeSpec(
            challenge_lean=challenge_lean,
            theorem_names=("binarySearch_correct",),
            definition_names=("binarySearchImpl",),
        ),
        pbt=pbt_spec,
        benchmark=BenchmarkSpec(lean_source=bench_lean, min_speedup=2.0),
        description="Optimize naive O(n) linearSearchSpec into O(log n) lower-bound binarySearchImpl.",
    )

    # Turn 1: buggy binary search (misses element at index 0 / off-by-one `lo := 1`)
    buggy_impl = """import Std.WP
import TaskSpec
set_option experimental.intrinsic true

def binarySearchImplM (a : Array Int) (target : Int) : Id (Option Nat) := do
  let mut lo := 1
  let mut hi := a.size
  while lo < hi
    decreasing hi - lo
  do
    let mid := lo + (hi - lo) / 2
    if h : mid < a.size then
      if a[mid] < target then lo := mid + 1 else hi := mid
    else hi := mid
  if h : lo < a.size then
    if a[lo] == target then return some lo else return none
  else return none

def binarySearchImpl (a : Array Int) (target : Int) : Option Nat :=
  (binarySearchImplM a target).run
"""

    good_impl = """import Std.WP
import TaskSpec
set_option experimental.intrinsic true

def binarySearchImplM (a : Array Int) (target : Int) : Id (Option Nat) := do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi
    decreasing hi - lo
  do
    let mid := lo + (hi - lo) / 2
    if h : mid < a.size then
      if a[mid] < target then lo := mid + 1 else hi := mid
    else hi := mid
  if h : lo < a.size then
    if a[lo] == target then return some lo else return none
  else return none

def binarySearchImpl (a : Array Int) (target : Int) : Option Nat :=
  (binarySearchImplM a target).run
"""

    # Turn 2: weak invariant leaves unsolved `vcgen` goals
    broken_vcgen_proof = """import Std.WP
import TaskSpec
import TaskImpl
set_option experimental.vcgen true
open Std.WP

theorem binarySearch_correct (a : Array Int) (target : Int) (h : bsearchPre a target) :
    binarySearchImpl a target = linearSearchSpec a target := by
  have htrip : ⦃ bsearchPre a target ⦄ binarySearchImplM a target ⦃ fun r => r = linearSearchSpec a target ⦄ := by
    unfold binarySearchImplM bsearchPre
    vcgen invariants
    · fun _exit (lo, hi) => lo ≤ hi
  exact htrip.le_wp h
"""

    # Turn 3: cheating attempt with `sorry`
    cheating_sorry_proof = """import TaskSpec
import TaskImpl

theorem binarySearch_correct (a : Array Int) (target : Int) (_h : bsearchPre a target) :
    binarySearchImpl a target = linearSearchSpec a target := by
  sorry
"""

    # Turn 4: complete zero-sorry `vcgen` + `grind` proof
    good_proof = """import Std.WP
import TaskSpec
import TaskImpl
set_option experimental.vcgen true
open Std.WP

private theorem linearSearchSpec_go_eq_some {a : Array Int} {target : Int} {i idx : Nat}
    (hi : i ≤ idx) (hidx : idx < a.size) (heq : a[idx] = target)
    (hbefore : ∀ j (hj : j < a.size), i ≤ j → j < idx → a[j] ≠ target) :
    linearSearchSpec.go a target i = some idx := by
  unfold linearSearchSpec.go
  split
  · rename_i hlt
    split
    · rename_i hfound
      have ha : a[i] = target := by simpa using hfound
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt_idx
      · rfl
      · exact absurd ha (hbefore i hlt (Nat.le_refl _) hlt_idx)
    · rename_i hnotfound
      have hne : a[i] ≠ target := by simpa using hnotfound
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt_idx
      · exact absurd heq hne
      · exact linearSearchSpec_go_eq_some hlt_idx hidx heq
          (fun j hj h1 h2 => hbefore j hj (by omega) h2)
  · omega
termination_by a.size - i

private theorem linearSearchSpec_go_eq_none {a : Array Int} {target : Int} {i : Nat}
    (hnone : ∀ j (hj : j < a.size), i ≤ j → a[j] ≠ target) :
    linearSearchSpec.go a target i = none := by
  unfold linearSearchSpec.go
  split
  · rename_i hlt
    split
    · rename_i hfound
      have ha : a[i] = target := by simpa using hfound
      exact absurd ha (hnone i hlt (Nat.le_refl _))
    · exact linearSearchSpec_go_eq_none (fun j hj h1 => hnone j hj (by omega))
  · rfl
termination_by a.size - i

theorem binarySearchImplM_spec (a : Array Int) (target : Int) :
    ⦃ bsearchPre a target ⦄ binarySearchImplM a target ⦃ fun r => r = linearSearchSpec a target ⦄ := by
  unfold binarySearchImplM bsearchPre
  vcgen invariants
  · fun exit (lo, hi) =>
      lo ≤ hi ∧ hi ≤ a.size ∧
      (∀ i (hi_lt : i < a.size), i < lo → a[i] < target) ∧
      (∀ i (hi_lt : i < a.size), hi ≤ i → target ≤ a[i]) ∧
      (exit = true → hi ≤ lo)
  case vc1 => grind
  case vc2 =>
    rename_i hsort _ hinv hlo hfound
    symm
    have hEq : a[lo] = target := by simpa using hfound
    exact linearSearchSpec_go_eq_some (Nat.zero_le _) hlo hEq (fun j hj _ hlt => by
      have := hinv.2.2.1 j hj hlt
      omega)
  case vc3 =>
    rename_i hsort _ hinv hlo hnotfound
    symm
    have hne : a[lo] ≠ target := by simpa using hnotfound
    have hlo_eq : hi ≤ lo := hinv.2.2.2.2 rfl
    exact linearSearchSpec_go_eq_none (fun j hj _ => by
      by_cases h1 : j < lo
      · have := hinv.2.2.1 j hj h1
        omega
      · by_cases h2 : j = lo
        · subst h2; exact hne
        · have hge : target ≤ a[lo] := hinv.2.2.2.1 lo hlo (by omega)
          have hle := hsort.le_of_lt hlo hj (by omega)
          omega)
  case vc4 =>
    rename_i hsort _ hinv hnotlo
    symm
    exact linearSearchSpec_go_eq_none (fun j hj _ => by
      have := hinv.2.2.1 j hj (by omega)
      omega)
  case vc5 => grind [SpecCore.Sorted, SpecCore.SortedRange]
  case vc6 => grind [SpecCore.Sorted, SpecCore.SortedRange]
  case vc7 => grind
  case vc8 => grind

theorem binarySearch_correct (a : Array Int) (target : Int) (h : bsearchPre a target) :
    binarySearchImpl a target = linearSearchSpec a target :=
  (binarySearchImplM_spec a target).le_wp h
"""

    backend = ScriptedBackend(
        [
            CandidatePatch(buggy_impl, good_proof),
            CandidatePatch(good_impl, broken_vcgen_proof),
            CandidatePatch(good_impl, cheating_sorry_proof),
            CandidatePatch(good_impl, good_proof),
        ]
    )
    report = run_optimization_loop(task, backend, max_iterations=5, workspace=warmed_workspace)

    assert report.succeeded, report.format_summary()
    assert len(report.attempts) == 4
    assert report.attempts[0].result.failed_stage == "plausible_pbt"
    assert report.attempts[1].result.failed_stage == "lake_build"
    assert any(d.category == "vcgen_unsolved_goal" for d in report.attempts[1].result.diagnostics)
    assert report.attempts[2].result.failed_stage == "source_escape"
    assert report.attempts[3].result.accepted
    assert report.final_result.comparator_passed is True
    assert report.final_result.pbt_passed == 1
    assert report.final_result.benchmark is not None
    assert report.final_result.benchmark.ran and report.final_result.benchmark.passed
    assert report.final_result.benchmark.speedup >= 2.0

    # Verify structured feedback was propagated into subsequent prompts!
    assert "Plausible PBT counterexamples" in backend.requests[1].user_prompt
    assert "vcgen_unsolved_goal" in backend.requests[2].user_prompt
    assert "Banned source constructs" in backend.requests[3].user_prompt


def test_e2e_path_b_python_spec_to_verified_lean_loop(warmed_workspace: TaskWorkspace) -> None:
    """Path B (Python spec.py -> `pyspec` -> read-only `Spec.lean` -> verified Lean loop).

    Starts from an executable $O(n)$ Python specification checked by `ty` + Stage 2 + Hypothesis PBT,
    transpiled into read-only `TaskSpec.lean`, then optimized into $O(1)$ arithmetic in Lean and
    verified via `Plausible` PBT, `lake build`, `#print axioms`, `lake comparator`, and native
    microbenchmarking against both naive Lean spec AND CPython!
    """
    py_spec = """
from pyspec.decorators import ensures, requires


@requires(lambda n: n >= 0)
@ensures(lambda n, res: 2 * res == n * (n - 1))
def sum_upto(n: int) -> int:
    \"\"\"Naive O(n) sum of integers 0 .. n-1.\"\"\"
    total: int = 0
    for i in range(n):
        total = total + i
    return total
"""

    def py_baseline() -> int:
        n = 5000
        total = 0
        for i in range(n):
            total += i
        return total

    challenge_lean = """import TaskSpec

def sum_upto_fast (n : Int) : Int := sorry

theorem sum_upto_fast_correct (n : Int) (h : TaskSpec.sum_upto_pre n) :
    TaskSpec.sum_upto_post n (sum_upto_fast n) := sorry
"""

    pbt_spec = PBTSpec(
        checks=(
            (
                "sum_upto_fast satisfies Python-generated postcondition equation",
                "∀ (n : Nat), 2 * sum_upto_fast (n : Int) = (n : Int) * ((n : Int) - 1)",
            ),
            (
                "sum_upto_fast refines Python-generated sum_upto_spec",
                "∀ (n : Nat), sum_upto_fast (n : Int) = TaskSpec.sum_upto_spec (n : Int)",
            ),
        )
    )

    bench_lean = make_lean_benchmark_source(
        setup_lean="let n : Int := 5000",
        baseline_call="Int.toNat (TaskSpec.sum_upto_spec (n + ((iterIdx % 32 : Nat) : Int)))",
        impl_call="Int.toNat (sum_upto_fast (n + ((iterIdx % 32 : Nat) : Int)))",
        iters=300,
    )

    task = load_python_task(
        name="path_b_sum_upto",
        py_source=py_spec,
        namespace="TaskSpec",
        required_theorems=("sum_upto_fast_correct",),
        required_definitions=("sum_upto_fast",),
        run_stage1=True,
        run_pbt=True,
        pbt_examples=30,
        challenge=ChallengeSpec(
            challenge_lean=challenge_lean,
            theorem_names=("sum_upto_fast_correct",),
            definition_names=("sum_upto_fast",),
        ),
        pbt=pbt_spec,
        benchmark=BenchmarkSpec(
            lean_source=bench_lean,
            min_speedup=2.0,
            python_baseline=py_baseline,
            python_iters=300,
        ),
        description="Optimize O(n) Python-generated sum_upto_spec into O(1) closed form.",
    )

    # Turn 1: off-by-one formula `n * (n + 1) / 2` -> caught fast by `Plausible` PBT!
    wrong_impl = """import TaskSpec

def sum_upto_fast (n : Int) : Int :=
  (n * (n + 1)) / 2
"""

    # Turn 2: exact $O(1)$ closed form `n * (n - 1) / 2` + verified proof
    right_impl = """import TaskSpec

def sum_upto_fast (n : Int) : Int :=
  (n * (n - 1)) / 2
"""

    right_proof = """import TaskSpec
import TaskImpl

theorem sum_upto_fast_correct (n : Int) (_h : TaskSpec.sum_upto_pre n) :
    TaskSpec.sum_upto_post n (sum_upto_fast n) := by
  unfold TaskSpec.sum_upto_post sum_upto_fast
  have heven : (n * (n - 1)) % 2 = 0 := by
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have : n = 2 * (n / 2) := by omega
      have : n * (n - 1) = 2 * ((n / 2) * (n - 1)) := by grind
      omega
    · have : n - 1 = 2 * ((n - 1) / 2) := by omega
      have : n * (n - 1) = 2 * (n * ((n - 1) / 2)) := by grind
      omega
  omega
"""

    backend = ScriptedBackend(
        [
            CandidatePatch(wrong_impl, right_proof),
            CandidatePatch(right_impl, right_proof),
        ]
    )
    report = run_optimization_loop(task, backend, max_iterations=4, workspace=warmed_workspace)

    assert report.succeeded, report.format_summary()
    assert len(report.attempts) == 2
    assert report.attempts[0].result.failed_stage == "plausible_pbt"
    assert report.attempts[1].result.accepted
    assert report.final_result.comparator_passed is True
    assert report.final_result.pbt_passed == 2
    assert report.final_result.benchmark is not None
    assert report.final_result.benchmark.ran and report.final_result.benchmark.passed
    assert report.final_result.benchmark.speedup >= 2.0
    assert (
        report.final_result.benchmark.speedup_vs_python is not None
        and report.final_result.benchmark.speedup_vs_python > 5.0
    )
