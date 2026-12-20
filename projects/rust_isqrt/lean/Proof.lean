import Aeneas
import RustIsqrt.Types
import RustIsqrt.Funs
import Spec

/-!
Proofs that the Aeneas translation of `rust/src/lib.rs` (`RustIsqrt.*`) meets the locked
specification in `lean/Spec.lean`.
-/

open Aeneas Aeneas.Std Result

/-- Binary-search invariant: `lo² ≤ n < hi²` with `lo < hi ≤ 2³²` (so `mid * mid` never overflows). -/
private def IsqrtInv (n : U64) (s : U64 × U64) : Prop :=
  s.1.val < s.2.val ∧ s.2.val ≤ 4294967296 ∧
  s.1.val * s.1.val ≤ n.val ∧ n.val < s.2.val * s.2.val

private theorem isqrt_loop_spec (n lo hi : U64) (h : IsqrtInv n (lo, hi)) :
    RustIsqrt.isqrt_loop n lo hi ⦃ res => Spec.IsIsqrt n.val res.val ⦄ := by
  unfold RustIsqrt.isqrt_loop
  apply loop.spec_decr_nat
    (fun (s : U64 × U64) => s.2.val - s.1.val)
    (fun s => IsqrtInv n s)
  · intro ⟨lo, hi⟩ ⟨h_lt, h_hi, h_lo_sq, h_hi_sq⟩
    simp only [RustIsqrt.isqrt_loop.body, IsqrtInv] at *
    step*
    · have h_mid : mid.val ≤ 4294967295 := by scalar_tac
      have := Nat.mul_le_mul h_mid h_mid
      scalar_tac
    · scalar_tac
    · scalar_tac
    · have h_eq : hi.val = lo.val + 1 := by scalar_tac
      simp only [Spec.IsIsqrt]
      rw [← h_eq]
      exact ⟨h_lo_sq, h_hi_sq⟩
  · exact h

theorem isqrt_correct (n : U64) :
    RustIsqrt.isqrt n ⦃ res => Spec.isqrt_post n res ⦄ := by
  unfold RustIsqrt.isqrt Spec.isqrt_post
  apply isqrt_loop_spec
  simp only [IsqrtInv]
  scalar_tac

theorem isqrt_in_place_correct (x : U64) :
    RustIsqrt.isqrt_in_place x ⦃ res => Spec.isqrt_in_place_post x res ⦄ := by
  unfold RustIsqrt.isqrt_in_place Spec.isqrt_in_place_post
  exact isqrt_correct x

theorem isqrt_rem_correct (n : U64) :
    RustIsqrt.isqrt_rem n ⦃ res => Spec.isqrt_rem_post n res ⦄ := by
  unfold RustIsqrt.isqrt_rem Spec.isqrt_rem_post
  step with isqrt_correct as ⟨root, h_root⟩
  simp only [Spec.isqrt_post, Spec.IsIsqrt] at h_root
  step*
  exact ⟨h_root, by scalar_tac⟩
