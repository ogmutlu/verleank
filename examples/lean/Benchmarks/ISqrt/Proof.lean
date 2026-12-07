import Std.WP
import Benchmarks.ISqrt.Spec
import Benchmarks.ISqrt.Impl

/-!
# Benchmark 1: Integer Square Root — Verification Proof

Proves `isqrtImpl` satisfies the read-only `isqrtPost` contract using `vcgen` + `grind`.
-/

set_option experimental.vcgen true

namespace Benchmarks.ISqrt

open Std.WP

theorem isqrtImplM_spec (n : Nat) :
    ⦃ isqrtPre n ⦄ isqrtImplM n ⦃ fun r => isqrtPost n r ⦄ := by
  unfold isqrtImplM isqrtPre isqrtPost
  vcgen invariants
  · fun exit (lo, hi) =>
      lo < hi ∧ lo * lo ≤ n ∧ n < hi * hi ∧ (exit = true → hi ≤ lo + 1)
  all_goals grind

/-- Main correctness theorem against read-only `Spec.lean`. -/
theorem isqrt_correct (n : Nat) (h : isqrtPre n) : isqrtPost n (isqrtImpl n) :=
  SpecCore.id_run_of_triple (isqrtImplM_spec n) h

end Benchmarks.ISqrt
