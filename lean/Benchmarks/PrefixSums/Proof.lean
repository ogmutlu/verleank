import Std.WP
import Benchmarks.PrefixSums.Spec
import Benchmarks.PrefixSums.Impl

/-!
# Benchmark 4: Prefix Sums & Sliding-Window Max Sum — Verification Proof

Proves that `prefixSumsImpl` refines `prefixSumsSpec` and `maxWindowSumImpl` refines
`maxWindowSumSpec` in `O(n)` time using `SpecCore.SumRange` and `SpecCore.MaxRange`.
-/

set_option experimental.vcgen true

namespace Benchmarks.PrefixSums

open Std.WP SpecCore

theorem prefixSumsImplM_spec (a : Array Int) :
    ⦃ True ⦄ prefixSumsImplM a ⦃ fun r => r = prefixSumsSpec a ⦄ := by
  unfold prefixSumsImplM
  vcgen invariants
  · fun exit (out, acc, i) =>
      i ≤ a.size ∧
      out.size = i + 1 ∧
      acc = SumRange a 0 i ∧
      (∀ j (hj : j < out.size), out[j] = SumRange a 0 j) ∧
      (exit = true → a.size ≤ i)
  case vc1 =>
    rename_i out0
    refine ⟨Nat.zero_le _, by simp [out, out0], by simp, fun j hj => ?_, fun h => by cases h⟩
    have hj0 : j = 0 := by simp [out, out0] at hj; omega
    subst hj0
    simp [out, out0]
  case vc2 =>
    rename_i hinv
    rcases hinv with ⟨hle, hsz, _, hall, hexit⟩
    have hge : a.size ≤ i := hexit rfl
    have hi : i = a.size := by omega
    apply Array.ext
    · simp [prefixSumsSpec, hsz, hi]
    · intro j hj1 hj2
      rw [hall j hj1]
      simp [prefixSumsSpec]
  case vc3 =>
    rename_i out0 acc0 i0 mb hinv hlt _
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, hle, hsz, hacc, hall, _⟩
    refine ⟨?_, by omega, by simp [out, i, hsz], ?_, ?_, fun h => by cases h⟩
    · grind
    · simp only [acc, i, hacc, SumRange_succ a (Nat.zero_le _) hlt]
    · intro j hj
      by_cases hj_last : j < out0.size
      · simp only [out, Array.getElem_push_lt hj_last]
        exact hall j hj_last
      · have hj_eq : j = out0.size := by simp [out] at hj; omega
        subst hj_eq
        simp only [out, Array.getElem_push_eq]
        simp only [hsz, acc, hacc, SumRange_succ a (Nat.zero_le _) hlt]
  case vc4 => grind
  case vc5 => grind

/-- Main correctness theorem for `O(n)` prefix sums. -/
theorem prefixSums_correct (a : Array Int) : prefixSumsImpl a = prefixSumsSpec a :=
  (prefixSumsImplM_spec a).le_wp trivial

/-- Helper spec for initial window sum `SumRange a 0 k`. -/
@[spec]
theorem initWindowSumM_spec (a : Array Int) (k : Nat) :
    ⦃ k ≤ a.size ⦄ initWindowSumM a k ⦃ fun r => r = SumRange a 0 k ⦄ := by
  unfold initWindowSumM
  vcgen invariants
  · fun exit (s, j) => j ≤ k ∧ s = SumRange a 0 j ∧ (exit = true → k ≤ j)
  all_goals grind

private theorem sumRange_slide (a : Array Int) {i k : Nat} (hi : 1 ≤ i) (hk : 0 < k)
    (hbound : i + k - 1 < a.size) :
    SumRange a (i - 1) (i - 1 + k) + a[i + k - 1] - a[i - 1] = SumRange a i (i + k) := by
  have h1 := SumRange_succ a (lo := i - 1) (hi := i - 1 + k) (by omega) (by omega)
  have h1' : SumRange a (i - 1) (i + k) = SumRange a (i - 1) (i - 1 + k) + a[i + k - 1] := by
    have heq1 : (i - 1 + k) + 1 = i + k := by omega
    have heq2 : i - 1 + k = i + k - 1 := by omega
    rw [heq1] at h1
    simpa [heq2] using h1
  have h2 : SumRange a (i - 1) (i + k) = SumRange a (i - 1) i + SumRange a i (i + k) :=
    SumRange_split a (by omega) (by omega)
  have h3 := SumRange_succ a (lo := i - 1) (hi := i - 1) (Nat.le_refl _) (by omega)
  have h3' : SumRange a (i - 1) i = a[i - 1]'(by omega) := by
    have heq : (i - 1) + 1 = i := by omega
    rw [heq, SumRange_empty a (Nat.le_refl _)] at h3
    omega
  omega

theorem maxWindowSumImplM_spec (a : Array Int) (k : Nat) :
    ⦃ True ⦄ maxWindowSumImplM a k ⦃ fun r => r = maxWindowSumSpec a k ⦄ := by
  unfold maxWindowSumImplM
  vcgen invariants
  · fun exit (win, best, i) =>
      1 ≤ i ∧ i ≤ a.size - k + 1 ∧
      win = SumRange a (i - 1) (i - 1 + k) ∧
      MaxRange (windowSumsSpec a k) 0 i = some best ∧
      (exit = true → a.size - k + 1 ≤ i)
  case vc1 =>
    rename_i hbad
    unfold maxWindowSumSpec
    have hnot : ¬ (0 < k ∧ k ≤ a.size) := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
      omega
    simp [hnot]
  case vc2 =>
    rename_i hok
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    omega
  case vc3 =>
    rename_i hok hwin0
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have hk : 0 < k ∧ k ≤ a.size := by omega
    refine ⟨Nat.le_refl _, by omega, by simpa using hwin0, ?_, fun h => by cases h⟩
    unfold MaxRange
    simp [MaxRange, windowSumsSpec, hwin0]
  case vc4 =>
    rename_i hok _ hwin0 hinv
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have hk : 0 < k ∧ k ≤ a.size := by omega
    rcases hinv with ⟨h1, h2, _, hmax, hexit⟩
    have hi : i = a.size - k + 1 := by have := hexit rfl; omega
    unfold maxWindowSumSpec
    simp only [hk, and_self, ↓reduceIte]
    rw [← hi, hmax]
  case vc5 =>
    rename_i hok _ hwin0 win1 best1 i1 mb hinv hlt hbounds
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have hk : 0 < k ∧ k ≤ a.size := by omega
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, h1, h2, hwin, hmax, _⟩
    have hslide : win1 + a[i1 + k - 1] - a[i1 - 1] = SumRange a i1 (i1 + k) := by
      rw [hwin]
      exact sumRange_slide a h1 hk.1 hbounds.2
    refine ⟨?_, by omega, by omega, ?_, ?_, fun h => by cases h⟩
    · grind
    · simpa [win, i] using hslide
    · unfold MaxRange
      have hsz : i1 < (windowSumsSpec a k).size := by simp [windowSumsSpec]; omega
      simp only [Nat.zero_le, ↓reduceIte, hsz, ↓reduceDIte, hmax]
      have hget : (windowSumsSpec a k)[i1] = SumRange a i1 (i1 + k) := by simp [windowSumsSpec]
      rw [hget]
      simp [best, win, hslide]
  case vc6 => grind
  case vc7 => grind

/-- Main correctness theorem for `O(n)` sliding-window max sum. -/
theorem maxWindowSum_correct (a : Array Int) (k : Nat) :
    maxWindowSumImpl a k = maxWindowSumSpec a k :=
  (maxWindowSumImplM_spec a k).le_wp trivial

/-- Packaged `SpecCore.Refines` theorem for sliding-window max sum. -/
theorem maxWindowSum_refines :
    SpecCore.Refines (fun p : Array Int × Nat => maxWindowSumPre p.1 p.2)
      (fun p => maxWindowSumImpl p.1 p.2)
      (fun p => maxWindowSumSpec p.1 p.2) :=
  fun p _ => maxWindowSum_correct p.1 p.2

end Benchmarks.PrefixSums
