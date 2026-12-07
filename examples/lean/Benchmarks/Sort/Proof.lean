import Std.WP
import Benchmarks.Sort.Spec
import Benchmarks.Sort.Impl

/-!
# Benchmark 3: In-Place Array Sort — Verification Proof

Proves `sortImpl` satisfies `sortPost` (`Sorted ∧ Perm`) using `SpecCore.SortedRange`,
`SpecCore.Partitioned`, `SpecCore.Perm`, and `SpecCore.EqOutside` via `vcgen` + `grind`.
-/

set_option experimental.vcgen true

namespace Benchmarks.Sort

open Std.WP SpecCore

/-- Frame + permutation + sorted-prefix specification for `insertAtM`. -/
@[spec]
theorem insertAtM_spec (a : Array Int) (i : Nat) :
    ⦃ i < a.size ∧ SortedRange a 0 i ⦄
      insertAtM a i
    ⦃ fun r => r.size = a.size ∧ Perm r a ∧ EqOutside r a 0 (i + 1) ∧ SortedRange r 0 (i + 1) ⦄ := by
  unfold insertAtM
  vcgen invariants
  · fun exit (arr, j) =>
      arr.size = a.size ∧ j ≤ i ∧
      Perm arr a ∧
      EqOutside arr a 0 (i + 1) ∧
      SortedRange arr 0 j ∧
      SortedRange arr j (i + 1) ∧
      (∀ p q (hp : p < arr.size) (hq : q < arr.size), p < j → j < q → q < i + 1 → arr[p] ≤ arr[q]) ∧
      (exit = true → shouldSwap arr j = false)
  case vc1 => grind
  case vc2 => grind
  case vc3 => grind
  case vc4 => grind
  case vc5 =>
    rename_i hpre hinv
    rcases hinv with ⟨hsz, hji, _, _, hs1, hs2, hcross, hexit⟩
    have hstop : shouldSwap arr j = false := hexit rfl
    apply SortedRange.merge_partitioned hs1 hs2
    intro p q hp hq _ hpj hqj hqi
    rcases Nat.eq_or_lt_of_le hqj with rfl | hlt
    · have hj_pos : 0 < j := by omega
      have hnotlt : ¬ (arr[j] < arr[j - 1]) := by
        unfold shouldSwap at hstop
        simp [hj_pos, hq] at hstop
        omega
      by_cases hp_eq : p = j - 1
      · subst hp_eq; omega
      · have hp_le : arr[p] ≤ arr[j - 1]'(by omega) :=
          hs1 p (j - 1) hp (by omega) (Nat.zero_le _) (by omega) (by omega)
        omega
    · exact hcross p q hp hq hpj hlt hqi
  case vc6 =>
    rename_i hpre arr0 j0 mb hinv hcond hbounds
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, hsz, hji, hperm, hframe, hs1, hs2, hcross, _⟩
    have hlt_swap : arr0[j0] < arr0[j0 - 1] := by
      unfold shouldSwap at hcond
      simp [hbounds.1, hbounds.2] at hcond
      exact hcond
    have hsz' : arr.size = a.size := by simp [arr, hsz]
    refine ⟨?_, hsz', by omega, ?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩
    · grind
    · exact Perm.swap_trans hperm (by omega) (by omega)
    · exact (EqOutside.swap arr0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hframe
    · intro p q hp hq _ hpq hqj
      have hp1 : p ≠ j0 - 1 := by omega
      have hp2 : p ≠ j0 := by omega
      have hq1 : q ≠ j0 - 1 := by omega
      have hq2 : q ≠ j0 := by omega
      simp only [arr, Array.getElem_swap, hp1, hp2, hq1, hq2, ↓reduceIte]
      exact hs1 p q (by omega) (by omega) (Nat.zero_le _) hpq (by omega)
    · intro p q hp hq hplo hpq hqi
      by_cases hp1 : p = j0 - 1
      · subst p
        by_cases hq1 : q = j0
        · subst q
          have hne : j0 ≠ j0 - 1 := by omega
          simp only [arr, Array.getElem_swap, ↓reduceIte, hne]
          omega
        · have hne1 : q ≠ j0 - 1 := by omega
          simp only [arr, Array.getElem_swap, ↓reduceIte, hne1, hq1]
          exact hs2 j0 q (by omega) (by omega) (Nat.le_refl _) (by omega) hqi
      · by_cases hp2 : p = j0
        · subst p
          have hne1 : j0 ≠ j0 - 1 := by omega
          have hq1 : q ≠ j0 - 1 := by omega
          have hq2 : q ≠ j0 := by omega
          simp only [arr, Array.getElem_swap, hne1, ↓reduceIte, hq1, hq2]
          exact hcross (j0 - 1) q (by omega) (by omega) (by omega) (by omega) hqi
        · have hq1 : q ≠ j0 - 1 := by omega
          have hq2 : q ≠ j0 := by omega
          simp only [arr, Array.getElem_swap, hp1, hp2, hq1, hq2, ↓reduceIte]
          exact hs2 p q (by omega) (by omega) (by omega) hpq hqi
    · intro p q hp hq hpj hqj hqi
      have hp1 : p ≠ j0 - 1 := by omega
      have hp2 : p ≠ j0 := by omega
      by_cases hq2 : q = j0
      · subst q
        have hne1 : j0 ≠ j0 - 1 := by omega
        simp only [arr, Array.getElem_swap, hp1, hp2, hne1, ↓reduceIte]
        exact hs1 p (j0 - 1) (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega)
      · have hq1 : q ≠ j0 - 1 := by omega
        simp only [arr, Array.getElem_swap, hp1, hp2, hq1, hq2, ↓reduceIte]
        exact hcross p q (by omega) (by omega) (by omega) (by omega) hqi
  case vc7 =>
    rename_i _ _ _ hcond hnotbounds
    unfold shouldSwap at hcond
    simp [hnotbounds] at hcond
  case vc8 => grind

theorem sortImplM_spec (a : Array Int) :
    ⦃ sortPre a ⦄ sortImplM a ⦃ fun r => sortPost a r ⦄ := by
  unfold sortImplM sortPre sortPost
  vcgen invariants
  · fun exit (arr, i) =>
      arr.size = a.size ∧
      Perm arr a ∧
      SortedRange arr 0 i ∧
      (exit = true → a.size ≤ i)
  case vc1 => grind
  case vc2 =>
    rename_i hinv
    rcases hinv with ⟨hsz, _, hs, hexit⟩
    have hge : a.size ≤ i := hexit rfl
    exact hs.subrange (Nat.le_refl _) (by omega)
  case vc3 => grind
  case vc4 => grind
  case vc5 => grind
  case vc6 =>
    rename_i i0 mb hinv hlt arr' hres
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, hsz, hperm, _, _⟩
    rcases hres with ⟨hrsz, hrperm, _, hrs⟩
    refine ⟨?_, by omega, hrperm.trans hperm, hrs, fun h => by cases h⟩
    grind
  case vc7 => grind

/-- Main correctness theorem against read-only `Spec.lean`. -/
theorem sort_correct (a : Array Int) (h : sortPre a) : sortPost a (sortImpl a) :=
  (sortImplM_spec a).le_wp h

end Benchmarks.Sort
