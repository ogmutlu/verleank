import Std.WP
import Benchmarks.BinarySearch.Spec
import Benchmarks.BinarySearch.Impl

/-!
# Benchmark 2: Binary Search — Verification Proof

Proves that `binarySearchImpl` refines `linearSearchSpec` on all sorted arrays
using `vcgen` + `grind`.
-/

set_option experimental.vcgen true

namespace Benchmarks.BinarySearch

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
    ⦃ binarySearchPre a target ⦄ binarySearchImplM a target ⦃ fun r => r = linearSearchSpec a target ⦄ := by
  unfold binarySearchImplM binarySearchPre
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

/-- Main correctness theorem: `binarySearchImpl` matches `linearSearchSpec` on sorted arrays. -/
theorem binarySearch_correct (a : Array Int) (target : Int) (h : binarySearchPre a target) :
    binarySearchImpl a target = linearSearchSpec a target :=
  (binarySearchImplM_spec a target).le_wp h

/-- Packaged `SpecCore.Refines` theorem for uniform refinement tooling. -/
theorem binarySearch_refines :
    SpecCore.Refines (fun p : Array Int × Int => binarySearchPre p.1 p.2)
      (fun p => binarySearchImpl p.1 p.2)
      (fun p => linearSearchSpec p.1 p.2) :=
  fun p hp => binarySearch_correct p.1 p.2 hp

end Benchmarks.BinarySearch
