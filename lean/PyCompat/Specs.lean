import Std.WP
import PyCompat.Ops

/-!
# PyCompat.Specs — `@[spec]` Hoare Triples and Simplification Lemmas for `PyCompat`

Dissolves `pyDiv`, `pyMod`, `pyGet`, and `pySet` automatically under `vcgen` and `grind`.
-/

set_option experimental.vcgen true

namespace PyCompat

open Std.WP

/-! ## `vcgen` `@[spec]` lemmas -/

@[spec]
theorem pyDiv_spec (a b : Int) (post : Int → Prop) (epost : PyError → Prop) :
    ⦃ (b = 0 → epost .zeroDivisionError) ∧ (b ≠ 0 → post (a.fdiv b)) ⦄
      pyDiv a b
    ⦃ post; epost ⦄ := by
  unfold pyDiv
  vcgen with finish

@[spec]
theorem pyMod_spec (a b : Int) (post : Int → Prop) (epost : PyError → Prop) :
    ⦃ (b = 0 → epost .zeroDivisionError) ∧ (b ≠ 0 → post (a.fmod b)) ⦄
      pyMod a b
    ⦃ post; epost ⦄ := by
  unfold pyMod
  vcgen with finish

@[spec]
theorem pyGet_spec {α : Type} (a : Array α) (idx : Int)
    (post : α → Prop) (epost : PyError → Prop) :
    ⦃ (∀ h : 0 ≤ pyNormIdx a.size idx ∧ pyNormIdx a.size idx < (a.size : Int),
          post (a[(pyNormIdx a.size idx).toNat]'(by omega))) ∧
      (¬ (0 ≤ pyNormIdx a.size idx ∧ pyNormIdx a.size idx < (a.size : Int)) →
          epost .indexError) ⦄
      pyGet a idx
    ⦃ post; epost ⦄ := by
  unfold pyGet
  vcgen with finish

@[spec]
theorem pySet_spec {α : Type} (a : Array α) (idx : Int) (v : α)
    (post : Array α → Prop) (epost : PyError → Prop) :
    ⦃ (∀ h : 0 ≤ pyNormIdx a.size idx ∧ pyNormIdx a.size idx < (a.size : Int),
          post (a.set (pyNormIdx a.size idx).toNat v (by omega))) ∧
      (¬ (0 ≤ pyNormIdx a.size idx ∧ pyNormIdx a.size idx < (a.size : Int)) →
          epost .indexError) ⦄
      pySet a idx v
    ⦃ post; epost ⦄ := by
  unfold pySet
  vcgen with finish

/-! ## Algebraic / direct-evaluation lemmas -/

@[simp, grind =]
theorem pyDiv_of_ne_zero {a b : Int} (hb : b ≠ 0) :
    pyDiv a b = Except.ok (a.fdiv b) := by
  simp [pyDiv, hb, pure, Except.pure]

@[simp, grind =]
theorem pyMod_of_ne_zero {a b : Int} (hb : b ≠ 0) :
    pyMod a b = Except.ok (a.fmod b) := by
  simp [pyMod, hb, pure, Except.pure]

@[simp, grind =]
theorem pyDiv_zero (a : Int) :
    pyDiv a 0 = Except.error .zeroDivisionError := by
  rfl

@[simp, grind =]
theorem pyMod_zero (a : Int) :
    pyMod a 0 = Except.error .zeroDivisionError := by
  rfl

@[simp, grind =]
theorem pyNormIdx_nonneg {len : Nat} {idx : Int} (h : 0 ≤ idx) :
    pyNormIdx len idx = idx := by
  simp [pyNormIdx, show ¬ (idx < 0) by omega]

@[simp, grind =]
theorem pyNormIdx_neg {len : Nat} {idx : Int} (h : idx < 0) :
    pyNormIdx len idx = idx + (len : Int) := by
  simp [pyNormIdx, h]

theorem pyGet_of_nonneg {α : Type} (a : Array α) {i : Nat} (hi : i < a.size) :
    pyGet a (i : Int) = Except.ok a[i] := by
  simp [pyGet, hi, pure, Except.pure]

theorem pyGet_neg_one {α : Type} (a : Array α) (h : 0 < a.size) :
    pyGet a (-1) = Except.ok (a[a.size - 1]'(by omega)) := by
  unfold pyGet
  have hnorm : pyNormIdx a.size (-1 : Int) = -1 + (a.size : Int) := pyNormIdx_neg (by omega)
  have hbounds : 0 ≤ -1 + (a.size : Int) ∧ -1 + (a.size : Int) < (a.size : Int) := by omega
  have htoNat : (-1 + (a.size : Int)).toNat = a.size - 1 := by omega
  simp only [hnorm, hbounds, pure, Except.pure]
  congr 1
  simp [htoNat]

theorem pySlice_size_le {α : Type} (a : Array α) (start? stop? : Option Int) :
    (pySlice a start? stop?).size ≤ a.size := by
  unfold pySlice
  simp [Array.size_extract]
  omega

/-- Extract an `Except.ok` result and its postcondition from a non-throwing `Std.WP` triple. -/
theorem except_ok_of_triple {α : Type} {prog : Except PyError α} {P : Prop} {Q : α → Prop}
    (ht : ⦃ P ⦄ prog ⦃ Q ⦄) (hP : P) : ∃ r, prog = Except.ok r ∧ Q r := by
  have h := ht.le_wp hP
  cases hprog : prog with
  | error e =>
    rw [hprog] at h
    have hf : (Lean.Order.bot : PyError → Prop) e := h
    simp [Lean.Order.bot_apply, Lean.Order.bot_prop_eq] at hf
  | ok r =>
    rw [hprog] at h
    exact ⟨r, rfl, h⟩

end PyCompat
