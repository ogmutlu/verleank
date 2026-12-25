import Aeneas
import Kadane.Types
import Kadane.Funs
import Spec
import SpecEquiv
import TimeM
import TimedFuns

open Aeneas Aeneas.Std Result

/-- After reading `i` numbers, `here` is the largest sum of a slice that ends at `i`, and `best` the largest sum so far. -/
private def KadaneInv (xs : Slice I64) (s : I128 × I128 × Usize) : Prop :=
  0 < s.2.2.val ∧ s.2.2.val ≤ xs.length ∧
  s.1.val ≤ s.2.2.val * 9223372036854775807 ∧
  (∃ a, a < s.2.2.val ∧ Spec.sliceSum xs a s.2.2.val = s.1.val) ∧
  (∀ a, a < s.2.2.val → Spec.sliceSum xs a s.2.2.val ≤ s.1.val) ∧
  (∃ a b, a < b ∧ b ≤ xs.length ∧ Spec.sliceSum xs a b = s.2.1.val) ∧
  (∀ a b, a < b → b ≤ s.2.2.val → Spec.sliceSum xs a b ≤ s.2.1.val)

private theorem sliceSum_succ (xs : Slice I64) {a i : Nat} (ha : a ≤ i) (hi : i < xs.length) :
    Spec.sliceSum xs a (i + 1) = Spec.sliceSum xs a i + (xs.val[i]'hi).val := by
  unfold Spec.sliceSum
  rw [SpecCore.SumRange_succ _ ha (by simpa using hi)]
  simp

private theorem sliceSum_empty (xs : Slice I64) (i : Nat) : Spec.sliceSum xs i i = 0 :=
  SpecCore.SumRange_empty _ (Nat.le_refl i)

private theorem step_inv (xs : Slice I64) (here best here' best' : I128) (i i' : Usize) (h : KadaneInv xs (here, best, i))
    (hi : i.val < xs.length) (hi' : i'.val = i.val + 1)
    (hx : (xs.val[i.val]'hi).val ≤ 9223372036854775807)
    (hhere : here'.val = if here.val > 0 then here.val + (xs.val[i.val]'hi).val else (xs.val[i.val]'hi).val)
    (hbest : best'.val = max best.val here'.val) : KadaneInv xs (here', best', i') := by
  obtain ⟨h0, h1, h2, ⟨a, ha, hs⟩, hmax, hbs, hbm⟩ := h
  simp only at *
  have new_sum : ∃ a, a < i.val + 1 ∧ Spec.sliceSum xs a (i.val + 1) = here'.val := by
    by_cases hc : here.val > 0
    · exact ⟨a, by omega, by rw [sliceSum_succ xs (by omega) hi, hhere, ite_eq_left hc, hs]⟩
    · exact ⟨i.val, by omega, by rw [sliceSum_succ xs (Nat.le_refl _) hi, sliceSum_empty, hhere, ite_eq_right hc]; omega⟩
  have new_max : ∀ a, a < i.val + 1 → Spec.sliceSum xs a (i.val + 1) ≤ here'.val := by
    intro a ha
    rw [sliceSum_succ xs (by omega) hi, hhere]
    by_cases hc : a = i.val
    · subst hc; rw [sliceSum_empty]; split <;> omega
    · have := hmax a (by omega); split <;> omega
  refine ⟨by simp only [hi']; omega, by simp only [hi']; omega, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hi']
  · rw [hhere]; push_cast; split <;> omega
  · exact new_sum
  · exact new_max
  · by_cases hc : here'.val ≤ best.val
    · obtain ⟨a, b, hab, hb, hs⟩ := hbs
      exact ⟨a, b, hab, hb, by omega⟩
    · obtain ⟨a, ha, hs⟩ := new_sum
      exact ⟨a, i.val + 1, ha, by omega, by omega⟩
  · intro a b hab hb
    by_cases hc : b = i.val + 1
    · subst hc; have := new_max a hab; omega
    · have := hbm a b hab (by omega); omega

private theorem body_spec (xs : Slice I64) (s : I128 × I128 × Usize) (h : KadaneInv xs s) :
    Kadane.max_subarray_loop.body xs s.1 s.2.1 s.2.2 ⦃ cf => match cf with
      | .cont s' => KadaneInv xs s' ∧ xs.length - s'.2.2.val < xs.length - s.2.2.val
      | .done r => Spec.max_subarray_post xs r ⦄ := by
  obtain ⟨here, best, i⟩ := s
  have hh := h
  obtain ⟨h0, h1, h2, _, _, hbs, hbm⟩ := hh
  simp only at *
  unfold Kadane.max_subarray_loop.body
  simp only
  split
  · rename_i hlt
    have hi : i.val < xs.length := by scalar_tac
    have hx0 : -9223372036854775808 ≤ (xs.val[i.val]'hi).val := by scalar_tac
    have hx1 : (xs.val[i.val]'hi).val ≤ 9223372036854775807 := by scalar_tac
    have hlen : xs.length ≤ 18446744073709551615 := by
      have h64 : Usize.max ≤ 18446744073709551615 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
      exact Nat.le_trans xs.property h64
    step as ⟨y, hy⟩
    step as ⟨x, hx⟩
    have hx' : x.val = (xs.val[i.val]'hi).val := by simp [hx, hy]
    have hhere : (if here > 0#i128 then here + x else ok x) ⦃ r =>
        r.val = if here.val > 0 then here.val + (xs.val[i.val]'hi).val else (xs.val[i.val]'hi).val ⦄ := by
      split
      · rename_i hc
        have hc' : here.val > 0 := by scalar_tac
        step as ⟨r, hr⟩
        rw [ite_eq_left hc', hr, hx']
      · rename_i hc
        have hc' : ¬ here.val > 0 := by scalar_tac
        simp only [WP.spec_ok]
        rw [ite_eq_right hc', hx']
    step with hhere as ⟨here', hhere'⟩
    have hbest : (if here' > best then ok here' else ok best) ⦃ (r : I128) => r.val = max best.val here'.val ⦄ := by
      split
      · rename_i hc
        have hc' : best.val < here'.val := by scalar_tac
        simp only [WP.spec_ok]; omega
      · rename_i hc
        have hc' : ¬ best.val < here'.val := by scalar_tac
        simp only [WP.spec_ok]; omega
    step with hbest as ⟨best', hbest'⟩
    step as ⟨i', hi'⟩
    exact ⟨step_inv xs here best here' best' i i' h hi hi' hx1 hhere' hbest', by omega⟩
  · rename_i hge
    have hi : i.val = xs.length := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hbs, fun a b hab hb => hbm a b hab (by omega)⟩

private theorem start (xs : Slice I64) (h0 : 0 < xs.length) (x : I128) (hx : x.val = (xs.val[0]'h0).val) :
    KadaneInv xs (x, x, 1#usize) := by
  have hx1 : (xs.val[0]'h0).val ≤ 9223372036854775807 := by scalar_tac
  have one : Spec.sliceSum xs 0 1 = x.val := by
    rw [sliceSum_succ xs (Nat.le_refl 0) h0, sliceSum_empty, hx]; omega
  have h1 : (1#usize).val = 1 := rfl
  refine ⟨by simp, by simp only [h1]; omega, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h1]
  · rw [hx]; omega
  · exact ⟨0, by omega, one⟩
  · intro a ha
    have : a = 0 := by omega
    subst this; omega
  · exact ⟨0, 1, by omega, by omega, one⟩
  · intro a b hab hb
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    subst ha hb; omega

theorem max_subarray_correct (xs : Slice I64) (h_pre : Spec.max_subarray_pre xs) :
    Kadane.max_subarray xs ⦃ res => Spec.max_subarray_post xs res ⦄ := by
  have h0 : 0 < xs.length := h_pre
  unfold Kadane.max_subarray Kadane.max_subarray_loop
  step as ⟨y, hy⟩
  step as ⟨x, hx⟩
  exact loop.spec_decr_nat (fun s => xs.length - s.2.2.val) (KadaneInv xs) (Spec.max_subarray_post xs)
    (fun s => Kadane.max_subarray_loop.body xs s.1 s.2.1 s.2.2) (x, x, 1#usize)
    (fun s h => WP.spec_mono (body_spec xs s h) (fun cf h => by cases cf <;> exact h))
    (start xs h0 x (by simp [hx, hy]))

theorem max_subarray_time_bound (xs : Slice I64) (h_pre : Spec.max_subarray_pre xs) :
    Kadane.Timed.max_subarray (Spec.max_subarray_time_bound xs + 1) xs ⦃ tm => tm.time ≤ Spec.max_subarray_time_bound xs ⦄ := by
  have h0 : 0 < xs.length := h_pre
  unfold Spec.max_subarray_time_bound Kadane.Timed.max_subarray Kadane.Timed.max_subarray_loop
  step as ⟨y, hy⟩
  step as ⟨x, hx⟩
  have hloop := TimeM.loopIter_spec_decr
    (fun (s : I128 × I128 × Usize) => Kadane.max_subarray_loop.body xs s.1 s.2.1 s.2.2)
    (fun s => xs.length - s.2.2.val) (KadaneInv xs) (Spec.max_subarray_post xs)
    (fun s h => WP.spec_mono (body_spec xs s h) (fun cf h => by cases cf <;> exact h))
    (xs.length + 1) (x, x, 1#usize) (start xs h0 x (by simp [hx, hy])) (by simp only; omega)
  exact WP.spec_mono hloop (fun tm h => le_trans h.2 (Nat.sub_le _ _))
