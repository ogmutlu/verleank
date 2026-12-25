import Aeneas
import Kadane.Types
import GeneratedSpec
import RustBridge
import Spec

open Aeneas Aeneas.Std Result

namespace SpecEquiv

theorem max_subarray_pre_equiv (xs : Slice I64) :
    Spec.max_subarray_pre xs ↔ GeneratedSpec.max_subarray_pre ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) xs) := by
  unfold Spec.max_subarray_pre GeneratedSpec.max_subarray_pre
  have hlen : xs.length = xs.val.length := rfl
  simp only [RustBridge.toSpecSlice_size, hlen]
  omega

/-- Taking the maximum over a list: the result is an upper bound, and it is the start value or one of the values. -/
private theorem foldl_max (f : Nat → Int) (l : List Nat) (b : Int) :
    b ≤ l.foldl (fun b j => max b (f j)) b ∧
    (∀ j ∈ l, f j ≤ l.foldl (fun b j => max b (f j)) b) ∧
    (l.foldl (fun b j => max b (f j)) b = b ∨ ∃ j ∈ l, l.foldl (fun b j => max b (f j)) b = f j) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (max b (f a))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    refine ⟨by omega, ⟨by omega, h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · rw [h3]; omega
    · exact Or.inr (Or.inr h3)

/-- The same for two nested loops. -/
private theorem foldl_foldl_max (f : Nat → Nat → Int) (r : Nat → List Nat) (l : List Nat) (b : Int) :
    b ≤ l.foldl (fun b i => (r i).foldl (fun b j => max b (f i j)) b) b ∧
    (∀ i ∈ l, ∀ j ∈ r i, f i j ≤ l.foldl (fun b i => (r i).foldl (fun b j => max b (f i j)) b) b) ∧
    (l.foldl (fun b i => (r i).foldl (fun b j => max b (f i j)) b) b = b ∨
      ∃ i ∈ l, ∃ j ∈ r i, l.foldl (fun b i => (r i).foldl (fun b j => max b (f i j)) b) b = f i j) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    obtain ⟨g1, g2, g3⟩ := foldl_max (f a) (r a) b
    obtain ⟨h1, h2, h3⟩ := ih ((r a).foldl (fun b j => max b (f a j)) b)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    refine ⟨by omega, ⟨fun j hj => by have := g2 j hj; omega, h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · rw [h3]
      rcases g3 with g3 | g3
      · exact Or.inl g3
      · exact Or.inr (Or.inl g3)
    · exact Or.inr (Or.inr h3)

/-- `try_every_slice` returns the sum of some non-empty slice, and no slice has a larger sum. -/
private theorem try_every_slice_is_max (xs : Array Int) (h : 0 < xs.size) :
    (∃ i j, i < j ∧ j ≤ xs.size ∧ SpecCore.SumRange xs i j = GeneratedSpec.try_every_slice xs) ∧
    (∀ i j, i < j → j ≤ xs.size → SpecCore.SumRange xs i j ≤ GeneratedSpec.try_every_slice xs) := by
  unfold GeneratedSpec.try_every_slice
  simp
  obtain ⟨_, hmax, hval⟩ := foldl_foldl_max (fun i k => SpecCore.SumRange xs i ((i : Int) + 1 + (k : Int)).toNat)
    (fun i => List.range' 0 (xs.size - i)) (List.range' 0 xs.size) (SpecCore.SumRange xs 0 1)
  constructor
  · rcases hval with hval | ⟨i, hi, k, hk, hval⟩
    · exact ⟨0, 1, by omega, h, hval.symm⟩
    · simp only [List.mem_range'_1] at hi hk
      exact ⟨i, _, by omega, by omega, hval.symm⟩
  · intro i j hij hj
    have := hmax i (by simp only [List.mem_range'_1]; omega) (j - (i + 1)) (by simp only [List.mem_range'_1]; omega)
    rwa [show ((i : Int) + 1 + ((j - (i + 1) : Nat) : Int)).toNat = j by omega] at this

theorem max_subarray_post_equiv (xs : Slice I64) (res : I128) (h_pre : Spec.max_subarray_pre xs) :
    Spec.max_subarray_post xs res ↔ GeneratedSpec.max_subarray_post ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) xs) (RustBridge.toSpecInt_I128 res) := by
  unfold GeneratedSpec.max_subarray_post
  have hsize : ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) xs).size = xs.length := RustBridge.toSpecSlice_size ..
  obtain ⟨⟨i, j, hij, hj, hs⟩, hmax⟩ := try_every_slice_is_max _ (by rw [hsize]; exact h_pre)
  rw [hsize] at hj hmax
  constructor
  · rintro ⟨⟨a, b, hab, hb, hr⟩, hm⟩
    exact Int.le_antisymm (hr.symm.trans_le (hmax a b hab hb)) (hs.symm.trans_le (hm i j hij hj))
  · intro hr
    exact ⟨⟨i, j, hij, hj, hs.trans hr.symm⟩, fun a b hab hb => (hmax a b hab hb).trans_eq hr.symm⟩

theorem max_subarray_time_bound_equiv (xs : Slice I64) (_h_pre : Spec.max_subarray_pre xs) :
    Spec.max_subarray_time_bound xs = (GeneratedSpec.max_subarray_time_bound ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) xs)).toNat := by
  unfold Spec.max_subarray_time_bound GeneratedSpec.max_subarray_time_bound
  simp only [RustBridge.toSpecSlice_size, Int.toNat_natCast]

end SpecEquiv
