import Aeneas
import NumpyVerified.Types
import GeneratedSpec
import RustBridge
import Spec

/-!
Biconditional (`↔`) and equality (`=`) adapter proofs bridging idiomatic Aeneas `Spec`
and locked `GeneratedSpec` via `RustBridge`.
-/

open Aeneas Aeneas.Std

namespace SpecEquiv

private theorem arangeLen_eq (start stop step : Int) :
    Spec.arangeLen start stop step = GeneratedSpec.arange_len start stop step := by
  unfold Spec.arangeLen GeneratedSpec.arange_len
  by_cases hpos : step > 0
  · simp only [hpos, decide_true, ↓reduceIte, Id.run, pure, Pure.pure]
    by_cases hge : start ≥ stop
    · simp [hge]
    · simp [hge]
  · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hneg : step < 0
    · simp only [hneg, decide_true, ↓reduceIte, Id.run, pure, Pure.pure]
      by_cases hle : start ≤ stop
      · simp [hle]
      · simp [hle]
    · simp [hneg]

theorem arange_i64_pre_equiv (start : I64) (stop : I64) (step : I64) (_max_len : Usize) :
    Spec.arange_i64_pre start stop step _max_len ↔
      GeneratedSpec.arange_i64_pre
        (RustBridge.toSpecInt_I64 start) (RustBridge.toSpecInt_I64 stop)
        (RustBridge.toSpecInt_I64 step) (RustBridge.toSpecInt_Usize _max_len) := by
  unfold Spec.arange_i64_pre GeneratedSpec.arange_i64_pre
  simp only [RustBridge.toSpecInt_I64, RustBridge.toSpecInt_Usize]
  rw [arangeLen_eq]
  have hnn : (_max_len.val : Int) ≥ 0 := Int.natCast_nonneg _max_len.val
  constructor
  · rintro ⟨hstep, hle⟩
    exact ⟨hstep, hnn, hle⟩
  · rintro ⟨hstep, _, hle⟩
    exact ⟨hstep, hle⟩

theorem arange_i64_post_equiv (start : I64) (stop : I64) (step : I64) (_max_len : Usize)
    (res : alloc.vec.Vec I64) (_h_pre : Spec.arange_i64_pre start stop step _max_len) :
    Spec.arange_i64_post start stop step _max_len res ↔
      GeneratedSpec.arange_i64_post
        (RustBridge.toSpecInt_I64 start) (RustBridge.toSpecInt_I64 stop)
        (RustBridge.toSpecInt_I64 step) (RustBridge.toSpecInt_Usize _max_len)
        ((RustBridge.toSpecVec RustBridge.toSpecInt_I64) res) := by
  unfold Spec.arange_i64_post GeneratedSpec.arange_i64_post
  simp only [RustBridge.toSpecInt_I64, RustBridge.toSpecVec_size]
  rw [arangeLen_eq]
  have hlen_eq : res.length = res.val.length := rfl
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨by simpa [hlen_eq] using hlen, fun k hk0 hklt => ?_⟩
    have hnotneg : ¬ (k < 0) := by omega
    have hk_nat : k.toNat < res.val.length := by omega
    have hk_eq : (k.toNat : Int) = k := by omega
    simp only [hnotneg, ↓reduceIte, RustBridge.toSpecVec_getElem?, List.getElem?_eq_getElem hk_nat,
      Option.map_some, Option.getD_some, RustBridge.toSpecInt_I64]
    simpa [hk_eq] using hall k.toNat hk_nat
  · rintro ⟨hlen, hall⟩
    refine ⟨by simpa [hlen_eq] using hlen, fun k hk => ?_⟩
    have h := hall (k : Int) (by omega) (by omega)
    have hnotneg : ¬ ((k : Int) < 0) := by omega
    simp only [hnotneg, ↓reduceIte, Int.toNat_natCast, RustBridge.toSpecVec_getElem?,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, RustBridge.toSpecInt_I64] at h
    exact h

theorem arange_i64_time_bound_equiv (start : I64) (stop : I64) (step : I64) (_max_len : Usize)
    (_h_pre : Spec.arange_i64_pre start stop step _max_len) :
    Spec.arange_i64_time_bound start stop step _max_len =
      (GeneratedSpec.arange_i64_time_bound
        (RustBridge.toSpecInt_I64 start) (RustBridge.toSpecInt_I64 stop)
        (RustBridge.toSpecInt_I64 step) (RustBridge.toSpecInt_Usize _max_len)).toNat := by
  unfold Spec.arange_i64_time_bound GeneratedSpec.arange_i64_time_bound
  simp only [RustBridge.toSpecInt_I64]
  rw [arangeLen_eq]

theorem take_wrap_pre_equiv (a : Slice I64) (indices : Slice I64) :
    Spec.take_wrap_pre a indices ↔
      GeneratedSpec.take_wrap_pre
        ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) a)
        ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) indices) := by
  unfold Spec.take_wrap_pre GeneratedSpec.take_wrap_pre
  simp only [RustBridge.toSpecSlice_size]
  change 0 < a.val.length ↔ (a.val.length : Int) > 0
  omega

theorem take_wrap_post_equiv (a : Slice I64) (indices : Slice I64) (res : alloc.vec.Vec I64)
    (h_pre : Spec.take_wrap_pre a indices) :
    Spec.take_wrap_post a indices res ↔
      GeneratedSpec.take_wrap_post
        ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) a)
        ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) indices)
        ((RustBridge.toSpecVec RustBridge.toSpecInt_I64) res) := by
  unfold Spec.take_wrap_post GeneratedSpec.take_wrap_post Spec.take_wrap_pre at *
  simp only [RustBridge.toSpecSlice_size, RustBridge.toSpecVec_size]
  have ha_pos : 0 < a.val.length := h_pre
  have hfmod_bounds : ∀ x : Int,
      0 ≤ Int.fmod x (a.val.length : Int) ∧ (Int.fmod x (a.val.length : Int)).toNat < a.val.length := by
    intro x
    have heq : Int.fmod x (a.val.length : Int) = x % (a.val.length : Int) :=
      Int.fmod_eq_emod_of_nonneg x (by omega)
    rw [heq]
    have h0 : 0 ≤ x % (a.val.length : Int) := Int.emod_nonneg x (by omega)
    have hlt : x % (a.val.length : Int) < (a.val.length : Int) := Int.emod_lt_of_pos x (by omega)
    exact ⟨h0, by omega⟩
  have hres_len_eq : res.length = res.val.length := rfl
  have hidx_len_eq : indices.length = indices.val.length := rfl
  have ha_len_eq : a.length = a.val.length := rfl
  constructor
  · rintro ⟨hlen, hall⟩
    have hlen' : res.val.length = indices.val.length := by simpa [hres_len_eq, hidx_len_eq] using hlen
    refine ⟨by omega, fun k hk0 hklt => ?_⟩
    have hnotneg : ¬ (k < 0) := by omega
    have hk_nat : k.toNat < indices.val.length := by omega
    have hk_res : k.toNat < res.val.length := by omega
    have ⟨hmod_ge, hmod_lt⟩ := hfmod_bounds indices.val[k.toNat].val
    have hmod_notneg : ¬ (Int.fmod indices.val[k.toNat].val (a.val.length : Int) < 0) := by omega
    simp only [hnotneg, ↓reduceIte, RustBridge.toSpecVec_getElem?, RustBridge.toSpecSlice_getElem?,
      List.getElem?_eq_getElem hk_nat, List.getElem?_eq_getElem hk_res,
      Option.map_some, Option.getD_some, RustBridge.toSpecInt_I64,
      hmod_notneg, List.getElem?_eq_getElem hmod_lt]
    have heq := hall k.toNat hk_nat
    simp only [ha_len_eq, List.getElem?_eq_getElem hk_res, List.getElem?_eq_getElem hmod_lt,
      Option.some.injEq] at heq
    exact congrArg IScalar.val heq
  · rintro ⟨hlen, hall⟩
    have hlen' : res.val.length = indices.val.length := by omega
    refine ⟨by simpa [hres_len_eq, hidx_len_eq] using hlen', fun k hk => ?_⟩
    have hk_res : k < res.val.length := by omega
    have ⟨hmod_ge, hmod_lt⟩ := hfmod_bounds indices.val[k].val
    have h := hall (k : Int) (by omega) (by omega)
    have hnotneg : ¬ ((k : Int) < 0) := by omega
    have hmod_notneg : ¬ (Int.fmod indices.val[k].val (a.val.length : Int) < 0) := by omega
    simp only [hnotneg, ↓reduceIte, Int.toNat_natCast, RustBridge.toSpecVec_getElem?,
      RustBridge.toSpecSlice_getElem?, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk_res,
      Option.map_some, Option.getD_some, RustBridge.toSpecInt_I64,
      hmod_notneg, List.getElem?_eq_getElem hmod_lt] at h
    simp only [ha_len_eq, List.getElem?_eq_getElem hk_res, List.getElem?_eq_getElem hmod_lt,
      Option.some.injEq]
    exact IScalar.eq_of_val_eq h

theorem take_wrap_time_bound_equiv (a : Slice I64) (indices : Slice I64)
    (_h_pre : Spec.take_wrap_pre a indices) :
    Spec.take_wrap_time_bound a indices =
      (GeneratedSpec.take_wrap_time_bound
        ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) a)
        ((RustBridge.toSpecSlice RustBridge.toSpecInt_I64) indices)).toNat := by
  unfold Spec.take_wrap_time_bound GeneratedSpec.take_wrap_time_bound
  simp only [RustBridge.toSpecSlice_size, Int.toNat_natCast]

end SpecEquiv
