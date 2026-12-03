import Std.WP
import Benchmarks.PyDivIndexing.Spec
import Benchmarks.PyDivIndexing.Impl

/-!
# Benchmark 5: Safe Floored Division & Negative-Indexing Array Transform — Verification Proof

Demonstrates `PyCompat.Specs` `@[spec]` lemmas dissolving `pyGet`/`pyDiv`/`pyMod` under `vcgen`,
combined with `SpecCore.Refine` fixed-width `UInt64` bounds lemmas for conditional refinement.
-/

set_option experimental.vcgen true

namespace Benchmarks.PyDivIndexing

open Std.WP SpecCore PyCompat

/-- Dissolve all `PyCompat` error/bounds checks in `pyTransformSpec` via `vcgen` + `@[spec]`. -/
theorem pyTransformSpec_ok (xs : Array Int) (d : Int) (hpos : 0 < xs.size) (hd : d ≠ 0) :
    ⦃ True ⦄
      pyTransformSpec xs d
    ⦃ fun r =>
        r.size = xs.size ∧
        ∀ j (hj : j < r.size) (hjx : j < xs.size),
          r[j] = xs[j].fdiv d + (xs[xs.size - 1]'(by omega)).fmod d ⦄ := by
  unfold pyTransformSpec
  vcgen invariants
  · fun exit (out, i) =>
      i ≤ xs.size ∧
      out.size = i ∧
      (∀ j (hj : j < out.size) (hjx : j < xs.size),
        out[j] = xs[j].fdiv d + (xs[xs.size - 1]'(by omega)).fmod d) ∧
      (exit = true → xs.size ≤ i)
  case vc1 => grind
  case vc2 =>
    refine ⟨Nat.zero_le _, by simp [out], fun j hj _ => by simp [out] at hj, fun h => by cases h⟩
  case vc3 => grind
  case vc4 => grind
  case vc5 => grind
  case vc6 =>
    rename_i _ _ _ out1 i0 mb hinv hlt _ _
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, hle, hsz, hall, _⟩
    refine ⟨?_, by omega, by simp [out, hsz, i], ?_, fun h => by cases h⟩
    · grind
    · intro j hj hjx
      by_cases hj_lt : j < out1.size
      · simp only [out, Array.getElem_push_lt hj_lt]
        exact hall j hj_lt hjx
      · have hj_eq : j = out1.size := by simp [out] at hj; omega
        subst hj_eq
        simp only [out, Array.getElem_push_eq]
        have hneg : (-1 + (xs.size : Int)).toNat = xs.size - 1 := by omega
        simp [hsz, hneg]
  case vc7 => grind
  case vc8 => grind
  case vc9 => grind

/-- Functional specification of the unboxed `UInt64` kernel. -/
theorem fastTransformU64M_spec (xs : Array UInt64) (d : UInt64) (hpos : 0 < xs.size) :
    ⦃ True ⦄
      fastTransformU64M xs d
    ⦃ fun r =>
        r.size = xs.size ∧
        ∀ j (hj : j < r.size) (hjx : j < xs.size),
          r[j] = xs[j] / d + xs[xs.size - 1]'(by omega) % d ⦄ := by
  unfold fastTransformU64M
  vcgen invariants
  · fun exit (out, i) =>
      i ≤ xs.size ∧
      out.size = i ∧
      (∀ j (hj : j < out.size) (hjx : j < xs.size),
        out[j] = xs[j] / d + xs[xs.size - 1]'(by omega) % d) ∧
      (exit = true → xs.size ≤ i)
  case vc1 =>
    refine ⟨Nat.zero_le _, by simp [out], fun j hj _ => by simp [out] at hj, fun h => by cases h⟩
  case vc2 => grind
  case vc3 => grind
  case vc4 =>
    rename_i _ _ out1 i0 mb hinv hlt _
    simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢
    rcases hinv with ⟨hmb, hle, hsz, hall, _⟩
    refine ⟨?_, by omega, by simp [out, hsz, i], ?_, fun h => by cases h⟩
    · grind
    · intro j hj hjx
      by_cases hj_lt : j < out1.size
      · simp only [out, Array.getElem_push_lt hj_lt]
        exact hall j hj_lt hjx
      · have hj_eq : j = out1.size := by simp [out] at hj; omega
        subst hj_eq
        simp only [out, Array.getElem_push_eq]
        simp [hsz, rem, tail]
  case vc5 => grind
  case vc6 => grind
  case vc7 => grind
  case vc8 => grind

/-- Main conditional refinement theorem: `fastTransformImpl` matches `pyTransformSpec` on valid inputs. -/
theorem pyTransform_correct (xs : Array Int) (d : Int) (h : pyTransformPre xs d) :
    Except.ok (fastTransformImpl xs d) = pyTransformSpec xs d := by
  rcases h with ⟨hpos, hd_pos, hd_lt, hall⟩
  rcases except_ok_of_triple (pyTransformSpec_ok xs d hpos (by omega)) trivial with
    ⟨res, hrun, hres⟩
  rw [hrun]
  congr 1
  unfold fastTransformImpl fastTransformU64
  dsimp only
  let uxs := xs.map (fun x => UInt64.ofNat x.toNat)
  let du := UInt64.ofNat d.toNat
  change (fastTransformU64M uxs du).run.map (fun u => (u.toNat : Int)) = res
  have huxs_sz : uxs.size = xs.size := Array.size_map ..
  have huxs_pos : 0 < uxs.size := by omega
  have hu_spec :
      (fastTransformU64M uxs du).run.size = uxs.size ∧
      ∀ j (hj : j < (fastTransformU64M uxs du).run.size) (hjx : j < uxs.size),
        (fastTransformU64M uxs du).run[j] = uxs[j] / du + uxs[uxs.size - 1]'(by omega) % du :=
    (fastTransformU64M_spec uxs du huxs_pos).le_wp trivial
  apply Array.ext
  · simp only [Array.size_map, hu_spec.1, huxs_sz, hres.1]
  · intro j hj1 hj2
    have hj_xs : j < xs.size := by omega
    have hj_u : j < (fastTransformU64M uxs du).run.size := by simp at hj1; exact hj1
    have hj_uxs : j < uxs.size := by omega
    rw [hres.2 j hj2 hj_xs]
    simp only [Array.getElem_map, hu_spec.2 j hj_u hj_uxs]
    have hxj_bounds := hall j hj_xs (Nat.zero_le _) hj_xs
    have htail_bounds := hall (xs.size - 1) (by omega) (Nat.zero_le _) (by omega)
    have hdu_nat : du.toNat = d.toNat := uint64_toNat_ofNat_lt (by unfold HalfUInt64 at *; omega)
    have hxj_nat : uxs[j].toNat = xs[j].toNat := by
      simp only [uxs, Array.getElem_map]
      exact uint64_toNat_ofNat_lt (by unfold HalfUInt64 at *; omega)
    have htail_nat : (uxs[uxs.size - 1]'(by omega)).toNat = (xs[xs.size - 1]'(by omega)).toNat := by
      simp only [uxs, Array.getElem_map, huxs_sz]
      exact uint64_toNat_ofNat_lt (by unfold HalfUInt64 at *; omega)
    have hdiv_lt : (uxs[j] / du).toNat < UInt64.size / 2 := by
      rw [UInt64.toNat_div, hxj_nat, hdu_nat]
      have h1 : xs[j].toNat / d.toNat ≤ xs[j].toNat := Nat.div_le_self _ _
      unfold HalfUInt64 at hxj_bounds
      omega
    have hmod_lt : (uxs[uxs.size - 1]'(by omega) % du).toNat < UInt64.size / 2 := by
      rw [UInt64.toNat_mod, hdu_nat]
      have h1 : (uxs[uxs.size - 1]'(by omega)).toNat % d.toNat < d.toNat :=
        Nat.mod_lt _ (by omega)
      unfold HalfUInt64 at hd_lt
      omega
    have hadd_lt : (uxs[j] / du).toNat + (uxs[uxs.size - 1]'(by omega) % du).toNat < UInt64.size := by
      omega
    rw [uint64_toNat_add_of_lt hadd_lt]
    rw [Int.natCast_add, uint64_toInt_div, uint64_toInt_mod, hxj_nat, htail_nat, hdu_nat]
    have hcast_d : (d.toNat : Int) = d := by omega
    have hcast_x : (xs[j].toNat : Int) = xs[j] := by omega
    have hcast_t : ((xs[xs.size - 1]'(by omega)).toNat : Int) = xs[xs.size - 1]'(by omega) := by omega
    rw [hcast_d, hcast_x, hcast_t]

/-- Packaged `SpecCore.Refines` theorem for `PyDivIndexing`. -/
theorem pyTransform_refines :
    SpecCore.Refines (fun p : Array Int × Int => pyTransformPre p.1 p.2)
      (fun p => Except.ok (fastTransformImpl p.1 p.2))
      (fun p => pyTransformSpec p.1 p.2) :=
  fun p hp => pyTransform_correct p.1 p.2 hp

end Benchmarks.PyDivIndexing
