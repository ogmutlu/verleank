import Aeneas
import NumpyVerified.Types
import NumpyVerified.Funs
import Spec
import SpecEquiv
import TimeM
import TimedFuns

open Aeneas Aeneas.Std Result

private theorem usize_cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  cases System.Platform.numBits_eq <;> simp [*]

private theorem u64_cast_u128_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  decide

private theorem u128_cast_u64_val (x : U128) (h : x.val < 2 ^ 64) :
    (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  simpa [UScalarTy.numBits] using h

private theorem u64_cast_usize_val (x : U64) (h : x.val ≤ Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, *]
  omega

private theorem i64_hcast_u64_val (x : I64) (hx : 0 ≤ x.val) :
    (IScalar.hcast .U64 x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq]
  have hmax : x.val < (2 ^ 64 : Int) := by scalar_tac
  have hmod : x.val % (2 ^ 64 : Int) = x.val := Int.emod_eq_of_lt hx hmax
  simpa using congrArg Int.toNat hmod

private theorem int_bmod_i64_eq (x : Int) (hlo : I64.min ≤ x) (hhi : x ≤ I64.max) :
    Int.bmod x (2 ^ 64) = x := by
  have hmin : I64.min = -9223372036854775808 := I64.min_eq
  have hmax : I64.max = 9223372036854775807 := I64.max_eq
  rw [hmin] at hlo
  rw [hmax] at hhi
  rw [Int.bmod]
  omega

private theorem u64_ge_val {a b : U64} (h : a ≥ b) : b.val ≤ a.val := by scalar_tac

private theorem u64_not_ge_val {a b : U64} (h : ¬ (a ≥ b)) : a.val < b.val := by scalar_tac

private theorem fmod_nonneg_toNat (x : Int) (n : Nat) (hx : 0 ≤ x) (hn : 0 < n) :
    (Int.fmod x (n : Int)).toNat = x.toNat % n := by
  rw [Int.fmod_eq_emod_of_nonneg x (by omega : (0 : Int) ≤ n)]
  have hx' : x = (x.toNat : Int) := by omega
  conv_lhs => rw [hx']
  norm_cast

private theorem fmod_neg_toNat (x : Int) (n : Nat) (hx : x < 0) (hn : 0 < n) :
    (Int.fmod x (n : Int)).toNat = if (-x).toNat % n = 0 then 0 else n - (-x).toNat % n := by
  rw [Int.fmod_eq_emod_of_nonneg x (by omega : (0 : Int) ≤ n)]
  set m := (-x).toNat
  have hm : x = -(m : Int) := by omega
  have hnat : n * (m / n) + m % n = m := Nat.div_add_mod m n
  have hrem_lt : m % n < n := Nat.mod_lt m hn
  have hnat_int : (n : Int) * ((m / n : Nat) : Int) + ((m % n : Nat) : Int) = (m : Int) := by
    exact_mod_cast hnat
  split_ifs with hzero
  · have hmul : x = (n : Int) * (-((m / n : Nat) : Int)) := by
      have : ((m % n : Nat) : Int) = 0 := by exact_mod_cast hzero
      linarith
    rw [hmul, Int.mul_emod_right]
    rfl
  · have hsub : x = (n : Int) * (-((m / n : Nat) : Int) - 1) + ((n - m % n : Nat) : Int) := by
      have hcast_sub : ((n - m % n : Nat) : Int) = (n : Int) - ((m % n : Nat) : Int) := by omega
      linarith
    have hge' : 0 ≤ ((n - m % n : Nat) : Int) := by omega
    have hlt' : ((n - m % n : Nat) : Int) < (n : Int) := by omega
    have heq : x % (n : Int) = ((n - m % n : Nat) : Int) := by
      calc
        x % (n : Int) = ((n : Int) * (-((m / n : Nat) : Int) - 1) + ((n - m % n : Nat) : Int)) % (n : Int) := by rw [hsub]
        _ = ((n - m % n : Nat) : Int) % (n : Int) := Int.mul_add_emod_self_left _ _ _
        _ = ((n - m % n : Nat) : Int) := Int.emod_eq_of_lt hge' hlt'
    rw [heq]
    omega

private theorem fdiv_nonneg_toNat (a : Int) (b : Nat) (ha : 0 ≤ a) (hb : 0 < b) :
    Int.fdiv a (b : Int) = ((a.toNat / b : Nat) : Int) := by
  rw [Int.fdiv_eq_ediv_of_nonneg a (by omega : (0 : Int) ≤ b)]
  have ha' : a = (a.toNat : Int) := by omega
  conv_lhs => rw [ha']
  norm_cast

private theorem barrett_inv_spec (n64 : U64) (hn_pos : 0 < n64.val) :
    (if n64 > 1#u64 then
      do
      let i ← lift (UScalar.cast .U128 n64)
      let i1 ← 18446744073709551616#u128 / i
      ok (UScalar.cast .U64 i1)
    else ok 0#u64)
    ⦃ inv => n64.val > 1 → inv.val = (2 ^ 64) / n64.val ⦄ := by
  split
  · rename_i hgt
    have hn_gt : n64.val > 1 := by scalar_tac
    step
    have hi_val : i.val = n64.val := by rw [i_post, u64_cast_u128_val]
    step
    have hi1_val : i1.val = (2 ^ 64) / n64.val := by
      rw [i1_post, hi_val]
      rfl
    have hi1_lt : i1.val < 2 ^ 64 := by
      rw [hi1_val]
      exact Nat.div_lt_self (by positivity) hn_gt
    intro _
    rw [u128_cast_u64_val i1 hi1_lt, hi1_val]
  · rename_i hle
    simp only [WP.spec_ok]
    intro hgt
    scalar_tac

private theorem fast_rem_u64_spec (u n inv : U64)
    (hn : 0 < n.val)
    (hinv : n.val > 1 → inv.val = (2 ^ 64) / n.val) :
    NumpyVerified.fast_rem_u64 u n inv ⦃ r => r.val = u.val % n.val ∧ r.val < n.val ⦄ := by
  unfold NumpyVerified.fast_rem_u64
  split
  · rename_i hn1
    simp only [WP.spec_ok]
    have hnv : n.val = 1 := by rw [hn1]; rfl
    rw [hnv]
    change 0 = u.val % 1 ∧ 0 < 1
    omega
  · rename_i hn_ne
    have hn_gt : n.val > 1 := by
      have : n.val ≠ 1 := by
        intro h
        apply hn_ne
        exact UScalar.eq_of_val_eq h
      omega
    have hinv_eq : inv.val = (2 ^ 64) / n.val := hinv hn_gt
    have hu_lt : u.val < 2 ^ 64 := u.hBounds
    have hinv_lt : inv.val < 2 ^ 64 := inv.hBounds
    step
    have hi_val : i.val = u.val := by rw [i_post, u64_cast_u128_val]
    step
    have hi1_val : i1.val = inv.val := by rw [i1_post, u64_cast_u128_val]
    have hmul_le : i.val * i1.val ≤ U128.max := by
      have hmax : U128.max = 2 ^ 128 - 1 := U128.max_eq
      have hprod : u.val * inv.val < (2 ^ 64) * (2 ^ 64) := Nat.mul_lt_mul'' hu_lt hinv_lt
      rw [hi_val, hi1_val, hmax]
      omega
    step
    have hi2_val : i2.val = u.val * inv.val := by rw [i2_post, hi_val, hi1_val]
    step
    have hi3_val : i3.val = (u.val * inv.val) / (2 ^ 64) := by
      rw [i3_post, hi2_val]
      rfl
    have hi3_lt : i3.val < 2 ^ 64 := by
      rw [hi3_val]
      have hprod : u.val * inv.val < (2 ^ 64) * (2 ^ 64) := Nat.mul_lt_mul'' hu_lt hinv_lt
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 64)).2 hprod
    step
    have hq_val : q.val = (u.val * inv.val) / (2 ^ 64) := by
      rw [q_post, u128_cast_u64_val i3 hi3_lt, hi3_val]
    -- Barrett lower bound: q * n ≤ u
    have hinv_mul_le : inv.val * n.val ≤ 2 ^ 64 := by
      rw [hinv_eq]
      exact Nat.div_mul_le_self (2 ^ 64) n.val
    have hq_mul_le : q.val * (2 ^ 64) ≤ u.val * inv.val := by
      rw [hq_val]
      exact Nat.div_mul_le_self (u.val * inv.val) (2 ^ 64)
    have hqn_le_u : q.val * n.val ≤ u.val := by
      have h1 : q.val * n.val * (2 ^ 64) ≤ u.val * (2 ^ 64) := by
        calc
          q.val * n.val * (2 ^ 64) = (q.val * (2 ^ 64)) * n.val := by ring
          _ ≤ (u.val * inv.val) * n.val := Nat.mul_le_mul_right n.val hq_mul_le
          _ = u.val * (inv.val * n.val) := by ring
          _ ≤ u.val * (2 ^ 64) := Nat.mul_le_mul_left u.val hinv_mul_le
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    have hqn_max : q.val * n.val ≤ U64.max := by
      have hu_le : u.val ≤ U64.max := by scalar_tac
      omega
    step
    have hi4_val : i4.val = q.val * n.val := i4_post
    step
    have hr_val : r.val = u.val - q.val * n.val := by rw [r_post, hi4_val]
    have hu_decomp : u.val = n.val * q.val + r.val := by
      have : q.val * n.val = n.val * q.val := Nat.mul_comm _ _
      omega
    -- Barrett upper bound: r < 2 * n
    have hpow_lt : 2 ^ 64 < (inv.val + 1) * n.val := by
      have hdm := Nat.div_add_mod (2 ^ 64) n.val
      have hml := Nat.mod_lt (2 ^ 64) hn
      rw [← hinv_eq] at hdm
      nlinarith
    have hprod_lt : u.val * inv.val < (q.val + 1) * (2 ^ 64) := by
      have hdm := Nat.div_add_mod (u.val * inv.val) (2 ^ 64)
      have hml := Nat.mod_lt (u.val * inv.val) (by positivity : 0 < 2 ^ 64)
      rw [← hq_val] at hdm
      nlinarith
    have hr_lt_2n : r.val < 2 * n.val := by
      have h1 : u.val * (2 ^ 64) < (q.val + 2) * n.val * (2 ^ 64) := by
        have hstep1 : u.val * (2 ^ 64) ≤ u.val * ((inv.val + 1) * n.val) :=
          Nat.mul_le_mul_left u.val (Nat.le_of_lt hpow_lt)
        have hstep2 : (u.val * inv.val) * n.val < ((q.val + 1) * (2 ^ 64)) * n.val :=
          Nat.mul_lt_mul_of_pos_right hprod_lt hn
        have hstep3 : u.val * n.val < (2 ^ 64) * n.val :=
          Nat.mul_lt_mul_of_pos_right hu_lt hn
        have heq1 : u.val * ((inv.val + 1) * n.val) = (u.val * inv.val) * n.val + u.val * n.val := by ring
        have heq2 : ((q.val + 1) * (2 ^ 64)) * n.val + (2 ^ 64) * n.val = (q.val + 2) * n.val * (2 ^ 64) := by ring
        omega
      have hu_lt_q2 : u.val < (q.val + 2) * n.val :=
        Nat.lt_of_mul_lt_mul_right h1
      have : (q.val + 2) * n.val = q.val * n.val + 2 * n.val := by ring
      omega
    split
    · rename_i hr_ge
      have hnr : n.val ≤ r.val := u64_ge_val hr_ge
      step as ⟨r1, hr1⟩
      have hr1_lt : r1.val < n.val := by omega
      have hu_decomp2 : u.val = n.val * (q.val + 1) + r1.val := by
        have : n.val * (q.val + 1) = n.val * q.val + n.val := by ring
        omega
      refine ⟨?_, hr1_lt⟩
      rw [hu_decomp2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
    · rename_i hr_lt_b
      have hr_lt : r.val < n.val := u64_not_ge_val hr_lt_b
      simp only [WP.spec_ok]
      refine ⟨?_, hr_lt⟩
      rw [hu_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]

private theorem i64_to_ordered_u64_spec (x : I64) :
    NumpyVerified.i64_to_ordered_u64 x ⦃ u => (u.val : Int) = x.val + 9223372036854775808 ⦄ := by
  unfold NumpyVerified.i64_to_ordered_u64
  split
  · rename_i hge
    have hx : 0 ≤ x.val := by scalar_tac
    step
    have hi : i.val = x.val.toNat := by rw [i_post, i64_hcast_u64_val x hx]
    step
    · scalar_tac
    · scalar_tac
  · rename_i hlt
    have hx : x.val < 0 := by scalar_tac
    step
    step
    step
    have hi1_nn : 0 ≤ i1.val := by scalar_tac
    have hi2 : i2.val = i1.val.toNat := by rw [i2_post, i64_hcast_u64_val i1 hi1_nn]
    step
    · scalar_tac
    step
    · scalar_tac
    · scalar_tac

private def TakeWrapInv (a indices : Slice I64) (st : alloc.vec.Vec I64 × Usize) : Prop :=
  st.2.val ≤ indices.length ∧
  st.1.length = indices.length ∧
  ∀ j : Nat, j < st.2.val →
    (st.1.val[j]?).map IScalar.val =
      (a.val[(Int.fmod (((indices.val[j]?).map IScalar.val).getD 0) (a.length : Int)).toNat]?).map IScalar.val

private theorem take_wrap_loop_body_spec
    (a indices : Slice I64) (n : Usize) (n64 inv : U64) (m : Usize)
    (hn_pos : 0 < a.length)
    (hn : n.val = a.length)
    (hn64 : n64.val = a.length)
    (hinv : a.length > 1 → inv.val = (2 ^ 64) / a.length)
    (hm : m.val = indices.length)
    (st : alloc.vec.Vec I64 × Usize)
    (hInv : TakeWrapInv a indices st) :
    NumpyVerified.take_wrap_loop.body a indices n n64 inv m st.1 st.2 ⦃ cf =>
      match cf with
      | .cont st' => TakeWrapInv a indices st' ∧ (indices.length - st'.2.val) < (indices.length - st.2.val)
      | .done out => TakeWrapInv a indices (out, m) ⦄ := by
  rcases st with ⟨out, k⟩
  rcases hInv with ⟨hk_le, hout_len, hElems⟩
  dsimp only at hk_le hout_len hElems ⊢
  have hn64_pos : 0 < n64.val := by omega
  have hinv' : n64.val > 1 → inv.val = (2 ^ 64) / n64.val := by
    rw [hn64]
    exact hinv
  unfold NumpyVerified.take_wrap_loop.body
  split
  · rename_i hlt
    have hk_lt : k.val < indices.length := by scalar_tac
    have hidx_step := Slice.index_usize_spec indices k (by scalar_tac)
    step with hidx_step as ⟨idx, hidx_eq⟩
    have hwrapped :
        (if idx >= 0#i64 then
          do
          let u ← lift (IScalar.hcast .U64 idx)
          if u < n64 then ok (UScalar.cast .Usize u)
          else
            let i ← NumpyVerified.fast_rem_u64 u n64 inv
            ok (UScalar.cast .Usize i)
        else
          do
          let i ← idx + 1#i64
          let i1 ← -. i
          let i2 ← lift (IScalar.hcast .U64 i1)
          let mag ← i2 + 1#u64
          if mag <= n64 then
            let i3 ← n64 - mag
            ok (UScalar.cast .Usize i3)
          else
            let rem ← NumpyVerified.fast_rem_u64 mag n64 inv
            if rem = 0#u64 then ok 0#usize
            else
              let i3 ← n64 - rem
              ok (UScalar.cast .Usize i3))
        ⦃ wrapped =>
            wrapped.val = (Int.fmod idx.val (a.length : Int)).toNat ∧ wrapped.val < a.length ⦄ := by
      split
      · rename_i hge
        have h0 : 0 ≤ idx.val := by scalar_tac
        step
        have hu_val : u.val = idx.val.toNat := by rw [u_post, i64_hcast_u64_val idx h0]
        split
        · rename_i hu_lt_b
          simp only [WP.spec_ok]
          have hu_lt : u.val < a.length := by scalar_tac
          have ha_le : a.length ≤ Usize.max := a.property
          have hcast : (UScalar.cast .Usize u).val = u.val :=
            u64_cast_usize_val u (by omega)
          rw [fmod_nonneg_toNat idx.val a.length h0 hn_pos, hcast, ← hu_val, Nat.mod_eq_of_lt hu_lt]
          exact ⟨rfl, hu_lt⟩
        · rename_i hu_ge_b
          step with fast_rem_u64_spec u n64 inv hn64_pos hinv' as ⟨i, hi_mod, hi_lt⟩
          have hi_lt' : i.val < a.length := by omega
          have ha_le : a.length ≤ Usize.max := a.property
          have hcast : (UScalar.cast .Usize i).val = i.val :=
            u64_cast_usize_val i (by omega)
          rw [fmod_nonneg_toNat idx.val a.length h0 hn_pos, hcast, hi_mod, hu_val, hn64]
          exact ⟨rfl, Nat.mod_lt _ hn_pos⟩
      · rename_i hlt0
        have hneg : idx.val < 0 := by scalar_tac
        step
        step
        step
        have hi1_nn : 0 ≤ i1.val := by scalar_tac
        have hi2_val : i2.val = i1.val.toNat := by rw [i2_post, i64_hcast_u64_val i1 hi1_nn]
        step
        · scalar_tac
        have hmag_eq : mag.val = (-idx.val).toNat := by scalar_tac
        have hmag_pos : 0 < mag.val := by omega
        split
        · rename_i hmag_le_b
          have hmag_le : mag.val ≤ n64.val := by scalar_tac
          step
          have ha_le : a.length ≤ Usize.max := a.property
          have hi3_lt : i3.val < a.length := by omega
          have hcast : (UScalar.cast .Usize i3).val = i3.val :=
            u64_cast_usize_val i3 (by omega)
          rw [fmod_neg_toNat idx.val a.length hneg hn_pos, hcast, i3_post, hn64, ← hmag_eq]
          by_cases hmag_eq_n : mag.val = a.length
          · rw [hmag_eq_n, Nat.mod_self]
            simp [hn_pos]
          · have hmag_lt_n : mag.val < a.length := by omega
            have hmod_eq : mag.val % a.length = mag.val := Nat.mod_eq_of_lt hmag_lt_n
            have hmag_nz : mag.val ≠ 0 := by omega
            simp only [hmod_eq, hmag_nz, ↓reduceIte]
            exact ⟨trivial, by omega⟩
        · rename_i hmag_gt_b
          step with fast_rem_u64_spec mag n64 inv hn64_pos hinv' as ⟨rem, hrem_mod, hrem_lt⟩
          have hrem_eq : rem.val = (-idx.val).toNat % a.length := by
            rw [hrem_mod, hmag_eq, hn64]
          split
          · rename_i hrem0
            simp only [WP.spec_ok]
            have hrem_zero : (-idx.val).toNat % a.length = 0 := by
              rw [← hrem_eq, hrem0]; rfl
            rw [fmod_neg_toNat idx.val a.length hneg hn_pos]
            simp only [hrem_zero, ↓reduceIte]
            exact ⟨rfl, hn_pos⟩
          · rename_i hrem_ne
            have hrem_nz : (-idx.val).toNat % a.length ≠ 0 := by
              intro hcontr
              apply hrem_ne
              apply UScalar.eq_of_val_eq
              simpa [hrem_eq] using hcontr
            have hrem_lt' : rem.val < a.length := by omega
            step
            have ha_le : a.length ≤ Usize.max := a.property
            have hi3_lt : i3.val < a.length := by omega
            have hcast : (UScalar.cast .Usize i3).val = i3.val :=
              u64_cast_usize_val i3 (by omega)
            rw [fmod_neg_toNat idx.val a.length hneg hn_pos]
            simp only [hrem_nz, ↓reduceIte]
            rw [hcast, i3_post, hn64, hrem_eq]
            exact ⟨rfl, by omega⟩
    step with hwrapped as ⟨wrapped, hwrap_eq, hwrap_lt⟩
    have hval :
        (if wrapped < n then Slice.index_usize a wrapped else ok 0#i64)
        ⦃ i => i = a.val[wrapped.val] ⦄ := by
      split
      · exact Slice.index_usize_spec a wrapped hwrap_lt
      · rename_i hge
        exfalso
        scalar_tac
    step with hval as ⟨i, hi_eq⟩
    have hk_out : k.val < out.length := by omega
    step
    step
    have hout1_len : (index_mut_back i).length = indices.length := by
      rw [index_mut_back_post, alloc.vec.Vec.set_length, hout_len]
    refine ⟨⟨by scalar_tac, hout1_len, ?_⟩, by scalar_tac⟩
    intro j hj
    dsimp only at hj ⊢
    have hj_lt : j < k.val + 1 := by scalar_tac
    have hset_val : (index_mut_back i).val = out.val.set k.val i := by
      rw [index_mut_back_post]
      simp [alloc.vec.Vec.set]
    rw [hset_val]
    by_cases hjk : j < k.val
    · rw [List.getElem?_set_ne (by omega : k.val ≠ j)]
      exact hElems j hjk
    · have hjeq : j = k.val := by omega
      subst hjeq
      have hk_val_out : k.val < out.val.length := by
        simpa [alloc.vec.Vec.length] using hk_out
      rw [List.getElem?_set_self hk_val_out]
      simp only [Option.map_some]
      have hidx_get : indices.val[k.val]? = some idx := by
        rw [List.getElem?_eq_getElem hk_lt, hidx_eq]
      have ha_get : a.val[(Int.fmod idx.val (a.length : Int)).toNat]? = some i := by
        rw [← hwrap_eq, List.getElem?_eq_getElem hwrap_lt, hi_eq]
      rw [hidx_get]
      simp only [Option.map_some, Option.getD_some]
      rw [ha_get]
      rfl
  · rename_i hge
    have hkm : k.val = m.val := by scalar_tac
    simp only [WP.spec_ok]
    dsimp only [TakeWrapInv]
    refine ⟨by omega, hout_len, ?_⟩
    intro j hj
    exact hElems j (by omega)

theorem take_wrap_correct (a : Slice I64) (indices : Slice I64)
    (h_pre : Spec.take_wrap_pre a indices) :
    NumpyVerified.take_wrap a indices ⦃ res => Spec.take_wrap_post a indices res ⦄ := by
  unfold Spec.take_wrap_pre Spec.take_wrap_post at *
  have hn_pos : 0 < a.length := h_pre
  unfold NumpyVerified.take_wrap NumpyVerified.take_wrap_loop
  step as ⟨n64, n64_post⟩
  have hn : a.len.val = a.length := rfl
  have hn64 : n64.val = a.length := by
    rw [n64_post, usize_cast_u64_val]
    rfl
  step with barrett_inv_spec n64 (by omega) as ⟨inv, hinv⟩
  have hinv' : a.length > 1 → inv.val = (2 ^ 64) / a.length := by
    rw [← hn64]
    exact hinv
  have hm : indices.len.val = indices.length := rfl
  have hfrom := alloc.vec.from_elem_global_spec core.clone.CloneI64 0#i64 indices.len rfl
  step with hfrom as ⟨out0, _, hout0_len⟩
  have hloop := loop.spec_decr_nat
    (fun (st : alloc.vec.Vec I64 × Usize) => indices.length - st.2.val)
    (TakeWrapInv a indices)
    (fun out => TakeWrapInv a indices (out, indices.len))
    (fun st => NumpyVerified.take_wrap_loop.body a indices a.len n64 inv indices.len st.1 st.2)
    (out0, 0#usize)
    (fun st hInv => WP.spec_mono (take_wrap_loop_body_spec a indices a.len n64 inv indices.len hn_pos hn hn64 hinv' hm st hInv)
      (fun cf h => by cases cf <;> exact h))
    ⟨Nat.zero_le _, by simpa [hm] using hout0_len, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  step with hloop as ⟨res, hres⟩
  rcases hres with ⟨hres_le, hres_len, hres_elems⟩
  dsimp only at hres_le hres_len hres_elems
  refine ⟨hres_len, fun k hk => ?_⟩
  have hk_idx : k < indices.length := hk
  have helem := hres_elems k hk_idx
  rw [List.getElem?_eq_getElem hk] at helem
  simp only [Option.map_some, Option.getD_some] at helem
  cases h1 : res.val[k]? <;> cases h2 : a.val[(Int.fmod indices.val[k].val (a.length : Int)).toNat]? <;>
    simp only [h1, h2, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at helem ⊢
  exact IScalar.eq_of_val_eq helem

theorem take_wrap_time_bound (a : Slice I64) (indices : Slice I64)
    (h_pre : Spec.take_wrap_pre a indices) :
    NumpyVerified.Timed.take_wrap (Spec.take_wrap_time_bound a indices + 1) a indices ⦃ tm =>
      tm.time ≤ Spec.take_wrap_time_bound a indices ⦄ := by
  unfold Spec.take_wrap_pre Spec.take_wrap_time_bound at *
  have hn_pos : 0 < a.length := h_pre
  unfold NumpyVerified.Timed.take_wrap NumpyVerified.Timed.take_wrap_loop
  step as ⟨n64, n64_post⟩
  have hn : a.len.val = a.length := rfl
  have hn64 : n64.val = a.length := by
    rw [n64_post, usize_cast_u64_val]
    rfl
  step with barrett_inv_spec n64 (by omega) as ⟨inv, hinv⟩
  have hinv' : a.length > 1 → inv.val = (2 ^ 64) / a.length := by
    rw [← hn64]
    exact hinv
  have hm : indices.len.val = indices.length := rfl
  have hfrom := alloc.vec.from_elem_global_spec core.clone.CloneI64 0#i64 indices.len rfl
  step with hfrom as ⟨out0, _, hout0_len⟩
  have hloop := TimeM.loopIter_spec_decr
    (fun (st : alloc.vec.Vec I64 × Usize) => NumpyVerified.take_wrap_loop.body a indices a.len n64 inv indices.len st.1 st.2)
    (fun (st : alloc.vec.Vec I64 × Usize) => indices.length - st.2.val)
    (TakeWrapInv a indices)
    (fun out => TakeWrapInv a indices (out, indices.len))
    (fun st hInv => WP.spec_mono (take_wrap_loop_body_spec a indices a.len n64 inv indices.len hn_pos hn hn64 hinv' hm st hInv)
      (fun cf h => by cases cf <;> exact h))
    (indices.length + 1)
    (out0, 0#usize)
    ⟨Nat.zero_le _, by simpa [hm] using hout0_len, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (by omega)
  step with hloop as ⟨tm, _, htime⟩
  exact le_trans htime (Nat.sub_le _ _)

private def ArangeInv (start step : I64) (count : Usize) (st : alloc.vec.Vec I64 × I64 × Usize) : Prop :=
  st.2.2.val ≤ count.val ∧
  st.1.length = count.val ∧
  (st.2.2.val < count.val → st.2.1.val = start.val + (st.2.2.val : Int) * step.val) ∧
  (∀ j : Nat, j < st.2.2.val → (st.1.val[j]?).map IScalar.val = some (start.val + (j : Int) * step.val))

private theorem arange_elem_in_i64_bounds
    (start stop step : I64) (k : Nat)
    (_hstep : step.val ≠ 0)
    (hk : (k : Int) < Spec.arangeLen start.val stop.val step.val) :
    I64.min ≤ start.val + (k : Int) * step.val ∧ start.val + (k : Int) * step.val ≤ I64.max := by
  have hstart_lo : I64.min ≤ start.val := by scalar_tac
  have hstart_hi : start.val ≤ I64.max := by scalar_tac
  have hstop_lo : I64.min ≤ stop.val := by scalar_tac
  have hstop_hi : stop.val ≤ I64.max := by scalar_tac
  unfold Spec.arangeLen at hk
  by_cases hpos : step.val > 0
  · simp only [hpos, ↓reduceIte] at hk
    by_cases hge : start.val ≥ stop.val
    · simp only [hge, ↓reduceIte] at hk; omega
    · simp only [hge, ↓reduceIte] at hk
      have hdist_nn : 0 ≤ stop.val - start.val - 1 := by omega
      have hstep_pos : 0 < step.val.toNat := by omega
      have hstep_cast : (step.val.toNat : Int) = step.val := by omega
      have hfdiv := fdiv_nonneg_toNat (stop.val - start.val - 1) step.val.toNat hdist_nn hstep_pos
      rw [hstep_cast] at hfdiv
      rw [hfdiv] at hk
      have hk_le : k ≤ (stop.val - start.val - 1).toNat / step.val.toNat := by omega
      have hmul_nat : k * step.val.toNat ≤ (stop.val - start.val - 1).toNat :=
        Nat.le_trans (Nat.mul_le_mul_right step.val.toNat hk_le) (Nat.div_mul_le_self _ _)
      have hmul_int : (k : Int) * step.val ≤ stop.val - start.val - 1 := by
        have h1 : ((k * step.val.toNat : Nat) : Int) ≤ (((stop.val - start.val - 1).toNat : Nat) : Int) := by
          exact_mod_cast hmul_nat
        push_cast at h1
        rw [hstep_cast] at h1
        omega
      have hmul_nn : 0 ≤ (k : Int) * step.val := by nlinarith
      omega
  · have hneg : step.val < 0 := by omega
    simp only [hpos, hneg, ↓reduceIte] at hk
    by_cases hle : start.val ≤ stop.val
    · simp only [hle, ↓reduceIte] at hk; omega
    · simp only [hle, ↓reduceIte] at hk
      have hdist_nn : 0 ≤ start.val - stop.val - 1 := by omega
      have hstep_pos : 0 < (-step.val).toNat := by omega
      have hstep_cast : ((-step.val).toNat : Int) = -step.val := by omega
      have hfdiv := fdiv_nonneg_toNat (start.val - stop.val - 1) (-step.val).toNat hdist_nn hstep_pos
      rw [hstep_cast] at hfdiv
      rw [hfdiv] at hk
      have hk_le : k ≤ (start.val - stop.val - 1).toNat / (-step.val).toNat := by omega
      have hmul_nat : k * (-step.val).toNat ≤ (start.val - stop.val - 1).toNat :=
        Nat.le_trans (Nat.mul_le_mul_right (-step.val).toNat hk_le) (Nat.div_mul_le_self _ _)
      have hmul_int : (k : Int) * (-step.val) ≤ start.val - stop.val - 1 := by
        have h1 : ((k * (-step.val).toNat : Nat) : Int) ≤ (((start.val - stop.val - 1).toNat : Nat) : Int) := by
          exact_mod_cast hmul_nat
        push_cast at h1
        rw [hstep_cast] at h1
        omega
      have hmul_nn : 0 ≤ (k : Int) * (-step.val) := by nlinarith
      have hmul_neg : (k : Int) * step.val = -((k : Int) * (-step.val)) := by ring
      omega

private theorem arange_count_spec
    (start stop step : I64) (max_len : Usize)
    (hstep : step.val ≠ 0)
    (hlen_le : Spec.arangeLen start.val stop.val step.val ≤ (max_len.val : Int)) :
    (if step > 0#i64 then
      if start >= stop then ok 0#u64
      else do
        let i ← NumpyVerified.i64_to_ordered_u64 stop
        let i1 ← NumpyVerified.i64_to_ordered_u64 start
        let dist ← i - i1
        let abs_step ← lift (IScalar.hcast .U64 step)
        let i2 ← dist - 1#u64
        let i3 ← i2 / abs_step
        1#u64 + i3
    else
      if start <= stop then ok 0#u64
      else do
        let i ← NumpyVerified.i64_to_ordered_u64 start
        let i1 ← NumpyVerified.i64_to_ordered_u64 stop
        let dist ← i - i1
        let i2 ← step + 1#i64
        let i3 ← -. i2
        let i4 ← lift (IScalar.hcast .U64 i3)
        let abs_step ← i4 + 1#u64
        let i5 ← dist - 1#u64
        let i6 ← i5 / abs_step
        1#u64 + i6)
    ⦃ count_u64 =>
        (count_u64.val : Int) = Spec.arangeLen start.val stop.val step.val ∧
        count_u64.val ≤ max_len.val ⦄ := by
  unfold Spec.arangeLen at hlen_le ⊢
  split
  · rename_i hpos
    have hpos' : step.val > 0 := by scalar_tac
    simp only [hpos', ↓reduceIte] at hlen_le ⊢
    split
    · rename_i hge
      have hge' : start.val ≥ stop.val := by scalar_tac
      simp only [hge', ↓reduceIte] at hlen_le ⊢
      simp only [WP.spec_ok]
      scalar_tac
    · rename_i hlt
      have hge' : ¬ (start.val ≥ stop.val) := by scalar_tac
      simp only [hge', ↓reduceIte] at hlen_le ⊢
      step with i64_to_ordered_u64_spec stop as ⟨i, hi⟩
      step with i64_to_ordered_u64_spec start as ⟨i1, hi1⟩
      step
      step
      have habs_eq : abs_step.val = step.val.toNat := by
        rw [abs_step_post, i64_hcast_u64_val step (by omega)]
      step
      step
      have hdist_eq : (dist.val : Int) = stop.val - start.val := by scalar_tac
      have hdist_nn : 0 ≤ stop.val - start.val - 1 := by omega
      have hstep_pos : 0 < step.val.toNat := by omega
      have hstep_cast : (step.val.toNat : Int) = step.val := by omega
      have hfdiv := fdiv_nonneg_toNat (stop.val - start.val - 1) step.val.toNat hdist_nn hstep_pos
      rw [hstep_cast] at hfdiv
      rw [hfdiv] at hlen_le ⊢
      have hi2_eq : i2.val = (stop.val - start.val - 1).toNat := by omega
      have hi3_eq : i3.val = (stop.val - start.val - 1).toNat / step.val.toNat := by
        rw [i3_post, hi2_eq, habs_eq]
      have hi3_le : i3.val ≤ i2.val := by
        rw [i3_post]
        exact Nat.div_le_self _ _
      have hi2_lt_max : i2.val < U64.max := by
        have hdist_le : dist.val ≤ 18446744073709551615 := Nat.le_sub_one_of_lt dist.hBounds
        have hmax_eq : U64.max = 18446744073709551615 := U64.max_eq
        omega
      step
      omega
  · rename_i hnpos
    have hneg : step.val < 0 := by scalar_tac
    have hpos' : ¬ (step.val > 0) := by omega
    simp only [hpos', hneg, ↓reduceIte] at hlen_le ⊢
    split
    · rename_i hle
      have hle' : start.val ≤ stop.val := by scalar_tac
      simp only [hle', ↓reduceIte] at hlen_le ⊢
      simp only [WP.spec_ok]
      scalar_tac
    · rename_i hgt
      have hle' : ¬ (start.val ≤ stop.val) := by scalar_tac
      simp only [hle', ↓reduceIte] at hlen_le ⊢
      step with i64_to_ordered_u64_spec start as ⟨i, hi⟩
      step with i64_to_ordered_u64_spec stop as ⟨i1, hi1⟩
      step
      step
      step
      step
      have hi3_nn : 0 ≤ i3.val := by scalar_tac
      have hi4_eq : i4.val = i3.val.toNat := by rw [i4_post, i64_hcast_u64_val i3 hi3_nn]
      step
      · scalar_tac
      have habs_eq : abs_step.val = (-step.val).toNat := by scalar_tac
      step
      step
      have hdist_eq : (dist.val : Int) = start.val - stop.val := by scalar_tac
      have hdist_nn : 0 ≤ start.val - stop.val - 1 := by omega
      have hstep_pos : 0 < (-step.val).toNat := by omega
      have hstep_cast : ((-step.val).toNat : Int) = -step.val := by omega
      have hfdiv := fdiv_nonneg_toNat (start.val - stop.val - 1) (-step.val).toNat hdist_nn hstep_pos
      rw [hstep_cast] at hfdiv
      rw [hfdiv] at hlen_le ⊢
      have hi5_eq : i5.val = (start.val - stop.val - 1).toNat := by omega
      have hi6_eq : i6.val = (start.val - stop.val - 1).toNat / (-step.val).toNat := by
        rw [i6_post, hi5_eq, habs_eq]
      have hi6_le : i6.val ≤ i5.val := by
        rw [i6_post]
        exact Nat.div_le_self _ _
      have hi5_lt_max : i5.val < U64.max := by
        have hdist_le : dist.val ≤ 18446744073709551615 := Nat.le_sub_one_of_lt dist.hBounds
        have hmax_eq : U64.max = 18446744073709551615 := U64.max_eq
        omega
      step
      omega

private theorem arange_i64_loop_body_spec
    (start stop step : I64) (count : Usize)
    (hstep : step.val ≠ 0)
    (hcount : (count.val : Int) = Spec.arangeLen start.val stop.val step.val)
    (st : alloc.vec.Vec I64 × I64 × Usize)
    (hInv : ArangeInv start step count st) :
    NumpyVerified.arange_i64_loop.body step count st.1 st.2.1 st.2.2 ⦃ cf =>
      match cf with
      | .cont st' => ArangeInv start step count st' ∧ (count.val - st'.2.2.val) < (count.val - st.2.2.val)
      | .done out => out.length = count.val ∧ ∀ j : Nat, j < count.val → (out.val[j]?).map IScalar.val = some (start.val + (j : Int) * step.val) ⦄ := by
  rcases st with ⟨out, cur, k⟩
  rcases hInv with ⟨hk_le, hout_len, hcur_eq, hElems⟩
  dsimp only at hk_le hout_len hcur_eq hElems ⊢
  unfold NumpyVerified.arange_i64_loop.body
  split
  · rename_i hlt
    have hk_lt : k.val < count.val := by scalar_tac
    have hk_out : k.val < out.length := by omega
    have hcur_val : cur.val = start.val + (k.val : Int) * step.val := hcur_eq hk_lt
    step
    step
    step
    have hout1_len : (index_mut_back cur).length = count.val := by
      rw [index_mut_back_post, alloc.vec.Vec.set_length, hout_len]
    refine ⟨⟨by scalar_tac, hout1_len, ?_, ?_⟩, by scalar_tac⟩
    · intro hk1_lt_count
      dsimp only at hk1_lt_count ⊢
      have hk1_val : k1.val = k.val + 1 := by scalar_tac
      have hk1_lt : ((k.val + 1 : Nat) : Int) < Spec.arangeLen start.val stop.val step.val := by
        omega
      have hbounds := arange_elem_in_i64_bounds start stop step (k.val + 1) hstep hk1_lt
      have hsum_eq : cur.val + step.val = start.val + ((k.val + 1 : Nat) : Int) * step.val := by
        rw [hcur_val]; push_cast; ring
      rw [hk1_val, cur1_post, core.num.I64.wrapping_add_val_eq, hsum_eq]
      exact int_bmod_i64_eq _ hbounds.1 hbounds.2
    · intro j hj
      dsimp only at hj ⊢
      have hj_lt : j < k.val + 1 := by scalar_tac
      have hset_val : (index_mut_back cur).val = out.val.set k.val cur := by
        rw [index_mut_back_post]
        simp [alloc.vec.Vec.set]
      rw [hset_val]
      by_cases hjk : j < k.val
      · rw [List.getElem?_set_ne (by omega : k.val ≠ j)]
        exact hElems j hjk
      · have hjeq : j = k.val := by omega
        subst hjeq
        have hk_val_out : k.val < out.val.length := by
          simpa [alloc.vec.Vec.length] using hk_out
        rw [List.getElem?_set_self hk_val_out]
        simp only [Option.map_some, hcur_val]
  · rename_i hge
    have hkeq : k.val = count.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hout_len, ?_⟩
    intro j hj
    exact hElems j (by omega)

theorem arange_i64_correct (start : I64) (stop : I64) (step : I64) (_max_len : Usize)
    (h_pre : Spec.arange_i64_pre start stop step _max_len) :
    NumpyVerified.arange_i64 start stop step _max_len ⦃ res =>
      Spec.arange_i64_post start stop step _max_len res ⦄ := by
  unfold Spec.arange_i64_pre Spec.arange_i64_post at *
  rcases h_pre with ⟨hstep, hlen_le⟩
  unfold NumpyVerified.arange_i64 NumpyVerified.arange_i64_loop
  step with arange_count_spec start stop step _max_len hstep hlen_le as ⟨count_u64, hcu_eq, hcu_le⟩
  step as ⟨count, count_post⟩
  have hcount_val : count.val = count_u64.val := by
    rw [count_post]
    exact u64_cast_usize_val count_u64 (by scalar_tac)
  have hcount_eq : (count.val : Int) = Spec.arangeLen start.val stop.val step.val := by
    omega
  have hfrom := alloc.vec.from_elem_global_spec core.clone.CloneI64 0#i64 count rfl
  step with hfrom as ⟨out0, _, hout0_len⟩
  have hloop := loop.spec_decr_nat
    (fun (st : alloc.vec.Vec I64 × I64 × Usize) => count.val - st.2.2.val)
    (ArangeInv start step count)
    (fun out => out.length = count.val ∧ ∀ j : Nat, j < count.val → (out.val[j]?).map IScalar.val = some (start.val + (j : Int) * step.val))
    (fun st => NumpyVerified.arange_i64_loop.body step count st.1 st.2.1 st.2.2)
    (out0, start, 0#usize)
    (fun st hInv => WP.spec_mono (arange_i64_loop_body_spec start stop step count hstep hcount_eq st hInv)
      (fun cf h => by cases cf <;> exact h))
    ⟨Nat.zero_le _, hout0_len, fun _ => by simp, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  step with hloop as ⟨res, hres_len, hres_elems⟩
  refine ⟨by omega, fun k hk => ?_⟩
  have hk_count : k < count.val := by
    have : res.val.length = count.val := by simpa [alloc.vec.Vec.length] using hres_len
    omega
  have helem := hres_elems k hk_count
  rw [List.getElem?_eq_getElem hk] at helem
  simpa only [Option.map_some, Option.some.injEq] using helem

theorem arange_i64_time_bound (start : I64) (stop : I64) (step : I64) (_max_len : Usize)
    (h_pre : Spec.arange_i64_pre start stop step _max_len) :
    NumpyVerified.Timed.arange_i64 (Spec.arange_i64_time_bound start stop step _max_len + 1) start stop step _max_len ⦃ tm =>
      tm.time ≤ Spec.arange_i64_time_bound start stop step _max_len ⦄ := by
  unfold Spec.arange_i64_pre Spec.arange_i64_time_bound at *
  rcases h_pre with ⟨hstep, hlen_le⟩
  unfold NumpyVerified.Timed.arange_i64 NumpyVerified.Timed.arange_i64_loop
  step with arange_count_spec start stop step _max_len hstep hlen_le as ⟨count_u64, hcu_eq, hcu_le⟩
  step as ⟨count, count_post⟩
  have hcount_val : count.val = count_u64.val := by
    rw [count_post]
    exact u64_cast_usize_val count_u64 (by scalar_tac)
  have hcount_eq : (count.val : Int) = Spec.arangeLen start.val stop.val step.val := by
    omega
  have hfrom := alloc.vec.from_elem_global_spec core.clone.CloneI64 0#i64 count rfl
  step with hfrom as ⟨out0, _, hout0_len⟩
  have hloop := TimeM.loopIter_spec_decr
    (fun (st : alloc.vec.Vec I64 × I64 × Usize) => NumpyVerified.arange_i64_loop.body step count st.1 st.2.1 st.2.2)
    (fun (st : alloc.vec.Vec I64 × I64 × Usize) => count.val - st.2.2.val)
    (ArangeInv start step count)
    (fun out => out.length = count.val ∧ ∀ j : Nat, j < count.val → (out.val[j]?).map IScalar.val = some (start.val + (j : Int) * step.val))
    (fun st hInv => WP.spec_mono (arange_i64_loop_body_spec start stop step count hstep hcount_eq st hInv)
      (fun cf h => by cases cf <;> exact h))
    ((Spec.arangeLen start.val stop.val step.val).toNat + 1)
    (out0, start, 0#usize)
    ⟨Nat.zero_le _, hout0_len, fun _ => by simp, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (by omega)
  step with hloop as ⟨tm, _, _, htime⟩
  exact le_trans htime (by omega)
