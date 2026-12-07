import Spec
import SpecEquiv
import Impl

open GeneratedTypes

namespace Impl.Proof

/-- `b` agrees with the partial assignment `a` on every variable assigned by `a`. -/
def Extends (a b : Array Bool) : Prop :=
  ∀ i (h : i < a.size), b[i]? = some a[i]

theorem litFalse_not_litTrue {a b : Array Bool} {l : Lit} (hl : litFalse a l = true)
    (hab : Extends a b) : ¬ Spec.LitTrue b l := by
  unfold litFalse at hl
  unfold Spec.LitTrue
  split at hl
  · rename_i h
    have := hab _ h
    grind
  · simp at hl

theorem conflict_sound {cnf : CNF} {a b : Array Bool} (hc : conflict cnf a = true)
    (hab : Extends a b) : ¬ Spec.Satisfies b cnf := by
  intro hs
  unfold conflict at hc
  simp only [Array.any_eq_true', Array.all_eq_true'] at hc
  obtain ⟨c, hc, hall⟩ := hc
  obtain ⟨l, hl, ht⟩ := hs c hc
  exact litFalse_not_litTrue (hall l hl) hab ht

/-- Without conflict, a complete assignment of a well-formed CNF satisfies it. -/
theorem satisfies_of_no_conflict {cnf : CNF} {a : Array Bool} (hwf : Spec.WellFormed cnf)
    (hsize : a.size = cnf.num_vars.toNat) (hc : conflict cnf a = false) :
    Spec.Satisfies a cnf := by
  intro c hcm
  have hnf : ¬ c.all (litFalse a) = true := fun h => by
    have : conflict cnf a = true := Array.any_eq_true'.mpr ⟨c, hcm, h⟩
    simp_all
  simp only [Array.all_eq_true', Classical.not_forall] at hnf
  obtain ⟨l, hl, hf⟩ := hnf
  refine ⟨l, hl, ?_⟩
  obtain ⟨h0, hlt⟩ := hwf.2 c hcm l hl
  have hi : l.var.toNat < a.size := by omega
  unfold litFalse at hf
  unfold Spec.LitTrue
  simp only [hi, dite_true] at hf
  refine ⟨h0, ?_⟩
  simp only [Array.getElem?_eq_getElem hi, Option.some.injEq]
  revert hf
  cases a[l.var.toNat] <;> cases l.neg <;> simp

theorem extends_push {a b : Array Bool} (hab : Extends a b) (hlt : a.size < b.size) :
    Extends (a.push b[a.size]) b := by
  intro i hi
  grind [Extends]

/-- Soundness and completeness of the backtracking search below the partial assignment `a`. -/
theorem search_correct (cnf : CNF) (a : Array Bool) (hwf : Spec.WellFormed cnf)
    (ha : a.size ≤ cnf.num_vars.toNat) :
    match search cnf cnf.num_vars.toNat a with
    | .Sat model => model.size = cnf.num_vars.toNat ∧ Spec.Satisfies model cnf
    | .Unsat => ∀ b : Array Bool, b.size = cnf.num_vars.toNat → Extends a b →
        ¬ Spec.Satisfies b cnf := by
  fun_induction search cnf cnf.num_vars.toNat a with
  | case1 a hc =>
    intro b _ hab
    exact conflict_sound hc hab
  | case2 a _ hlt model hsat ih =>
    have := ih (by simp; omega)
    rw [hsat] at this
    exact this
  | case3 a _ hlt hunsat ihf iht =>
    have hf := ihf (by simp; omega)
    have ht := iht (by simp; omega)
    rw [hunsat] at hf
    split
    · rename_i model hm
      rw [hm] at ht
      exact ht
    · rename_i hm
      rw [hm] at ht
      intro b hb hab
      have hext := extends_push hab (by omega)
      cases hv : b[a.size]'(by omega) <;> rw [hv] at hext
      · exact hf b hb hext
      · exact ht b hb hext
  | case4 a hc hge =>
    refine ⟨by omega, satisfies_of_no_conflict hwf (by omega) (by simpa using hc)⟩

end Impl.Proof

theorem solve_sat_correct (cnf : CNF) (h_pre : Spec.solve_sat_pre cnf) :
    Spec.solve_sat_post cnf (Impl.solve_sat cnf) := by
  have hwf : Spec.WellFormed cnf := h_pre
  have h := Impl.Proof.search_correct cnf (Array.mkEmpty cnf.num_vars.toNat) hwf (by simp)
  unfold Impl.solve_sat Spec.solve_sat_post
  have hn := hwf.1
  split
  · rename_i model hm
    rw [hm] at h
    exact ⟨by omega, h.2⟩
  · rename_i hm
    rw [hm] at h
    intro b hb
    exact h b (by omega) (fun i hi => by simp at hi)

private theorem decodeDimacsGo_wf (num_vars : Int) (xs : List Int)
    (clauses : Array (Array Lit)) (cur : Array Lit)
    (hxs : ∀ x ∈ xs, -num_vars ≤ x ∧ x ≤ num_vars)
    (hcl : ∀ c ∈ clauses, ∀ l ∈ c, 0 ≤ l.var ∧ l.var < num_vars)
    (hcur : ∀ l ∈ cur, 0 ≤ l.var ∧ l.var < num_vars) :
    let r := Spec.decodeDimacsGo xs clauses cur
    (∀ c ∈ r.1, ∀ l ∈ c, 0 ≤ l.var ∧ l.var < num_vars) ∧
    (∀ l ∈ r.2, 0 ≤ l.var ∧ l.var < num_vars) := by
  induction xs generalizing clauses cur with
  | nil => exact ⟨hcl, hcur⟩
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, -num_vars ≤ y ∧ y ≤ num_vars := fun y hy => hxs y (by simp [hy])
    unfold Spec.decodeDimacsGo
    by_cases hx0 : x = 0
    · subst hx0
      simp only [beq_self_eq_true, ↓reduceIte]
      apply ih _ _ hxs'
      · intro c hc l hl
        simp only [Array.mem_push] at hc
        rcases hc with hc | rfl
        · exact hcl c hc l hl
        · exact hcur l hl
      · intro l hl; simp at hl
    · have hne0 : (x == 0) = false := by simp [hx0]
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : x > 0
      · simp only [hpos, ↓reduceIte]
        apply ih _ _ hxs' hcl
        intro l hl
        simp only [Array.mem_push] at hl
        rcases hl with hl | rfl
        · exact hcur l hl
        · dsimp; omega
      · simp only [hpos, ↓reduceIte]
        apply ih _ _ hxs' hcl
        intro l hl
        simp only [Array.mem_push] at hl
        rcases hl with hl | rfl
        · exact hcur l hl
        · dsimp; omega

theorem wellFormed_decodeDimacs {num_vars : Int} {dimacs : Array Int}
    (h : Spec.WellFormedDimacs num_vars dimacs) :
    Spec.WellFormed (Spec.decodeDimacs num_vars dimacs) := by
  rcases h with ⟨hn, hall⟩
  unfold Spec.decodeDimacs Spec.WellFormed
  have hloop := decodeDimacsGo_wf num_vars dimacs.toList #[] #[]
    (fun x hx => hall x (Array.mem_toList_iff.mp hx))
    (fun c hc => by simp at hc)
    (fun l hl => by simp at hl)
  dsimp only
  split
  · refine ⟨hn, ?_⟩
    intro c hc l hl
    simp only [Array.mem_push] at hc
    rcases hc with hc | rfl
    · exact hloop.1 c hc l hl
    · exact hloop.2 l hl
  · exact ⟨hn, hloop.1⟩

theorem solve_dimacs_correct (num_vars : Int) (dimacs : Array Int)
    (h_pre : Spec.solve_dimacs_pre num_vars dimacs) :
    Spec.solve_dimacs_post num_vars dimacs (Impl.solve_dimacs num_vars dimacs) := by
  have hwf_c : Spec.WellFormed (Spec.decodeDimacs num_vars dimacs) :=
    wellFormed_decodeDimacs h_pre
  have hsat_spec : Spec.solve_sat_post (Spec.decodeDimacs num_vars dimacs)
      (Impl.solve_sat (Spec.decodeDimacs num_vars dimacs)) :=
    solve_sat_correct (Spec.decodeDimacs num_vars dimacs) hwf_c
  unfold Impl.solve_dimacs Spec.solve_dimacs_post
  cases hm : Impl.solve_sat (Spec.decodeDimacs num_vars dimacs) with
  | Sat model =>
    right
    rw [hm] at hsat_spec
    exact ⟨model, rfl, hsat_spec⟩
  | Unsat =>
    left
    rw [hm] at hsat_spec
    exact ⟨rfl, hsat_spec⟩
