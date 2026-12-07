import GeneratedSpec
import Spec

/-!
Biconditional (`↔`) equivalence proofs between the idiomatic `Spec` and the locked
`GeneratedSpec`. The imperative `for` loops of `GeneratedSpec` are reduced to `List.any` via
`forIn_early_exit`, then each executable predicate is matched with its `Spec` counterpart.
-/

namespace SpecEquiv

open GeneratedTypes GeneratedSpec

theorem eval_lit_iff (l : Lit) (a : Array Bool) : eval_lit l a = true ↔ Spec.LitTrue a l := by
  unfold eval_lit Spec.LitTrue
  split <;> rename_i h <;> simp at h <;> grind

/-- An early-exit `for` loop returning `some b` on the first hit computes `List.any`. -/
theorem forIn_early_exit {α : Type} (xs : List α) (q : α → Bool) (b : Bool)
    (f : α → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
    (hf : ∀ x s, f x s =
      if q x = true then pure (ForInStep.done (some b, ())) else pure (ForInStep.yield (none, ()))) :
    forIn xs ((none : Option Bool), ()) f = pure ((if xs.any q then some b else none), ()) := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h : q x <;> simp_all

theorem eval_clause_iff (c : Array Lit) (a : Array Bool) :
    eval_clause c a = true ↔ ∃ l ∈ c, Spec.LitTrue a l := by
  unfold eval_clause
  rw [← Array.forIn_toList, forIn_early_exit _ (fun l => eval_lit l a) true _ (fun _ _ => rfl)]
  split <;> simp_all [eval_lit_iff, Array.mem_iff_getElem] <;> grind

theorem eval_cnf_iff (cnf : CNF) (a : Array Bool) :
    eval_cnf cnf a = true ↔ Spec.Satisfies a cnf := by
  unfold eval_cnf
  rw [← Array.forIn_toList,
    forIn_early_exit _ (fun c => !eval_clause c a) false _ (fun _ _ => rfl)]
  split <;> simp_all [eval_clause_iff, Spec.Satisfies, Array.mem_iff_getElem] <;>
    grind [eval_clause_iff]

theorem valid_cnf_iff (cnf : CNF) : valid_cnf cnf = true ↔ Spec.WellFormed cnf := by
  unfold valid_cnf
  rw [← Array.forIn_toList, forIn_early_exit _
    (fun c => c.toList.any fun l => decide (l.var < 0) || decide (l.var ≥ cnf.num_vars)) false
    _ (fun c _ => by
      rw [← Array.forIn_toList, forIn_early_exit _ _ false _ (fun _ _ => rfl)]
      split <;> simp_all)]
  generalize hb : (cnf.clauses.toList.any fun c =>
    c.toList.any fun l => decide (l.var < 0) || decide (l.var ≥ cnf.num_vars)) = b
  have hb' : b = true ↔ ∃ c ∈ cnf.clauses, ∃ l ∈ c, l.var < 0 ∨ cnf.num_vars ≤ l.var := by
    subst hb; simp only [List.any_eq_true, Array.mem_toList_iff, Bool.or_eq_true, decide_eq_true_eq,
      ge_iff_le]
  unfold Spec.WellFormed
  by_cases hn : cnf.num_vars < 0
  · simp [hn]; omega
  · cases b <;> simp_all <;> grind

theorem solve_sat_pre_equiv (cnf : CNF) :
    Spec.solve_sat_pre cnf ↔ GeneratedSpec.solve_sat_pre cnf :=
  (valid_cnf_iff cnf).symm

-- The equivalence holds for every CNF; `h_pre` is kept only to match the locked signature.
set_option linter.unusedVariables false in
theorem solve_sat_post_equiv (cnf : CNF) (res : SatResult)
    (h_pre : GeneratedSpec.solve_sat_pre cnf) :
    Spec.solve_sat_post cnf res ↔ GeneratedSpec.solve_sat_post cnf res := by
  cases res <;> simp [Spec.solve_sat_post, GeneratedSpec.solve_sat_post, valid_sat_result,
    eval_cnf_iff]

theorem valid_dimacs_iff (num_vars : Int) (dimacs : Array Int) :
    valid_dimacs num_vars dimacs = true ↔ Spec.WellFormedDimacs num_vars dimacs := by
  unfold valid_dimacs Spec.WellFormedDimacs
  rw [← Array.forIn_toList,
    forIn_early_exit _ (fun x => decide (x < -num_vars) || decide (x > num_vars)) false _
      (fun _ _ => rfl)]
  by_cases hn : num_vars < 0
  · simp [hn]; omega
  · generalize hb : (dimacs.toList.any fun x => decide (x < -num_vars) || decide (x > num_vars)) = b
    have hb' : b = true ↔ ∃ x ∈ dimacs, x < -num_vars ∨ num_vars < x := by
      subst hb
      simp only [List.any_eq_true, Array.mem_toList_iff, Bool.or_eq_true, decide_eq_true_eq,
        gt_iff_lt]
    cases b <;> simp_all <;> grind

theorem solve_dimacs_pre_equiv (num_vars : Int) (dimacs : Array Int) :
    Spec.solve_dimacs_pre num_vars dimacs ↔ GeneratedSpec.solve_dimacs_pre num_vars dimacs :=
  (valid_dimacs_iff num_vars dimacs).symm

private theorem valid_dimacs_encoding_loop_zero (xs : List Int) :
    forIn (m := Id) xs ((none : Option Bool), ((0 : Int), true))
      (fun x __s =>
        if (!__s.snd.snd) = true then
          if (x != 0 && x != 1) = true then pure (ForInStep.done (some false, __s.snd.fst, __s.snd.snd))
          else pure (ForInStep.yield (none, x, true))
        else if (__s.snd.fst == 0) = true then pure (ForInStep.done (some false, __s.snd.fst, __s.snd.snd))
        else if (x != 0 && x != 1) = true then pure (ForInStep.done (some false, __s.snd.fst, __s.snd.snd))
        else pure (ForInStep.yield (none, __s.snd.fst, __s.snd.snd)))
      = pure (if xs.isEmpty then none else some false, (0 : Int), true) := by
  cases xs <;> simp

private theorem valid_dimacs_encoding_loop_one (xs : List Int) :
    forIn (m := Id) xs ((none : Option Bool), ((1 : Int), true))
      (fun x __s =>
        if (!__s.snd.snd) = true then
          if (x != 0 && x != 1) = true then pure (ForInStep.done (some false, __s.snd.fst, __s.snd.snd))
          else pure (ForInStep.yield (none, x, true))
        else if (__s.snd.fst == 0) = true then pure (ForInStep.done (some false, __s.snd.fst, __s.snd.snd))
        else if (x != 0 && x != 1) = true then pure (ForInStep.done (some false, __s.snd.fst, __s.snd.snd))
        else pure (ForInStep.yield (none, __s.snd.fst, __s.snd.snd)))
      = pure (if xs.all (fun x => x == 0 || x == 1) then none else some false, (1 : Int), true) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h01 : x = 0 ∨ x = 1
    · rcases h01 with rfl | rfl
      · simp only [List.forIn_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bne_self_eq_false, Bool.false_and, List.all_cons, beq_self_eq_true,
          Bool.true_or, Bool.true_and]
        have h10 : ((1 : Int) == 0) = false := rfl
        simp only [h10, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact ih
      · simp only [List.forIn_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bne_self_eq_false, Bool.and_false, List.all_cons, beq_self_eq_true,
          Bool.or_true, Bool.true_and]
        have h10 : ((1 : Int) == 0) = false := rfl
        simp only [h10, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact ih
    · have hne0 : (x != 0) = true := by simp; omega
      have hne1 : (x != 1) = true := by simp; omega
      have h0 : (x == 0) = false := by simp; omega
      have h1 : (x == 1) = false := by simp; omega
      have h10 : ((1 : Int) == 0) = false := rfl
      simp only [List.forIn_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h10,
        hne0, hne1, Bool.and_self, pure_bind, List.all_cons, h0, h1, Bool.false_or, Bool.false_and]

theorem valid_dimacs_encoding_iff (res : Array Int) :
    valid_dimacs_encoding res = true ↔
      res = #[0] ∨ ∃ model : Array Bool, res = #[1] ++ model.map (fun b => if b then (1 : Int) else 0) := by
  unfold valid_dimacs_encoding
  dsimp only
  rw [← Array.forIn_toList]
  cases hlist : res.toList with
  | nil =>
    simp only [List.forIn_nil, pure_bind, Id.run_pure, Bool.false_eq_true, false_iff, not_or]
    constructor
    · intro h; subst h; simp at hlist
    · rintro ⟨m, hm⟩; subst hm; simp at hlist
  | cons hd tl =>
    by_cases h0 : hd = 0
    · subst h0
      simp only [List.forIn_cons, Bool.not_false, ↓reduceIte, bne_self_eq_false, Bool.false_and,
        Bool.false_eq_true, pure_bind]
      rw [valid_dimacs_encoding_loop_zero]
      cases tl with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, pure_bind, Id.run_pure, true_iff]
        left
        exact Array.toList_inj.mp (by simpa using hlist)
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, pure_bind, Id.run_pure,
          Bool.false_eq_true, false_iff, not_or]
        constructor
        · intro h; subst h; simp at hlist
        · rintro ⟨m, hm⟩; subst hm; simp at hlist
    · by_cases h1 : hd = 1
      · subst h1
        simp only [List.forIn_cons, Bool.not_false, ↓reduceIte, bne_self_eq_false, Bool.and_false,
          Bool.false_eq_true, pure_bind]
        rw [valid_dimacs_encoding_loop_one]
        constructor
        · intro h
          have hall : tl.all (fun x => x == 0 || x == 1) = true := by
            by_cases ha : (tl.all fun x => x == 0 || x == 1) = true
            · exact ha
            · simp [ha] at h
          right
          refine ⟨(tl.map (fun x => x != 0)).toArray, ?_⟩
          apply Array.toList_inj.mp
          rw [hlist]
          simp only [Array.toList_append, Array.toList_map, List.map_map,
            List.cons_append, List.nil_append, List.cons.injEq, true_and]
          rw [List.all_eq_true] at hall
          symm
          calc
            List.map ((fun b => if b = true then (1 : Int) else 0) ∘ fun x => x != 0) tl
                = List.map id tl := by
                  apply List.map_congr_left
                  intro x hx
                  have hx01 := hall x hx
                  simp only [Bool.or_eq_true, beq_iff_eq] at hx01
                  rcases hx01 with rfl | rfl <;> rfl
            _ = tl := List.map_id tl
        · rintro (h | ⟨m, hm⟩)
          · subst h; simp at hlist
          · have htl : tl = m.toList.map (fun b => if b then (1 : Int) else 0) := by
              have := congrArg Array.toList hm
              rw [hlist] at this
              simpa using this
            have hall : tl.all (fun x => x == 0 || x == 1) = true := by
              rw [htl, List.all_eq_true]
              intro x hx
              simp only [List.mem_map] at hx
              rcases hx with ⟨b, _, rfl⟩
              cases b <;> rfl
            simp [hall]
      · have hne0 : (hd != 0) = true := by simp [h0]
        have hne1 : (hd != 1) = true := by simp [h1]
        simp only [List.forIn_cons, Bool.not_false, ↓reduceIte, hne0, hne1, Bool.and_self,
          pure_bind, Id.run_pure, Bool.false_eq_true, false_iff, not_or]
        constructor
        · intro h; subst h; simp at hlist; omega
        · rintro ⟨m, hm⟩; subst hm; simp at hlist; omega

theorem decode_sat_result_zero : decode_sat_result #[0] = .Unsat := rfl

theorem decode_sat_result_sat (model : Array Bool) :
    decode_sat_result (#[1] ++ model.map (fun b => if b then (1 : Int) else 0)) = .Sat model := by
  let enc : Array Int := #[1] ++ model.map (fun b => if b then (1 : Int) else 0)
  have h0 : enc[0]? = some (1 : Int) := by
    simp [enc, Array.getElem?_append]
  have hex : enc.extract 1 enc.size = model.map (fun b => if b then (1 : Int) else 0) := by
    apply Array.toList_inj.mp
    simp [enc, List.take_of_length_le]
  change decode_sat_result enc = .Sat model
  unfold decode_sat_result
  dsimp only
  simp only [show ¬((0 : Int) < 0) by omega, ↓reduceIte, Int.toNat_zero, h0,
    Int.toNat_one, Int.toNat_natCast]
  have hcond : (((some (1 : Int) == none) || (some (1 : Int) == some (0 : Int)))) = false := rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Id.run_pure, SatResult.Sat.injEq]
  rw [hex]
  apply Array.toList_inj.mp
  simp only [Array.toList_map, Array.toList_attach, List.map_attachWith_eq_pmap, List.pmap_eq_map,
    List.map_map]
  apply List.map_id''
  intro b
  cases b <;> rfl

private theorem decode_dimacs_loop_eq (xs : List Int)
    (clauses : Array (Array Lit)) (cur : Array Lit) :
    (forIn (m := Id) xs (clauses, cur) fun x __s =>
      if (x == 0) = true then pure (ForInStep.yield (__s.fst ++ #[__s.snd], #[]))
      else if decide (x > 0) = true then
        pure (ForInStep.yield (__s.fst, __s.snd ++ #[Lit.mk (x - 1) false]))
      else pure (ForInStep.yield (__s.fst, __s.snd ++ #[Lit.mk (-x - 1) true]))).run
      = Spec.decodeDimacsGo xs clauses cur := by
  induction xs generalizing clauses cur with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, Spec.decodeDimacsGo]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [beq_self_eq_true, ↓reduceIte, pure_bind, Array.append_singleton]
      exact ih _ _
    · have hne0 : (x == 0) = false := by simp [hx0]
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : x > 0
      · simp only [hpos, decide_true, ↓reduceIte, pure_bind, Array.append_singleton]
        exact ih _ _
      · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind,
          Array.append_singleton]
        exact ih _ _

theorem decodeDimacs_eq (num_vars : Int) (dimacs : Array Int) :
    Spec.decodeDimacs num_vars dimacs = GeneratedSpec.decode_dimacs num_vars dimacs := by
  unfold Spec.decodeDimacs GeneratedSpec.decode_dimacs
  dsimp only
  rw [← Array.forIn_toList]
  have hloop := decode_dimacs_loop_eq dimacs.toList #[] #[]
  dsimp only [Id.run_bind, Id.run_pure]
  rw [hloop]
  generalize Spec.decodeDimacsGo dimacs.toList #[] #[] = r
  rcases r with ⟨clauses, cur⟩
  dsimp only
  by_cases h : cur.size > 0 <;> simp [h, Array.append_singleton]

set_option linter.unusedVariables false in
theorem solve_dimacs_post_equiv (num_vars : Int) (dimacs : Array Int) (res : Array Int)
    (h_pre : GeneratedSpec.solve_dimacs_pre num_vars dimacs) :
    Spec.solve_dimacs_post num_vars dimacs res ↔
      GeneratedSpec.solve_dimacs_post num_vars dimacs res := by
  unfold Spec.solve_dimacs_post GeneratedSpec.solve_dimacs_post valid_dimacs_result
  rw [decodeDimacs_eq num_vars dimacs]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨m, rfl, h⟩)
    · refine ⟨(valid_dimacs_encoding_iff _).mpr (Or.inl rfl), ?_⟩
      rw [decode_sat_result_zero]
      simpa [Spec.solve_sat_post, valid_sat_result, eval_cnf_iff] using h
    · refine ⟨(valid_dimacs_encoding_iff _).mpr (Or.inr ⟨m, rfl⟩), ?_⟩
      rw [decode_sat_result_sat]
      simpa [Spec.solve_sat_post, valid_sat_result, eval_cnf_iff] using h
  · rintro ⟨henc, hsat⟩
    rcases (valid_dimacs_encoding_iff res).mp henc with rfl | ⟨m, rfl⟩
    · left
      refine ⟨rfl, ?_⟩
      rw [decode_sat_result_zero] at hsat
      simpa [Spec.solve_sat_post, valid_sat_result, eval_cnf_iff] using hsat
    · right
      refine ⟨m, rfl, ?_⟩
      rw [decode_sat_result_sat] at hsat
      simpa [Spec.solve_sat_post, valid_sat_result, eval_cnf_iff] using hsat

end SpecEquiv
