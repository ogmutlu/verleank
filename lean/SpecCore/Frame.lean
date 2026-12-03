/-!
# SpecCore.Frame — Array Framing Predicates for In-Place Mutation

Provides `SameSize` and `EqOutside a b lo hi` (arrays agree at all indices outside `[lo, hi)`),
supporting clean frame invariants for in-place `Array` updates and swaps.
-/

namespace SpecCore

/-- Two arrays have identical lengths. -/
def SameSize {α : Type u} (a b : Array α) : Prop :=
  a.size = b.size

/-- `a` and `b` have the same size and agree at every index outside `[lo, hi)`. -/
def EqOutside {α : Type u} (a b : Array α) (lo hi : Nat) : Prop :=
  a.size = b.size ∧
    ∀ i (ha : i < a.size) (hb : i < b.size), (i < lo ∨ hi ≤ i) → a[i] = b[i]

/-! ## Decidable instances -/

instance instDecidableSameSize {α : Type u} (a b : Array α) : Decidable (SameSize a b) :=
  inferInstanceAs (Decidable (a.size = b.size))

instance instDecidableEqOutside {α : Type u} [DecidableEq α] (a b : Array α) (lo hi : Nat) :
    Decidable (EqOutside a b lo hi) :=
  if hsz : a.size = b.size then
    decidable_of_iff
      (∀ (i : Fin a.size), (i.val < lo ∨ hi ≤ i.val) → a[i] = b[i.val]'(by omega))
      ⟨fun h => ⟨hsz, fun i ha _ hout => h ⟨i, ha⟩ hout⟩,
       fun ⟨_, h⟩ i hout => h i.val i.isLt (by omega) hout⟩
  else
    isFalse (fun ⟨h, _⟩ => hsz h)

/-! ## Core lemmas -/

@[simp, grind .]
theorem EqOutside.refl {α : Type u} (a : Array α) (lo hi : Nat) : EqOutside a a lo hi :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

@[grind →]
theorem EqOutside.size_eq {α : Type u} {a b : Array α} {lo hi : Nat}
    (h : EqOutside a b lo hi) : a.size = b.size :=
  h.1

theorem EqOutside.symm {α : Type u} {a b : Array α} {lo hi : Nat}
    (h : EqOutside a b lo hi) : EqOutside b a lo hi :=
  ⟨h.1.symm, fun i hb ha hout => (h.2 i ha hb hout).symm⟩

theorem EqOutside.trans {α : Type u} {a b c : Array α} {lo hi : Nat}
    (hab : EqOutside a b lo hi) (hbc : EqOutside b c lo hi) : EqOutside a c lo hi := by
  refine ⟨hab.1.trans hbc.1, fun i ha hc hout => ?_⟩
  have hb : i < b.size := by have := hab.1; omega
  exact (hab.2 i ha hb hout).trans (hbc.2 i hb hc hout)

theorem EqOutside.mono {α : Type u} {a b : Array α} {lo hi lo' hi' : Nat}
    (h : EqOutside a b lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : EqOutside a b lo' hi' :=
  ⟨h.1, fun i ha hb hout => h.2 i ha hb (by omega)⟩

theorem EqOutside.getElem {α : Type u} {a b : Array α} {lo hi i : Nat}
    (h : EqOutside a b lo hi) (ha : i < a.size) (hb : i < b.size) (hout : i < lo ∨ hi ≤ i) :
    a[i] = b[i] :=
  h.2 i ha hb hout

theorem EqOutside.set {α : Type u} (a : Array α) {idx lo hi : Nat} (v : α)
    (hidx : idx < a.size) (hlo : lo ≤ idx) (hhi : idx < hi) :
    EqOutside (a.set idx v hidx) a lo hi := by
  refine ⟨Array.size_set .., fun i ha hb hout => ?_⟩
  have hne : idx ≠ i := by omega
  simp [Array.getElem_set, hne]

theorem EqOutside.swap {α : Type u} (a : Array α) {i j lo hi : Nat}
    (hi_lt : i < a.size) (hj_lt : j < a.size)
    (hilo : lo ≤ i) (hihi : i < hi) (hjlo : lo ≤ j) (hjhi : j < hi) :
    EqOutside (a.swap i j hi_lt hj_lt) a lo hi := by
  refine ⟨Array.size_swap .., fun k hk ha hout => ?_⟩
  have hki : k ≠ i := by omega
  have hkj : k ≠ j := by omega
  simp [hki, hkj]

end SpecCore
