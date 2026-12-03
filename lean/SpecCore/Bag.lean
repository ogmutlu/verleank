/-!
# SpecCore.Bag — Permutation, Uniqueness, and Set-Membership Predicates on Arrays

Wraps Lean's core `Array.Perm` and `List.Nodup` with `Decidable` instances and lemmas
validated against in-place array sorting and deduplication proofs.
-/

namespace SpecCore

/-- `a` and `b` are permutations of each other (multiset equality). -/
def Perm {α : Type u} (a b : Array α) : Prop :=
  a.Perm b

/-- Alias for `Perm` emphasizing multiset (bag) equality. -/
abbrev BagEq {α : Type u} (a b : Array α) : Prop :=
  Perm a b

/-- All elements of `a` are pairwise distinct. -/
def AllUnique {α : Type u} (a : Array α) : Prop :=
  a.toList.Nodup

/-- `a` and `b` contain the exact same set of elements (ignoring multiplicity and order). -/
def SameElems {α : Type u} (a b : Array α) : Prop :=
  ∀ x, x ∈ a ↔ x ∈ b

/-! ## Decidable instances -/

instance instDecidablePerm {α : Type u} [DecidableEq α] (a b : Array α) :
    Decidable (Perm a b) :=
  decidable_of_iff (a.toList.Perm b.toList) Array.perm_iff_toList_perm.symm

instance instDecidableAllUnique {α : Type u} [DecidableEq α] (a : Array α) :
    Decidable (AllUnique a) :=
  inferInstanceAs (Decidable a.toList.Nodup)

instance instDecidableSameElems {α : Type u} [DecidableEq α] (a b : Array α) :
    Decidable (SameElems a b) :=
  decidable_of_iff
    ((∀ x ∈ a.toList, x ∈ b.toList) ∧ (∀ x ∈ b.toList, x ∈ a.toList))
    ⟨fun ⟨hab, hba⟩ x => by
       constructor
       · intro hx; exact Array.mem_def.mpr (hab x (Array.mem_def.mp hx))
       · intro hx; exact Array.mem_def.mpr (hba x (Array.mem_def.mp hx)),
     fun h =>
       ⟨fun x hx => Array.mem_def.mp ((h x).mp (Array.mem_def.mpr hx)),
        fun x hx => Array.mem_def.mp ((h x).mpr (Array.mem_def.mpr hx))⟩⟩

/-! ## Core lemmas -/

@[simp, grind .]
theorem Perm.refl {α : Type u} (a : Array α) : Perm a a :=
  Array.Perm.refl a

theorem Perm.symm {α : Type u} {a b : Array α} (h : Perm a b) : Perm b a :=
  Array.Perm.symm h

theorem Perm.trans {α : Type u} {a b c : Array α} (hab : Perm a b) (hbc : Perm b c) :
    Perm a c :=
  Array.Perm.trans hab hbc

@[grind →]
theorem Perm.size_eq {α : Type u} {a b : Array α} (h : Perm a b) : a.size = b.size :=
  Array.Perm.size_eq h

@[simp, grind .]
theorem Perm.swap {α : Type u} (a : Array α) {i j : Nat}
    (hi : i < a.size) (hj : j < a.size) : Perm (a.swap i j hi hj) a :=
  Array.swap_perm hi hj

theorem Perm.swap_trans {α : Type u} {a b : Array α} (h : Perm a b) {i j : Nat}
    (hi : i < a.size) (hj : j < a.size) : Perm (a.swap i j hi hj) b :=
  (Perm.swap a hi hj).trans h

theorem Perm.mem_iff {α : Type u} {a b : Array α} (h : Perm a b) {x : α} :
    x ∈ a ↔ x ∈ b :=
  Array.Perm.mem_iff h

theorem Perm.toSameElems {α : Type u} {a b : Array α} (h : Perm a b) : SameElems a b :=
  fun _ => Perm.mem_iff h

end SpecCore
