/-!
# SpecCore.Search — Bounded Range Quantifiers and Witness Search on Arrays

Bridges Python's bounded `any(...)` / `all(...)` and leftmost-search idioms directly
to `Decidable` Lean 4 predicates (`ExistsInRange`, `ForallInRange`, `FirstIndexOf`).
-/

namespace SpecCore

/-- There exists an index `i ∈ [lo, min hi a.size)` where `p a[i]` holds. -/
def ExistsInRange {α : Type u} (a : Array α) (lo hi : Nat) (p : α → Prop) : Prop :=
  ∃ (i : Nat) (h : i < a.size), lo ≤ i ∧ i < hi ∧ p a[i]

/-- For every index `i ∈ [lo, min hi a.size)`, `p a[i]` holds. -/
def ForallInRange {α : Type u} (a : Array α) (lo hi : Nat) (p : α → Prop) : Prop :=
  ∀ i (h : i < a.size), lo ≤ i → i < hi → p a[i]

/-- Leftmost index `i` of `a` where `a[i] == target`, or `none` if absent. -/
def FirstIndexOf {α : Type u} [BEq α] (a : Array α) (target : α) : Option Nat :=
  go 0
where
  go (i : Nat) : Option Nat :=
    if h : i < a.size then
      if a[i] == target then some i
      else go (i + 1)
    else
      none
  termination_by a.size - i

/-! ## Decidable instances -/

instance instDecidableExistsInRange {α : Type u} (a : Array α) (lo hi : Nat) (p : α → Prop)
    [∀ x, Decidable (p x)] : Decidable (ExistsInRange a lo hi p) :=
  decidable_of_iff
    (∃ i : Fin a.size, lo ≤ i.val ∧ i.val < hi ∧ p a[i])
    ⟨fun ⟨⟨i, hi_lt⟩, h1, h2, hp⟩ => ⟨i, hi_lt, h1, h2, hp⟩,
     fun ⟨i, hi_lt, h1, h2, hp⟩ => ⟨⟨i, hi_lt⟩, h1, h2, hp⟩⟩

instance instDecidableForallInRange {α : Type u} (a : Array α) (lo hi : Nat) (p : α → Prop)
    [∀ x, Decidable (p x)] : Decidable (ForallInRange a lo hi p) :=
  decidable_of_iff
    (∀ i : Fin a.size, lo ≤ i.val → i.val < hi → p a[i])
    ⟨fun h i hi_lt hlo hhi => h ⟨i, hi_lt⟩ hlo hhi,
     fun h i hlo hhi => h i.val i.isLt hlo hhi⟩

instance instDecidableForallIntRange (lo hi : Int) (P : Int → Prop) [∀ i, Decidable (P i)] :
    Decidable (∀ (i : Int), lo ≤ i → i < hi → P i) :=
  decidable_of_iff (∀ (k : Nat), k < (hi - lo).toNat → P (lo + k)) (by
    constructor
    · intro h i hlo hhi
      have hk : (i - lo).toNat < (hi - lo).toNat := by omega
      have heq : lo + ((i - lo).toNat : Int) = i := by omega
      have hp := h (i - lo).toNat hk
      rwa [heq] at hp
    · intro h k hk
      exact h (lo + k) (by omega) (by omega))

instance instDecidableExistsIntRange (lo hi : Int) (P : Int → Prop) [∀ i, Decidable (P i)] :
    Decidable (∃ (i : Int), lo ≤ i ∧ i < hi ∧ P i) :=
  decidable_of_iff (∃ (k : Nat), k < (hi - lo).toNat ∧ P (lo + k)) (by
    constructor
    · rintro ⟨k, hk, hp⟩
      exact ⟨lo + k, by omega, by omega, hp⟩
    · rintro ⟨i, hlo, hhi, hp⟩
      refine ⟨(i - lo).toNat, by omega, ?_⟩
      have heq : lo + ((i - lo).toNat : Int) = i := by omega
      rwa [heq])

/-! ## Core lemmas -/

@[simp, grind .]
theorem ForallInRange.empty {α : Type u} (a : Array α) {lo hi : Nat} (p : α → Prop)
    (h : hi ≤ lo) : ForallInRange a lo hi p := by
  intro i _ h1 h2
  omega

theorem ForallInRange.extend {α : Type u} {a : Array α} {lo hi : Nat} {p : α → Prop}
    (hall : ForallInRange a lo hi p) (hhi : hi < a.size) (hp : p a[hi]) :
    ForallInRange a lo (hi + 1) p := by
  intro i hi_lt h1 h2
  by_cases hEq : i = hi
  · subst hEq; exact hp
  · exact hall i hi_lt h1 (by omega)

theorem not_existsInRange_iff_forallInRange {α : Type u} (a : Array α) (lo hi : Nat)
    (p : α → Prop) : ¬ ExistsInRange a lo hi p ↔ ForallInRange a lo hi (fun x => ¬ p x) := by
  constructor
  · intro h i hi_lt h1 h2 hp
    exact h ⟨i, hi_lt, h1, h2, hp⟩
  · intro h ⟨i, hi_lt, h1, h2, hp⟩
    exact h i hi_lt h1 h2 hp

private theorem FirstIndexOf_go_eq_some_iff {α : Type u} [BEq α] [LawfulBEq α]
    (a : Array α) (target : α) (start idx : Nat) :
    FirstIndexOf.go a target start = some idx ↔
      (start ≤ idx ∧ ∃ (h : idx < a.size), a[idx] = target ∧
        ∀ j (hj : j < a.size), start ≤ j → j < idx → a[j] ≠ target) := by
  unfold FirstIndexOf.go
  split
  · rename_i hlt
    split
    · rename_i hEq
      have ha : a[start] = target := by simpa using hEq
      constructor
      · intro h
        have hidx : start = idx := Option.some.inj h
        subst hidx
        exact ⟨Nat.le_refl _, hlt, ha, fun j _ h1 h2 => by omega⟩
      · intro ⟨h1, _, _, hbefore⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
        · rfl
        · exact absurd ha (hbefore start hlt (Nat.le_refl _) hgt)
    · rename_i hNe
      have ha : a[start] ≠ target := by simpa using hNe
      rw [FirstIndexOf_go_eq_some_iff a target (start + 1) idx]
      constructor
      · intro ⟨h1, hidx, heq, hbefore⟩
        refine ⟨by omega, hidx, heq, fun j hj hlo hlt' => ?_⟩
        by_cases hEq : j = start
        · subst hEq; exact ha
        · exact hbefore j hj (by omega) hlt'
      · intro ⟨h1, hidx, heq, hbefore⟩
        have hgt : start < idx := by
          rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
          · exact absurd heq ha
          · exact hgt
        exact ⟨hgt, hidx, heq, fun j hj hlo hlt' => hbefore j hj (by omega) hlt'⟩
  · constructor
    · intro h; cases h
    · intro ⟨h1, h2, _, _⟩; omega
termination_by a.size - start

theorem FirstIndexOf_eq_some_iff {α : Type u} [BEq α] [LawfulBEq α]
    (a : Array α) (target : α) (idx : Nat) :
    FirstIndexOf a target = some idx ↔
      (∃ (h : idx < a.size), a[idx] = target ∧
        ∀ j (hj : j < a.size), j < idx → a[j] ≠ target) := by
  unfold FirstIndexOf
  rw [FirstIndexOf_go_eq_some_iff]
  constructor
  · intro ⟨_, hidx, heq, hbefore⟩
    exact ⟨hidx, heq, fun j hj hlt => hbefore j hj (Nat.zero_le _) hlt⟩
  · intro ⟨hidx, heq, hbefore⟩
    exact ⟨Nat.zero_le _, hidx, heq, fun j hj _ hlt => hbefore j hj hlt⟩

private theorem FirstIndexOf_go_eq_none_iff {α : Type u} [BEq α] [LawfulBEq α]
    (a : Array α) (target : α) (start : Nat) :
    FirstIndexOf.go a target start = none ↔
      (∀ j (hj : j < a.size), start ≤ j → a[j] ≠ target) := by
  unfold FirstIndexOf.go
  split
  · rename_i hlt
    split
    · rename_i hEq
      have ha : a[start] = target := by simpa using hEq
      constructor
      · intro h; cases h
      · intro hall; exact absurd ha (hall start hlt (Nat.le_refl _))
    · rename_i hNe
      have ha : a[start] ≠ target := by simpa using hNe
      rw [FirstIndexOf_go_eq_none_iff a target (start + 1)]
      constructor
      · intro hall j hj h1
        by_cases hEq : j = start
        · subst hEq; exact ha
        · exact hall j hj (by omega)
      · intro hall j hj h1
        exact hall j hj (by omega)
  · constructor
    · intro _ j hj h1; omega
    · intro _; rfl
termination_by a.size - start

theorem FirstIndexOf_eq_none_iff {α : Type u} [BEq α] [LawfulBEq α]
    (a : Array α) (target : α) :
    FirstIndexOf a target = none ↔ (∀ j (hj : j < a.size), a[j] ≠ target) := by
  unfold FirstIndexOf
  rw [FirstIndexOf_go_eq_none_iff]
  constructor
  · intro h j hj; exact h j hj (Nat.zero_le _)
  · intro h j hj _; exact h j hj

end SpecCore
