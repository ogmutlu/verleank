/-!
# SpecCore.Order — Ordering and Partition Predicates on Arrays

Provides off-by-one-resistant range ordering predicates (`SortedRange`, `Sorted`,
`StrictlySortedRange`, `StrictlySorted`, `Partitioned`) with `Decidable` instances
and minimal `@[simp]` / `@[grind]` lemmas.
-/

namespace SpecCore

/-- Elements of `a` at indices in `[lo, min hi a.size)` are non-decreasing. -/
def SortedRange {α : Type u} [LE α] (a : Array α) (lo hi : Nat) : Prop :=
  ∀ i j (hi_lt : i < a.size) (hj_lt : j < a.size), lo ≤ i → i < j → j < hi → a[i] ≤ a[j]

/-- All elements of `a` are non-decreasing. -/
def Sorted {α : Type u} [LE α] (a : Array α) : Prop :=
  SortedRange a 0 a.size

/-- Elements of `a` at indices in `[lo, min hi a.size)` are strictly increasing. -/
def StrictlySortedRange {α : Type u} [LT α] (a : Array α) (lo hi : Nat) : Prop :=
  ∀ i j (hi_lt : i < a.size) (hj_lt : j < a.size), lo ≤ i → i < j → j < hi → a[i] < a[j]

/-- All elements of `a` are strictly increasing. -/
def StrictlySorted {α : Type u} [LT α] (a : Array α) : Prop :=
  StrictlySortedRange a 0 a.size

/-- Every element in `[lo, mid)` is `≤` every element in `[mid, hi)`. -/
def Partitioned {α : Type u} [LE α] (a : Array α) (lo mid hi : Nat) : Prop :=
  ∀ i j (hi_lt : i < a.size) (hj_lt : j < a.size),
    lo ≤ i → i < mid → mid ≤ j → j < hi → a[i] ≤ a[j]

/-! ## Decidable instances -/

instance instDecidableSortedRange {α : Type u} [LE α] [DecidableRel (· ≤ · : α → α → Prop)]
    (a : Array α) (lo hi : Nat) : Decidable (SortedRange a lo hi) :=
  decidable_of_iff
    (∀ (i j : Fin a.size), lo ≤ i.val → i.val < j.val → j.val < hi → a[i] ≤ a[j])
    ⟨fun h i j hi_lt hj_lt hlo hij hhi => h ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hlo hij hhi,
     fun h i j hlo hij hhi => h i.val j.val i.isLt j.isLt hlo hij hhi⟩

instance instDecidableSorted {α : Type u} [LE α] [DecidableRel (· ≤ · : α → α → Prop)]
    (a : Array α) : Decidable (Sorted a) :=
  inferInstanceAs (Decidable (SortedRange a 0 a.size))

instance instDecidableStrictlySortedRange {α : Type u} [LT α]
    [DecidableRel (· < · : α → α → Prop)]
    (a : Array α) (lo hi : Nat) : Decidable (StrictlySortedRange a lo hi) :=
  decidable_of_iff
    (∀ (i j : Fin a.size), lo ≤ i.val → i.val < j.val → j.val < hi → a[i] < a[j])
    ⟨fun h i j hi_lt hj_lt hlo hij hhi => h ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hlo hij hhi,
     fun h i j hlo hij hhi => h i.val j.val i.isLt j.isLt hlo hij hhi⟩

instance instDecidableStrictlySorted {α : Type u} [LT α] [DecidableRel (· < · : α → α → Prop)]
    (a : Array α) : Decidable (StrictlySorted a) :=
  inferInstanceAs (Decidable (StrictlySortedRange a 0 a.size))

instance instDecidablePartitioned {α : Type u} [LE α] [DecidableRel (· ≤ · : α → α → Prop)]
    (a : Array α) (lo mid hi : Nat) : Decidable (Partitioned a lo mid hi) :=
  decidable_of_iff
    (∀ (i j : Fin a.size), lo ≤ i.val → i.val < mid → mid ≤ j.val → j.val < hi → a[i] ≤ a[j])
    ⟨fun h i j hi_lt hj_lt hlo him hmj hhi => h ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hlo him hmj hhi,
     fun h i j hlo him hmj hhi => h i.val j.val i.isLt j.isLt hlo him hmj hhi⟩

/-! ## Core lemmas -/

@[simp, grind .]
theorem SortedRange.of_le {α : Type u} [LE α] (a : Array α) {lo hi : Nat} (h : hi ≤ lo + 1) :
    SortedRange a lo hi := by
  intro i j _ _ hlo hij hhi
  omega

@[grind →]
theorem SortedRange.le_of_lt {α : Type u} [LE α] {a : Array α} {lo hi : Nat}
    (hs : SortedRange a lo hi) {i j : Nat} (hi_lt : i < a.size) (hj_lt : j < a.size)
    (hlo : lo ≤ i) (hij : i < j) (hhi : j < hi) : a[i] ≤ a[j] :=
  hs i j hi_lt hj_lt hlo hij hhi

theorem SortedRange.le_of_le {α : Type u} [LE α] [Std.Refl (· ≤ · : α → α → Prop)]
    {a : Array α} {lo hi : Nat} (hs : SortedRange a lo hi) {i j : Nat}
    (hi_lt : i < a.size) (hj_lt : j < a.size) (hlo : lo ≤ i) (hij : i ≤ j) (hhi : j < hi) :
    a[i] ≤ a[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Std.le_refl _
  · exact hs i j hi_lt hj_lt hlo hlt hhi

theorem Sorted.le_of_lt {α : Type u} [LE α] {a : Array α} (hs : Sorted a) {i j : Nat}
    (hi_lt : i < a.size) (hj_lt : j < a.size) (hij : i < j) : a[i] ≤ a[j] :=
  hs i j hi_lt hj_lt (Nat.zero_le _) hij hj_lt

theorem Sorted.le_of_le {α : Type u} [LE α] [Std.Refl (· ≤ · : α → α → Prop)]
    {a : Array α} (hs : Sorted a) {i j : Nat}
    (hi_lt : i < a.size) (hj_lt : j < a.size) (hij : i ≤ j) : a[i] ≤ a[j] :=
  SortedRange.le_of_le hs hi_lt hj_lt (Nat.zero_le _) hij hj_lt

theorem SortedRange.subrange {α : Type u} [LE α] {a : Array α} {lo hi lo' hi' : Nat}
    (hs : SortedRange a lo hi) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    SortedRange a lo' hi' := by
  intro i j hi_lt hj_lt h1 h2 h3
  exact hs i j hi_lt hj_lt (by omega) h2 (by omega)

theorem SortedRange.merge_partitioned {α : Type u} [LE α] {a : Array α} {lo mid hi : Nat}
    (hl : SortedRange a lo mid) (hr : SortedRange a mid hi) (hp : Partitioned a lo mid hi) :
    SortedRange a lo hi := by
  intro i j hi_lt hj_lt hlo hij hhi
  by_cases hj : j < mid
  · exact hl i j hi_lt hj_lt hlo hij hj
  · by_cases hi' : i < mid
    · exact hp i j hi_lt hj_lt hlo hi' (by omega) hhi
    · exact hr i j hi_lt hj_lt (by omega) hij hhi

theorem SortedRange.of_adjacent {α : Type u} [LE α] [Std.IsPreorder α]
    {a : Array α} {lo hi : Nat}
    (hadj : ∀ k (hk : k + 1 < a.size), lo ≤ k → k + 1 < hi → a[k]'(by omega) ≤ a[k + 1]) :
    SortedRange a lo hi := by
  intro i j hi_lt hj_lt hlo hij hhi
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h
      exact hadj i hj_lt hlo hhi
    · have hij' : i < j := by omega
      have hle1 : a[i] ≤ a[j]'(by omega) := ih (by omega) hij' (by omega)
      have hle2 : a[j]'(by omega) ≤ a[j + 1] := hadj j hj_lt (by omega) hhi
      exact Std.le_trans hle1 hle2

end SpecCore
