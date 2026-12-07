/-!
# SpecCore.Aggregate — Range Aggregations and Extrema on Arrays

Provides induction-friendly right-recursive `SumRange`, `CountP`, `MinRange`, and `MaxRange`
plus `Decidable` relational characterizations `IsMinInRange` / `IsMaxInRange`.
-/

namespace SpecCore

/-- Sum of `a[i]` for `i ∈ [lo, min hi a.size)`. -/
def SumRange (a : Array Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | hi + 1 =>
    if lo ≤ hi then
      SumRange a lo hi + (if h : hi < a.size then a[hi] else 0)
    else
      0

/-- Number of indices `i ∈ [lo, min hi a.size)` satisfying `p a[i] = true`. -/
def CountP {α : Type u} (p : α → Bool) (a : Array α) (lo : Nat) : Nat → Nat
  | 0 => 0
  | hi + 1 =>
    if lo ≤ hi then
      CountP p a lo hi + (if h : hi < a.size then if p a[hi] then 1 else 0 else 0)
    else
      0

/-- Maximum element of `a` over indices `i ∈ [lo, min hi a.size)`, or `none` if empty. -/
def MaxRange (a : Array Int) (lo : Nat) : Nat → Option Int
  | 0 => none
  | hi + 1 =>
    if lo ≤ hi then
      if h : hi < a.size then
        match MaxRange a lo hi with
        | none => some a[hi]
        | some m => some (max m a[hi])
      else
        MaxRange a lo hi
    else
      none

/-- Minimum element of `a` over indices `i ∈ [lo, min hi a.size)`, or `none` if empty. -/
def MinRange (a : Array Int) (lo : Nat) : Nat → Option Int
  | 0 => none
  | hi + 1 =>
    if lo ≤ hi then
      if h : hi < a.size then
        match MinRange a lo hi with
        | none => some a[hi]
        | some m => some (min m a[hi])
      else
        MinRange a lo hi
    else
      none

/-- `m` is the maximum element of `a` on `[lo, min hi a.size)`. -/
def IsMaxInRange (a : Array Int) (lo hi : Nat) (m : Int) : Prop :=
  (∃ (i : Nat) (h : i < a.size), lo ≤ i ∧ i < hi ∧ a[i] = m) ∧
  (∀ i (h : i < a.size), lo ≤ i → i < hi → a[i] ≤ m)

/-- `m` is the minimum element of `a` on `[lo, min hi a.size)`. -/
def IsMinInRange (a : Array Int) (lo hi : Nat) (m : Int) : Prop :=
  (∃ (i : Nat) (h : i < a.size), lo ≤ i ∧ i < hi ∧ a[i] = m) ∧
  (∀ i (h : i < a.size), lo ≤ i → i < hi → m ≤ a[i])

/-! ## Decidable instances -/

instance instDecidableIsMaxInRange (a : Array Int) (lo hi : Nat) (m : Int) :
    Decidable (IsMaxInRange a lo hi m) :=
  decidable_of_iff
    ((∃ i : Fin a.size, lo ≤ i.val ∧ i.val < hi ∧ a[i] = m) ∧
     (∀ i : Fin a.size, lo ≤ i.val → i.val < hi → a[i] ≤ m))
    ⟨fun ⟨⟨⟨i, hi_lt⟩, h1, h2, h3⟩, hall⟩ =>
       ⟨⟨i, hi_lt, h1, h2, h3⟩, fun j hj hlo hhi => hall ⟨j, hj⟩ hlo hhi⟩,
     fun ⟨⟨i, hi_lt, h1, h2, h3⟩, hall⟩ =>
       ⟨⟨⟨i, hi_lt⟩, h1, h2, h3⟩, fun j hlo hhi => hall j.val j.isLt hlo hhi⟩⟩

instance instDecidableIsMinInRange (a : Array Int) (lo hi : Nat) (m : Int) :
    Decidable (IsMinInRange a lo hi m) :=
  decidable_of_iff
    ((∃ i : Fin a.size, lo ≤ i.val ∧ i.val < hi ∧ a[i] = m) ∧
     (∀ i : Fin a.size, lo ≤ i.val → i.val < hi → m ≤ a[i]))
    ⟨fun ⟨⟨⟨i, hi_lt⟩, h1, h2, h3⟩, hall⟩ =>
       ⟨⟨i, hi_lt, h1, h2, h3⟩, fun j hj hlo hhi => hall ⟨j, hj⟩ hlo hhi⟩,
     fun ⟨⟨i, hi_lt, h1, h2, h3⟩, hall⟩ =>
       ⟨⟨⟨i, hi_lt⟩, h1, h2, h3⟩, fun j hlo hhi => hall j.val j.isLt hlo hhi⟩⟩

/-! ## `SumRange` lemmas -/

@[simp, grind =]
theorem SumRange_empty (a : Array Int) {lo hi : Nat} (h : hi ≤ lo) : SumRange a lo hi = 0 := by
  cases hi with
  | zero => rfl
  | succ hi =>
    simp [SumRange]
    omega

@[simp, grind =]
theorem SumRange_succ (a : Array Int) {lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi < a.size) :
    SumRange a lo (hi + 1) = SumRange a lo hi + a[hi] := by
  simp [SumRange, hlo, hhi]

theorem SumRange_split (a : Array Int) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    SumRange a lo hi = SumRange a lo mid + SumRange a mid hi := by
  induction hi with
  | zero =>
    have : mid = 0 := by omega
    subst this
    simp
  | succ hi ih =>
    by_cases hmid : mid ≤ hi
    · have hlo : lo ≤ hi := by omega
      have hih := ih hmid
      simp only [SumRange, hlo, hmid, ↓reduceIte]
      omega
    · have : mid = hi + 1 := by omega
      subst this
      simp

/-! ## `CountP` lemmas -/

@[simp, grind =]
theorem CountP_empty {α : Type u} (p : α → Bool) (a : Array α) {lo hi : Nat} (h : hi ≤ lo) :
    CountP p a lo hi = 0 := by
  cases hi with
  | zero => rfl
  | succ hi =>
    simp [CountP]
    omega

@[simp, grind =]
theorem CountP_succ {α : Type u} (p : α → Bool) (a : Array α) {lo hi : Nat}
    (hlo : lo ≤ hi) (hhi : hi < a.size) :
    CountP p a lo (hi + 1) = CountP p a lo hi + (if p a[hi] then 1 else 0) := by
  simp [CountP, hlo, hhi]

/-! ## `MaxRange` and `MinRange` lemmas -/

@[simp, grind =]
theorem MaxRange_empty (a : Array Int) {lo hi : Nat} (h : hi ≤ lo) : MaxRange a lo hi = none := by
  cases hi with
  | zero => rfl
  | succ hi =>
    simp [MaxRange]
    omega

theorem MaxRange_eq_none_iff (a : Array Int) (lo hi : Nat) :
    MaxRange a lo hi = none ↔ min hi a.size ≤ lo := by
  induction hi with
  | zero => simp [MaxRange]
  | succ hi ih =>
    unfold MaxRange
    by_cases hlo : lo ≤ hi
    · simp only [hlo, ↓reduceIte]
      by_cases hhi : hi < a.size
      · simp only [hhi, ↓reduceDIte]
        cases MaxRange a lo hi <;> simp <;> omega
      · simp only [hhi, ↓reduceDIte]
        rw [ih]
        omega
    · simp only [hlo, ↓reduceIte]
      constructor
      · intro _; omega
      · intro _; trivial

theorem MaxRange_eq_some_iff (a : Array Int) (lo hi : Nat) (m : Int) :
    MaxRange a lo hi = some m ↔ IsMaxInRange a lo hi m := by
  induction hi generalizing m with
  | zero =>
    constructor
    · intro h; simp [MaxRange] at h
    · intro ⟨⟨i, _, _, hlt, _⟩, _⟩; omega
  | succ hi ih =>
    unfold MaxRange
    by_cases hlo : lo ≤ hi
    · simp only [hlo, ↓reduceIte]
      by_cases hhi : hi < a.size
      · simp only [hhi, ↓reduceDIte]
        cases hprev : MaxRange a lo hi with
        | none =>
          have hempty : min hi a.size ≤ lo := (MaxRange_eq_none_iff a lo hi).mp hprev
          constructor
          · intro h
            have hm : a[hi] = m := Option.some.inj h
            refine ⟨⟨hi, hhi, hlo, by omega, hm⟩, fun i hi_lt h1 h2 => ?_⟩
            have : i = hi := by omega
            subst this
            omega
          · intro ⟨⟨i, hi_lt, h1, h2, h3⟩, _⟩
            have : i = hi := by omega
            subst this
            exact congrArg some h3
        | some prev =>
          have hprevSpec : IsMaxInRange a lo hi prev := (ih prev).mp hprev
          constructor
          · intro h
            have hm : max prev a[hi] = m := Option.some.inj h
            refine ⟨?_, fun i hi_lt h1 h2 => ?_⟩
            · by_cases hcmp : prev ≤ a[hi]
              · refine ⟨hi, hhi, hlo, by omega, ?_⟩; omega
              · rcases hprevSpec.1 with ⟨j, hj, hj1, hj2, hj3⟩
                refine ⟨j, hj, hj1, by omega, ?_⟩; omega
            · by_cases hEq : i = hi
              · subst hEq; omega
              · have := hprevSpec.2 i hi_lt h1 (by omega); omega
          · intro ⟨⟨i, hi_lt, h1, h2, h3⟩, hall⟩
            have hle1 : prev ≤ m := by
              rcases hprevSpec.1 with ⟨j, hj, hj1, hj2, hj3⟩
              have := hall j hj hj1 (by omega); omega
            have hle2 : a[hi] ≤ m := hall hi hhi hlo (by omega)
            have hge : m ≤ max prev a[hi] := by
              by_cases hEq : i = hi
              · subst hEq; omega
              · have := hprevSpec.2 i hi_lt h1 (by omega); omega
            congr 1
            grind
      · simp only [hhi, ↓reduceDIte]
        rw [ih m]
        constructor
        · intro ⟨⟨i, hi_lt, h1, h2, h3⟩, hall⟩
          exact ⟨⟨i, hi_lt, h1, by omega, h3⟩, fun j hj h1' h2' => hall j hj h1' (by omega)⟩
        · intro ⟨⟨i, hi_lt, h1, h2, h3⟩, hall⟩
          exact ⟨⟨i, hi_lt, h1, by omega, h3⟩, fun j hj h1' h2' => hall j hj h1' (by omega)⟩
    · simp only [hlo, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro ⟨⟨i, _, h1, h2, _⟩, _⟩; omega

@[simp, grind =]
theorem MinRange_empty (a : Array Int) {lo hi : Nat} (h : hi ≤ lo) : MinRange a lo hi = none := by
  cases hi with
  | zero => rfl
  | succ hi =>
    simp [MinRange]
    omega

theorem MinRange_eq_none_iff (a : Array Int) (lo hi : Nat) :
    MinRange a lo hi = none ↔ min hi a.size ≤ lo := by
  induction hi with
  | zero => simp [MinRange]
  | succ hi ih =>
    unfold MinRange
    by_cases hlo : lo ≤ hi
    · simp only [hlo, ↓reduceIte]
      by_cases hhi : hi < a.size
      · simp only [hhi, ↓reduceDIte]
        cases MinRange a lo hi <;> simp <;> omega
      · simp only [hhi, ↓reduceDIte]
        rw [ih]
        omega
    · simp only [hlo, ↓reduceIte]
      constructor
      · intro _; omega
      · intro _; trivial

theorem MinRange_eq_some_iff (a : Array Int) (lo hi : Nat) (m : Int) :
    MinRange a lo hi = some m ↔ IsMinInRange a lo hi m := by
  induction hi generalizing m with
  | zero =>
    constructor
    · intro h; simp [MinRange] at h
    · intro ⟨⟨i, _, _, hlt, _⟩, _⟩; omega
  | succ hi ih =>
    unfold MinRange
    by_cases hlo : lo ≤ hi
    · simp only [hlo, ↓reduceIte]
      by_cases hhi : hi < a.size
      · simp only [hhi, ↓reduceDIte]
        cases hprev : MinRange a lo hi with
        | none =>
          have hempty : min hi a.size ≤ lo := (MinRange_eq_none_iff a lo hi).mp hprev
          constructor
          · intro h
            have hm : a[hi] = m := Option.some.inj h
            refine ⟨⟨hi, hhi, hlo, by omega, hm⟩, fun i hi_lt h1 h2 => ?_⟩
            have : i = hi := by omega
            subst this
            omega
          · intro ⟨⟨i, hi_lt, h1, h2, h3⟩, _⟩
            have : i = hi := by omega
            subst this
            exact congrArg some h3
        | some prev =>
          have hprevSpec : IsMinInRange a lo hi prev := (ih prev).mp hprev
          constructor
          · intro h
            have hm : min prev a[hi] = m := Option.some.inj h
            refine ⟨?_, fun i hi_lt h1 h2 => ?_⟩
            · by_cases hcmp : a[hi] ≤ prev
              · refine ⟨hi, hhi, hlo, by omega, ?_⟩; omega
              · rcases hprevSpec.1 with ⟨j, hj, hj1, hj2, hj3⟩
                refine ⟨j, hj, hj1, by omega, ?_⟩; omega
            · by_cases hEq : i = hi
              · subst hEq; omega
              · have := hprevSpec.2 i hi_lt h1 (by omega); omega
          · intro ⟨⟨i, hi_lt, h1, h2, h3⟩, hall⟩
            have hge1 : m ≤ prev := by
              rcases hprevSpec.1 with ⟨j, hj, hj1, hj2, hj3⟩
              have := hall j hj hj1 (by omega); omega
            have hge2 : m ≤ a[hi] := hall hi hhi hlo (by omega)
            have hle : min prev a[hi] ≤ m := by
              by_cases hEq : i = hi
              · subst hEq; omega
              · have := hprevSpec.2 i hi_lt h1 (by omega); omega
            congr 1
            grind
      · simp only [hhi, ↓reduceDIte]
        rw [ih m]
        constructor
        · intro ⟨⟨i, hi_lt, h1, h2, h3⟩, hall⟩
          exact ⟨⟨i, hi_lt, h1, by omega, h3⟩, fun j hj h1' h2' => hall j hj h1' (by omega)⟩
        · intro ⟨⟨i, hi_lt, h1, h2, h3⟩, hall⟩
          exact ⟨⟨i, hi_lt, h1, by omega, h3⟩, fun j hj h1' h2' => hall j hj h1' (by omega)⟩
    · simp only [hlo, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro ⟨⟨i, _, h1, h2, _⟩, _⟩; omega

end SpecCore
