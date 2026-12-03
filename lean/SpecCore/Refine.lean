import Std.WP

/-!
# SpecCore.Refine — Refinement Predicates and Fixed-Width Integer Bridges

Provides `Refines` and `RefinesId` helpers connecting `Std.WP` Hoare triples to executable
reference specifications, plus fixed-width (`UInt64` / `USize`) <-> `Nat`/`Int` bridge lemmas.
-/

namespace SpecCore

open Std.WP

/-- Pure conditional refinement: `impl` agrees with `spec` on all inputs satisfying `pre`. -/
def Refines {α : Type u} {β : Type v} (pre : α → Prop) (impl spec : α → β) : Prop :=
  ∀ x, pre x → impl x = spec x

/-- Monadic (`Id`) conditional refinement: `(impl x).run = spec x` whenever `pre x` holds. -/
def RefinesId {α : Type u} {β : Type v} (pre : α → Prop) (impl : α → Id β) (spec : α → β) :
    Prop :=
  ∀ x, pre x → (impl x).run = spec x

/-- Extract a `RefinesId` proof directly from a `Std.WP` Hoare triple. -/
theorem RefinesId.of_triple {α : Type u} {β : Type v} {pre : α → Prop}
    {impl : α → Id β} {spec : α → β}
    (ht : ∀ x, ⦃ pre x ⦄ impl x ⦃ fun r => r = spec x ⦄) :
    RefinesId pre impl spec :=
  fun x hx => (ht x).le_wp hx

/-- Extract a postcondition on `(prog).run` directly from a `Std.WP` Hoare triple in `Id`. -/
theorem id_run_of_triple {α : Type u} {prog : Id α} {P : Prop} {Q : α → Prop}
    (ht : ⦃ P ⦄ prog ⦃ Q ⦄) (hP : P) : Q prog.run :=
  ht.le_wp hP

/-! ## Fixed-width `UInt64` / `USize` <-> `Nat` / `Int` bridge lemmas -/

/-- Check whether an integer fits in an unsigned 64-bit machine word (`0 ≤ x < 2^64`). -/
def FitsUInt64 (x : Int) : Prop :=
  0 ≤ x ∧ x < (UInt64.size : Int)

instance instDecidableFitsUInt64 (x : Int) : Decidable (FitsUInt64 x) :=
  inferInstanceAs (Decidable (0 ≤ x ∧ x < (UInt64.size : Int)))

@[simp, grind =]
theorem uint64_toNat_ofNat_lt {n : Nat} (hn : n < UInt64.size) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt hn]

@[simp, grind =]
theorem uint64_ofNat_toInt_of_fits {x : Int} (hx : FitsUInt64 x) :
    ((UInt64.ofNat x.toNat).toNat : Int) = x := by
  have hlt : x.toNat < UInt64.size := by
    unfold FitsUInt64 at hx
    omega
  rw [uint64_toNat_ofNat_lt hlt]
  unfold FitsUInt64 at hx
  omega

@[simp, grind =]
theorem uint64_toNat_add_of_lt {a b : UInt64} (h : a.toNat + b.toNat < UInt64.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

@[simp, grind =]
theorem uint64_toInt_div (a b : UInt64) :
    ((a / b).toNat : Int) = (a.toNat : Int).fdiv (b.toNat : Int) := by
  rw [UInt64.toNat_div]
  exact Int.ofNat_fdiv a.toNat b.toNat

@[simp, grind =]
theorem uint64_toInt_mod (a b : UInt64) :
    ((a % b).toNat : Int) = (a.toNat : Int).fmod (b.toNat : Int) := by
  rw [UInt64.toNat_mod]
  exact Int.ofNat_fmod a.toNat b.toNat

end SpecCore
