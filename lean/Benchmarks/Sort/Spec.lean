import SpecCore

/-!
# Benchmark 3: In-Place Array Sort — Read-Only Contract Specification

Pure Lean 4 contract specification for sorting an `Array Int` using `SpecCore.Sorted`
and `SpecCore.Perm` (zero `PyCompat` imports).
-/

namespace Benchmarks.Sort

/-- Precondition for sorting (total on `Array Int`). -/
def sortPre (_a : Array Int) : Prop :=
  True

/-- Postcondition: output is non-decreasing and a permutation of the input. -/
def sortPost (a res : Array Int) : Prop :=
  SpecCore.Sorted res ∧ SpecCore.Perm res a

instance instDecidableSortPre (a : Array Int) : Decidable (sortPre a) :=
  inferInstanceAs (Decidable True)

instance instDecidableSortPost (a res : Array Int) : Decidable (sortPost a res) :=
  inferInstanceAs (Decidable (SpecCore.Sorted res ∧ SpecCore.Perm res a))

end Benchmarks.Sort
