import SpecCore

/-!
Benchmark 3 (Python spec): Array sorting contract using `sorted_list` and `perm`.
-/

set_option autoImplicit false

namespace GeneratedSpecs.«Sort»

open SpecCore

def sort_array_pre (_a : Array (Int)) : Prop :=
  True

/-- Sort an integer array into non-decreasing order while preserving its multiset. -/
def sort_array_post (a : Array (Int)) (res : Array (Int)) : Prop :=
  (((SpecCore.Sorted (res))) ∧ ((SpecCore.Perm (res) (a))))

end GeneratedSpecs.«Sort»
