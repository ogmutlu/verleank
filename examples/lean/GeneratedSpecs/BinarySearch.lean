import SpecCore

/-!
Benchmark 2 (Python spec): Naive linear search specification for binary search refinement.
-/

set_option autoImplicit false

namespace GeneratedSpecs.BinarySearch

open SpecCore

def linear_search_pre (a : Array (Int)) (_target : Int) : Prop :=
  (SpecCore.Sorted (a))

def linear_search_post (a : Array (Int)) (target : Int) (res : Option (Int)) : Prop :=
  ((res) = ((((SpecCore.FirstIndexOf (a) (target))).map (fun n => (n : Int)))))

/-- Naive reference specification returning the leftmost index of `target` in `a`. -/
def linear_search_spec (a : Array (Int)) (target : Int) : Option (Int) :=
  (((SpecCore.FirstIndexOf (a) (target))).map (fun n => (n : Int)))

end GeneratedSpecs.BinarySearch
