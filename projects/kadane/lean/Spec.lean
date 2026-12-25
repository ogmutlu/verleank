import Aeneas
import Kadane.Types
import SpecCore.Aggregate

open Aeneas Aeneas.Std

namespace Spec

/-- Sum of the slice `xs[i..j]`. -/
def sliceSum (xs : Slice I64) (i j : Nat) : Int :=
  SpecCore.SumRange (xs.val.map IScalar.val).toArray i j

/-- The list is not empty. -/
def max_subarray_pre (xs : Slice I64) : Prop :=
  0 < xs.length

/-- `res` is the sum of some non-empty slice, and no slice has a larger sum. -/
def max_subarray_post (xs : Slice I64) (res : I128) : Prop :=
  (∃ i j, i < j ∧ j ≤ xs.length ∧ sliceSum xs i j = res.val) ∧
  (∀ i j, i < j → j ≤ xs.length → sliceSum xs i j ≤ res.val)

/-- The loop runs at most once per number. -/
def max_subarray_time_bound (xs : Slice I64) : Nat :=
  xs.length

end Spec
