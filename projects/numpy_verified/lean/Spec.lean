import Aeneas

/-!
Idiomatic, human-auditable Lean 4 specification for `numpy_verified`
(`take_wrap` and `arange_i64`) in Aeneas types.

No `GeneratedSpec`, `RustBridge`, or `NumpyVerified.Funs` imports.
Biconditional / equality adapter equivalences (`Spec.* ↔ GeneratedSpec.*` via `RustBridge`)
are proved in `SpecEquiv.lean`.
-/

open Aeneas Aeneas.Std

namespace Spec

/-- Exact element count of the half-open arithmetic progression `[start, stop)` with step `step`. -/
def arangeLen (start stop step : Int) : Int :=
  if step > 0 then
    if start ≥ stop then 0 else 1 + Int.fdiv (stop - start - 1) step
  else if step < 0 then
    if start ≤ stop then 0 else 1 + Int.fdiv (start - stop - 1) (-step)
  else
    0

/-- `take_wrap` requires a non-empty source slice `a`. -/
def take_wrap_pre (a : Slice I64) (_indices : Slice I64) : Prop :=
  0 < a.length

/-- Every output entry `res[k]` equals `a[indices[k] mod a.length]` (exact floored wrap). -/
def take_wrap_post (a : Slice I64) (indices : Slice I64) (res : alloc.vec.Vec I64) : Prop :=
  res.length = indices.length ∧
  ∀ (k : Nat) (hk : k < indices.val.length),
    res.val[k]? = a.val[(Int.fmod indices.val[k].val (a.length : Int)).toNat]?

/-- Worst-case loop iteration bound for `take_wrap`: `O(indices.length)`. -/
def take_wrap_time_bound (_a : Slice I64) (indices : Slice I64) : Nat :=
  indices.length

/-- `arange_i64` requires a non-zero `step` and exact progression length `≤ max_len`
(`max_len : Usize` is already non-negative). -/
def arange_i64_pre (start stop step : I64) (_max_len : Usize) : Prop :=
  step.val ≠ 0 ∧ arangeLen start.val stop.val step.val ≤ (_max_len.val : Int)

/-- Output has exact length `arangeLen start stop step` and entry `k` equals `start + k * step`. -/
def arange_i64_post (start stop step : I64) (_max_len : Usize) (res : alloc.vec.Vec I64) : Prop :=
  (res.length : Int) = arangeLen start.val stop.val step.val ∧
  ∀ (k : Nat) (hk : k < res.val.length),
    res.val[k].val = start.val + (k : Int) * step.val

/-- Worst-case loop iteration bound for `arange_i64`: `O(arangeLen start stop step)`. -/
def arange_i64_time_bound (start stop step : I64) (_max_len : Usize) : Nat :=
  (arangeLen start.val stop.val step.val).toNat

end Spec
