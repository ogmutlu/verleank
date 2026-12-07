import SpecCore

/-!
# Benchmark 5: Total Floored Division & Tail-Lookup Array Transform — Read-Only Specification

Models a pure total specification using Lean stdlib floored integer arithmetic (`Int.fdiv`,
`Int.fmod`) and `Option` error handling, paired with a `UInt64`
conditional-refinement precondition.
-/

namespace Benchmarks.PyDivIndexing

open SpecCore

/-- Upper bound `2^63` guaranteeing `x / d + tail % d < 2^64` without overflow. -/
def HalfUInt64 : Int :=
  (UInt64.size : Int) / 2

/-- Conditional refinement precondition ensuring non-empty input, positive divisor, and zero `UInt64` overflow. -/
def pyTransformPre (xs : Array Int) (d : Int) : Prop :=
  0 < xs.size ∧ 0 < d ∧ d < HalfUInt64 ∧
  ForallInRange xs 0 xs.size (fun x => 0 ≤ x ∧ x < HalfUInt64)

instance instDecidablePyTransformPre (xs : Array Int) (d : Int) :
    Decidable (pyTransformPre xs d) :=
  inferInstanceAs
    (Decidable (0 < xs.size ∧ 0 < d ∧ d < HalfUInt64 ∧
      ForallInRange xs 0 xs.size (fun x => 0 ≤ x ∧ x < HalfUInt64)))

/--
Pure total specification returning `none` if `xs` is empty or `d == 0`, and otherwise
`some (xs.map fun x => x.fdiv d + (xs[xs.size - 1]).fmod d)`.
-/
def pyTransformSpec (xs : Array Int) (d : Int) : Option (Array Int) :=
  if hpos : 0 < xs.size then
    if d == 0 then
      none
    else
      let tail := xs[xs.size - 1]
      let rem := Int.fmod tail d
      some (xs.map (fun x => Int.fdiv x d + rem))
  else
    none

end Benchmarks.PyDivIndexing
