import Std.WP
import SpecCore
import PyCompat

/-!
# Benchmark 5: Safe Floored Division & Negative-Indexing Array Transform — Read-Only Specification

Models a Python-sourced specification using `PyCompat` (`pyGet`, `pyDiv`, `pyMod` with negative
indexing and `PyError` checks) paired with a `UInt64` conditional-refinement precondition.
-/

set_option experimental.intrinsic true

namespace Benchmarks.PyDivIndexing

open PyCompat SpecCore

/-- Upper bound `2^63` guaranteeing `x / d + tail % d < 2^64` without overflow. -/
def HalfUInt64 : Int :=
  (UInt64.size : Int) / 2

/-- Conditional refinement precondition ensuring zero exceptions and zero `UInt64` overflow. -/
def pyTransformPre (xs : Array Int) (d : Int) : Prop :=
  0 < xs.size ∧ 0 < d ∧ d < HalfUInt64 ∧
  ForallInRange xs 0 xs.size (fun x => 0 ≤ x ∧ x < HalfUInt64)

instance instDecidablePyTransformPre (xs : Array Int) (d : Int) :
    Decidable (pyTransformPre xs d) :=
  inferInstanceAs
    (Decidable (0 < xs.size ∧ 0 < d ∧ d < HalfUInt64 ∧
      ForallInRange xs 0 xs.size (fun x => 0 ≤ x ∧ x < HalfUInt64)))

/--
Python-faithful executable specification:
```python
def transform_with_tail(xs: list[int], d: int) -> list[int]:
    tail = xs[-1]
    rem = tail % d
    out = []
    for i in range(len(xs)):
        out.append((xs[i] // d) + rem)
    return out
```
-/
def pyTransformSpec (xs : Array Int) (d : Int) : Except PyError (Array Int) := do
  let tail ← pyGet xs (-1)
  let rem ← pyMod tail d
  let mut out := Array.mkEmpty xs.size
  let mut i := 0
  while i < xs.size
    decreasing xs.size - i
  do
    let x ← pyGet xs (i : Int)
    let q ← pyDiv x d
    out := out.push (q + rem)
    i := i + 1
  return out

end Benchmarks.PyDivIndexing
