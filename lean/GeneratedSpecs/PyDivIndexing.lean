import SpecCore
import PyCompat

/-!
Benchmark 5 (Python spec): Floored division and negative indexing with UInt64 precondition.
-/

namespace GeneratedSpecs.PyDivIndexing

open SpecCore PyCompat

def HALF_UINT64 : Int :=
  9223372036854775808

def py_transform_pre (xs : Array (Int)) (d : Int) : Prop :=
  ((((0) < (((xs).size : Int)))) ∧ (((0) < (d))) ∧ (((d) < (HALF_UINT64))) ∧ ((SpecCore.ForallInRange (xs) ((Int.toNat (0))) ((Int.toNat (((xs).size : Int)))) ((fun x => ((((0) ≤ (x))) ∧ (((x) < (HALF_UINT64)))))))))

/-- Compute `(xs[i] // d) + (xs[-1] % d)` using Python floored arithmetic and negative indexing. -/
def py_transform_spec (xs : Array (Int)) (d : Int) : Except PyError (Array (Int)) := do
  let _t0 ← pyGet (xs) ((-(1)))
  let mut tail := (_t0 : Int)
  let _t1 ← pyMod (tail) (d)
  let mut rem := (_t1 : Int)
  let mut out := (#[] : Array (Int))
  for _i_nat in [0:Int.toNat (((xs).size : Int))] do
    let i : Int := (_i_nat : Int)
    let _t2 ← pyGet (xs) (i)
    let _t3 ← pyDiv (_t2) (d)
    out := out.push ((_t3 + rem))
  return out

end GeneratedSpecs.PyDivIndexing
