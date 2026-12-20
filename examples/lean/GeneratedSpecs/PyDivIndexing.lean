import SpecCore

/-!
Benchmark 5 (Python spec): Total floored division and tail lookup with UInt64 precondition.
-/

set_option autoImplicit false

namespace GeneratedSpecs.PyDivIndexing

open SpecCore

def HALF_UINT64 : Int :=
  (9223372036854775808 : Int)

def py_transform_pre (xs : Array (Int)) (d : Int) : Prop :=
  (((((0 : Int)) < (((xs).size : Int)))) ∧ ((((0 : Int)) < (d))) ∧ (((d) < (HALF_UINT64))) ∧ ((SpecCore.ForallInRange (xs) ((Int.toNat ((0 : Int)))) ((Int.toNat (((xs).size : Int)))) ((fun x => (((((0 : Int)) ≤ (x))) ∧ (((x) < (HALF_UINT64)))))))))

/-- Compute `[fdiv(x, d) + (tail % d) for x in xs]` totally (`None` if `xs` is empty or `d == 0`). -/
def py_transform_spec (xs : Array (Int)) (d : Int) : Option (Array (Int)) := Id.run do
  let mut tail_opt := ((if ((((xs).size : Int) - (1 : Int))) < 0 then none else (xs)[Int.toNat ((((xs).size : Int) - (1 : Int)))]?) : Option (Int))
  match tail_opt with
  | none =>
    return none
  | (some (tail)) =>
    let mut rem_opt := ((if (d) == 0 then none else some (Int.fmod (tail) (d))) : Option (Int))
    match rem_opt with
    | none =>
      return none
    | (some (rem)) =>
      return (some (((xs).attach.map (fun ⟨x, _⟩ => ((Int.fdiv (x) (d)) + rem)))))

end GeneratedSpecs.PyDivIndexing
