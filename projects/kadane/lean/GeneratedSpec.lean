import SpecCore

set_option autoImplicit false

namespace GeneratedSpec

open SpecCore

/-- The largest sum, found by adding up every slice. -/
def try_every_slice (xs : Array (Int)) : Int := Id.run do
  let mut best := ((SpecCore.SumRange (xs) ((Int.toNat ((0 : Int)))) ((Int.toNat ((1 : Int))))) : Int)
  for _i_nat in [0:Int.toNat (((xs).size : Int))] do
    let i : Int := (_i_nat : Int)
    let _j_lo : Int := ((i + (1 : Int)))
    for _j_off in [0:Int.toNat (((((xs).size : Int) + (1 : Int))) - _j_lo)] do
      let j : Int := _j_lo + (_j_off : Int)
      best := (max (best) ((SpecCore.SumRange (xs) ((Int.toNat (i))) ((Int.toNat (j))))))
  return best

/-- The loop may run at most once per number. -/
def max_subarray_time_bound (xs : Array (Int)) : Int :=
  ((xs).size : Int)

def max_subarray_pre (xs : Array (Int)) : Prop :=
  (((0 : Int)) < (((xs).size : Int)))

/-- Largest sum of a non-empty slice of `xs`. -/
def max_subarray_post (xs : Array (Int)) (res : Int) : Prop :=
  ((res) = ((try_every_slice (xs))))

end GeneratedSpec
