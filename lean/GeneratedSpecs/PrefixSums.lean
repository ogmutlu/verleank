import SpecCore

/-!
Benchmark 4 (Python spec): Prefix sums and sliding-window maximum sum via `pyspec.predicates`.
-/

namespace GeneratedSpecs.PrefixSums

open SpecCore

def prefix_sums_post (a : Array (Int)) (res : Array (Int)) : Prop :=
  ((((((res).size : Int)) = (((((a).size : Int)) + (1))))) ∧ ((∀ (i : Int), ((((0) ≤ (i))) → (((i) < (((((a).size : Int)) + (1))))) → (((((res)[Int.toNat (i)]!)) = ((SpecCore.SumRange (a) ((Int.toNat (0))) ((Int.toNat (i)))))))))))

/-- Naive O(n^2) prefix sums recomputing `sum_range(a, 0, i)` for each prefix. -/
def prefix_sums_spec (a : Array (Int)) : Array (Int) := Id.run do
  let mut out := (#[] : Array (Int))
  for _i_nat in [0:Int.toNat ((((a).size : Int) + 1))] do
    let i : Int := (_i_nat : Int)
    out := out.push ((SpecCore.SumRange (a) ((Int.toNat (0))) ((Int.toNat (i)))))
  return out

def max_window_sum_pre (a : Array (Int)) (k : Int) : Prop :=
  ((((0) < (k))) ∧ (((k) ≤ (((a).size : Int)))))

/-- Naive O(n * k) sliding-window maximum sum over all length-k subarrays. -/
def max_window_sum_spec (a : Array (Int)) (k : Int) : Option (Int) := Id.run do
  if ((decide ((k) ≤ (0))) || (decide ((((a).size : Int)) < (k)))) then
    return none
  let mut windows := (#[] : Array (Int))
  for _i_nat in [0:Int.toNat (((((a).size : Int) - k) + 1))] do
    let i : Int := (_i_nat : Int)
    windows := windows.push ((SpecCore.SumRange (a) ((Int.toNat (i))) ((Int.toNat ((i + k))))))
  return (SpecCore.MaxRange (windows) ((Int.toNat (0))) ((Int.toNat (((windows).size : Int)))))

end GeneratedSpecs.PrefixSums
