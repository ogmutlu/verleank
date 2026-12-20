import SpecCore

/-!
Benchmark 4 (Python spec): Prefix sums and sliding-window maximum sum via `pyspec.predicates`.
-/

set_option autoImplicit false

namespace GeneratedSpecs.PrefixSums

open SpecCore

def prefix_sums_post (a : Array (Int)) (res : Array (Int)) : Prop :=
  ((((((res).size : Int)) = (((((a).size : Int)) + ((1 : Int)))))) ∧ ((∀ (i : Int), (((((0 : Int)) ≤ (i))) → (((i) < (((((a).size : Int)) + ((1 : Int)))))) → (((((res)[Int.toNat (i)]!)) = ((SpecCore.SumRange (a) ((Int.toNat ((0 : Int)))) ((Int.toNat (i)))))))))))

/-- Naive O(n^2) prefix sums recomputing `sum_range(a, 0, i)` for each prefix. -/
def prefix_sums_spec (a : Array (Int)) : Array (Int) :=
  (Array.ofFn (n := Int.toNat ((((a).size : Int) + (1 : Int)))) (fun _i_idx => let i : Int := (_i_idx.val : Int); (SpecCore.SumRange (a) ((Int.toNat ((0 : Int)))) ((Int.toNat (i))))))

def max_window_sum_pre (a : Array (Int)) (k : Int) : Prop :=
  (((((0 : Int)) < (k))) ∧ (((k) ≤ (((a).size : Int)))))

/-- Naive O(n * k) sliding-window maximum sum over all length-k subarrays. -/
def max_window_sum_spec (a : Array (Int)) (k : Int) : Option (Int) := Id.run do
  if ((decide ((k) ≤ ((0 : Int)))) || (decide ((((a).size : Int)) < (k)))) then
    return none
  let mut windows := ((Array.ofFn (n := Int.toNat (((((a).size : Int) - k) + (1 : Int)))) (fun _i_idx => let i : Int := (_i_idx.val : Int); (SpecCore.SumRange (a) ((Int.toNat (i))) ((Int.toNat ((i + k))))))) : Array (Int))
  return (SpecCore.MaxRange (windows) ((Int.toNat ((0 : Int)))) ((Int.toNat (((windows).size : Int)))))

end GeneratedSpecs.PrefixSums
