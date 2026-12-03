import SpecCore

/-!
# Benchmark 4: Prefix Sums & Sliding-Window Max Sum — Read-Only Specification

Naive reference specifications using `SpecCore.SumRange` and `SpecCore.MaxRange`
(standalone `SpecCore`, zero `PyCompat`).
-/

namespace Benchmarks.PrefixSums

/-- Naive `O(n²)` prefix sums: entry `i` is `SumRange a 0 i`. -/
def prefixSumsSpec (a : Array Int) : Array Int :=
  Array.ofFn (fun i : Fin (a.size + 1) => SpecCore.SumRange a 0 i.val)

/-- Array of all length-`k` contiguous window sums over `a`. -/
def windowSumsSpec (a : Array Int) (k : Nat) : Array Int :=
  Array.ofFn (fun i : Fin (a.size - k + 1) => SpecCore.SumRange a i.val (i.val + k))

/-- Precondition for sliding-window max sum: window size `k` fits inside `a`. -/
def maxWindowSumPre (a : Array Int) (k : Nat) : Prop :=
  0 < k ∧ k ≤ a.size

instance instDecidableMaxWindowSumPre (a : Array Int) (k : Nat) :
    Decidable (maxWindowSumPre a k) :=
  inferInstanceAs (Decidable (0 < k ∧ k ≤ a.size))

/-- Naive `O(n · k)` sliding-window max sum using `SumRange` and `MaxRange`. -/
def maxWindowSumSpec (a : Array Int) (k : Nat) : Option Int :=
  if 0 < k ∧ k ≤ a.size then
    SpecCore.MaxRange (windowSumsSpec a k) 0 (a.size - k + 1)
  else
    none

end Benchmarks.PrefixSums
