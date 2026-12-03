import Std.WP

/-!
# Benchmark 1: Integer Square Root — Fast Binary Search Implementation

Computes `⌊√n⌋` in `O(log n)` time via binary search in native `do`-notation.
-/

set_option experimental.intrinsic true

namespace Benchmarks.ISqrt

/-- Monadic (`Id`) binary search implementation of integer square root. -/
def isqrtImplM (n : Nat) : Id Nat := do
  let mut lo := 0
  let mut hi := n + 1
  while lo + 1 < hi
    decreasing hi - lo
  do
    let mid := lo + (hi - lo) / 2
    if mid * mid ≤ n then
      lo := mid
    else
      hi := mid
  return lo

/-- Pure entry point for integer square root. -/
def isqrtImpl (n : Nat) : Nat :=
  (isqrtImplM n).run

end Benchmarks.ISqrt
