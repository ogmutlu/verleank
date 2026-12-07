import Std.WP

/-!
# Benchmark 2: Binary Search — Fast `O(log n)` Lower-Bound Implementation

Finds the leftmost occurrence of `target` in a sorted array in `O(log n)` time
using native `do`-notation and a half-open search interval `[lo, hi)`.
-/

set_option experimental.intrinsic true

namespace Benchmarks.BinarySearch

/-- Monadic (`Id`) lower-bound binary search. -/
def binarySearchImplM (a : Array Int) (target : Int) : Id (Option Nat) := do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi
    decreasing hi - lo
  do
    let mid := lo + (hi - lo) / 2
    if h : mid < a.size then
      if a[mid] < target then
        lo := mid + 1
      else
        hi := mid
    else
      hi := mid
  if h : lo < a.size then
    if a[lo] == target then
      return some lo
    else
      return none
  else
    return none

/-- Pure entry point for `O(log n)` binary search. -/
def binarySearchImpl (a : Array Int) (target : Int) : Option Nat :=
  (binarySearchImplM a target).run

end Benchmarks.BinarySearch
