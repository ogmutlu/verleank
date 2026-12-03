import SpecCore

/-!
# Benchmark 2: Binary Search — Read-Only Refinement Specification

Naive `O(n)` linear scan reference specification under precondition `Sorted a`,
importing only `SpecCore` (zero `PyCompat`).
-/

namespace Benchmarks.BinarySearch

/-- Precondition: the input array is sorted in non-decreasing order. -/
def binarySearchPre (a : Array Int) (_target : Int) : Prop :=
  SpecCore.Sorted a

instance instDecidableBinarySearchPre (a : Array Int) (target : Int) :
    Decidable (binarySearchPre a target) :=
  inferInstanceAs (Decidable (SpecCore.Sorted a))

/-- Naive `O(n)` linear scan returning the leftmost index of `target`, if present. -/
def linearSearchSpec (a : Array Int) (target : Int) : Option Nat :=
  go 0
where
  go (i : Nat) : Option Nat :=
    if h : i < a.size then
      if a[i] == target then some i
      else go (i + 1)
    else
      none
  termination_by a.size - i

end Benchmarks.BinarySearch
