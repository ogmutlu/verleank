import Std.WP

/-!
# Benchmark 3: In-Place Array Sort — Insertion Sort Using `Array.swap`

Single-owner in-place insertion sort on `Array Int` using `Array.swap` (refcount = 1
in-place updates in compiled Lean code).
-/

set_option experimental.intrinsic true

namespace Benchmarks.Sort

/-- Check whether `arr[j]` should swap left with `arr[j - 1]`. -/
def shouldSwap (arr : Array Int) (j : Nat) : Bool :=
  if h : 0 < j ∧ j < arr.size then
    decide (arr[j] < arr[j - 1])
  else
    false

/-- Bubble element at index `i` leftward into the already-sorted prefix `[0, i)`. -/
def insertAtM (a : Array Int) (i : Nat) : Id (Array Int) := do
  let mut arr := a
  let mut j := i
  while shouldSwap arr j
    decreasing j
  do
    if h : 0 < j ∧ j < arr.size then
      arr := arr.swap (j - 1) j (by omega) (by omega)
      j := j - 1
    else
      j := 0
  return arr

/-- In-place insertion sort on `Array Int`. -/
def sortImplM (a : Array Int) : Id (Array Int) := do
  let n := a.size
  let mut arr := a
  let mut i := 1
  while i < n
    decreasing n - i
  do
    arr := ← insertAtM arr i
    i := i + 1
  return arr

/-- Pure entry point for in-place insertion sort. -/
def sortImpl (a : Array Int) : Array Int :=
  (sortImplM a).run

end Benchmarks.Sort
