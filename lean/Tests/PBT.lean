import SpecCore
import SpecCore.PBT
import Benchmarks.ISqrt.Spec
import Benchmarks.ISqrt.Impl
import Benchmarks.BinarySearch.Spec
import Benchmarks.BinarySearch.Impl

open SpecCore SpecCore.PBT
open Benchmarks.ISqrt
open Benchmarks.BinarySearch

def main : IO Unit := do
  runSuite [
    -- SpecCore basic predicate sanity
    checkPropIO "SpecCore.Order: qsort produces Sorted"
      (∀ (xs : Array Int), Sorted (xs.qsort (· < ·))),
    checkPropIO "SpecCore.Bag: qsort preserves Perm"
      (∀ (xs : Array Int), Perm (xs.qsort (· < ·)) xs),
    checkPropIO "SpecCore.Frame: EqOutside after set"
      (∀ (xs : Array Int) (i : Nat) (v : Int),
        (h : i < xs.size) → EqOutside (xs.set i v h) xs i (i + 1)),

    -- Benchmark 1: ISqrt
    checkPropIO "ISqrt: isqrtImpl satisfies isqrtPost"
      (∀ (n : Nat), isqrtPost n (isqrtImpl n)),
    expectFailsIO "ISqrt: off-by-one mutant rejected by isqrtPost"
      (∀ (n : Nat), isqrtPost n (isqrtImpl n + 1)),

    -- Benchmark 2: BinarySearch
    checkPropIO "BinarySearch: binarySearchImpl refines linearSearchSpec on sorted arrays"
      (∀ (xs : Array Int) (target : Int),
        let sorted := xs.qsort (· < ·)
        binarySearchImpl sorted target = linearSearchSpec sorted target),
    expectFailsIO "BinarySearch: wrong constant mutant rejected"
      (∀ (xs : Array Int) (target : Int),
        let sorted := xs.qsort (· < ·)
        (none : Option Nat) = linearSearchSpec sorted target)
  ]
