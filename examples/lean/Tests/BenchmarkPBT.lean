import SpecCore
import SpecCore.PBT
import Benchmarks.ISqrt.Spec
import Benchmarks.ISqrt.Impl
import Benchmarks.BinarySearch.Spec
import Benchmarks.BinarySearch.Impl
import Benchmarks.Sort.Spec
import Benchmarks.Sort.Impl
import Benchmarks.PrefixSums.Spec
import Benchmarks.PrefixSums.Impl
import Benchmarks.PyDivIndexing.Spec
import Benchmarks.PyDivIndexing.Impl
import Benchmarks.GraphReachability.Spec
import Benchmarks.GraphReachability.Impl

open SpecCore SpecCore.PBT
open Benchmarks.ISqrt
open Benchmarks.BinarySearch
open Benchmarks.Sort
open Benchmarks.PrefixSums
open Benchmarks.PyDivIndexing
open Benchmarks.GraphReachability

def main : IO Unit := do
  runSuite [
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
        (none : Option Nat) = linearSearchSpec sorted target),

    -- Benchmark 3: Sort
    checkPropIO "Sort: sortImpl satisfies sortPost (Sorted ∧ Perm)"
      (∀ (xs : Array Int), sortPost xs (sortImpl xs)),
    expectFailsIO "Sort: identity mutant rejected by sortPost"
      (∀ (xs : Array Int), sortPost xs xs),
    expectFailsIO "Sort: empty-array mutant rejected by Perm"
      (∀ (xs : Array Int), sortPost xs #[]),

    -- Benchmark 4: PrefixSums & Sliding-Window Max Sum
    checkPropIO "PrefixSums: prefixSumsImpl refines prefixSumsSpec"
      (∀ (xs : Array Int), prefixSumsImpl xs = prefixSumsSpec xs),
    checkPropIO "PrefixSums: maxWindowSumImpl refines maxWindowSumSpec"
      (∀ (xs : Array Int) (k : Nat), maxWindowSumImpl xs k = maxWindowSumSpec xs k),

    -- Benchmark 5: PyDivIndexing (pure total Option + UInt64 conditional refinement)
    checkPropIO "PyDivIndexing: fastTransformImpl refines pyTransformSpec on valid inputs"
      (∀ (xs : Array Nat) (d : Nat),
        let ixs : Array Int := (xs.push 1).map (fun (n : Nat) => (n : Int))
        let id : Int := ((d + 1 : Nat) : Int)
        some (fastTransformImpl ixs id) = pyTransformSpec ixs id),
    checkPropIO "PyDivIndexing: empty array returns none"
      (∀ (d : Int), pyTransformSpec #[] d = none),
    checkPropIO "PyDivIndexing: zero divisor returns none"
      (∀ (xs : Array Int), 0 < xs.size → pyTransformSpec xs 0 = none),

    -- Benchmark 6: GraphReachability (non-executable inductive Reachable -> decidable DFS properties)
    checkPropIO "GraphReachability: reflexivity on valid vertices"
      (∀ (adj : Array (Array Nat)) (u : Nat),
        let g : Graph := ⟨adj.push #[]⟩
        let u' := u % g.adj.size
        reachImpl g u' u' = true),
    checkPropIO "GraphReachability: direct edge implies reachability"
      (∀ (adj : Array (Array Nat)) (u v : Nat),
        let base := adj.push #[]
        let u' := u % base.size
        let v' := v % base.size
        let adj' := base.modify u' (fun ns => ns.push v')
        reachImpl ⟨adj'⟩ u' v' = true),
    checkPropIO "GraphReachability: two-hop path implies reachability (transitivity)"
      (∀ (adj : Array (Array Nat)) (u w v : Nat),
        let base := adj.push #[]
        let n := base.size
        let u' := u % n
        let w' := w % n
        let v' := v % n
        let adj' := (base.modify u' (fun ns => ns.push w')).modify w' (fun ns => ns.push v')
        reachImpl ⟨adj'⟩ u' v' = true),
    checkPropIO "GraphReachability: disconnected vertices return false"
      (∀ (n : Nat),
        let k := n % 12 + 2
        let g : Graph := ⟨Array.replicate k #[]⟩
        reachImpl g 0 (k - 1) = false)
  ]
