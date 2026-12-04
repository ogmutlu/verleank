import SpecCore
import SpecCore.PBT
import PyCompat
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
import GeneratedSpecs.TranspilerCore
import Benchmarks.TranspilerProof

open SpecCore SpecCore.PBT
open PyCompat
open Benchmarks.ISqrt
open Benchmarks.BinarySearch
open Benchmarks.Sort
open Benchmarks.PrefixSums
open Benchmarks.PyDivIndexing
open Benchmarks.GraphReachability
open GeneratedSpecs.TranspilerCore
open Benchmarks.TranspilerProof

private def emptyFnEnv : FnEnv := fun _ _ => .vNone

private def exceptValEq : Except PyError Val → Except PyError Val → Bool
  | .ok v1, .ok v2 => v1 == v2
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

private def toValArray (xs : Array Int) : Val :=
  .vArray (xs.map Val.vInt)

private def mkPureLoopFunc : PyFunc :=
  ⟨"pure_loop",
    #[⟨"x", .PTInt⟩, ⟨"y", .PTInt⟩, ⟨"n", .PTInt⟩],
    .PTInt,
    #[.PSLet "acc" (.PEInt 0),
      .PSLet "arr" (.PEList #[]),
      .PSForRange "i" (.PEInt 0) (.PEVar "n")
        #[.PSIf (.PECmp .CmpLt (.PEVar "i") (.PEVar "x"))
            #[.PSLet "acc" (.PEBinOp .OpAdd (.PEVar "acc") (.PEBinOp .OpMul (.PEVar "i") (.PEVar "y")))]
            #[.PSAppend "arr" (.PEBinOp .OpSub (.PEVar "i") (.PEVar "x"))]],
      .PSReturn (.PEBinOp .OpAdd (.PEVar "acc") (.PELen (.PEVar "arr")))], #[], "", ""⟩

private def mkFallibleFunc : PyFunc :=
  ⟨"fallible_fn",
    #[⟨"x", .PTInt⟩, ⟨"d", .PTInt⟩, ⟨"i", .PTInt⟩, ⟨"xs", .PTList .PTInt⟩],
    .PTInt,
    #[.PSLet "q" (.PEBinOp .OpFloorDiv (.PEVar "x") (.PEVar "d")),
      .PSLet "r" (.PEBinOp .OpMod (.PEVar "x") (.PEVar "d")),
      .PSSet "xs" (.PEVar "i") (.PEBinOp .OpAdd (.PEVar "q") (.PEVar "r")),
      .PSLet "tail" (.PESlice (.PEVar "xs") true (.PEInt 0) false (.PEInt 0)),
      .PSReturn (.PEBinOp .OpAdd (.PEGet (.PEVar "tail") (.PEInt (-1))) (.PELen (.PEVar "tail")))], #[], "", ""⟩

private def mkRhsFirstSetFunc : PyFunc :=
  ⟨"rhs_first_set",
    #[⟨"d", .PTInt⟩, ⟨"i", .PTInt⟩, ⟨"xs", .PTList .PTInt⟩],
    .PTInt,
    #[.PSSet "xs" (.PEBinOp .OpFloorDiv (.PEInt 1) (.PEVar "d")) (.PEGet (.PEVar "xs") (.PEVar "i")),
      .PSReturn (.PELen (.PEVar "xs"))], #[], "", ""⟩

private def mkLoopCaptureFunc : PyFunc :=
  ⟨"loop_capture",
    #[⟨"x", .PTInt⟩, ⟨"step", .PTInt⟩],
    .PTInt,
    #[.PSLet "total" (.PEInt 0),
      .PSForRange "i" (.PEVar "x") (.PEBinOp .OpAdd (.PEVar "x") (.PEInt 4))
        #[.PSLet "total" (.PEBinOp .OpAdd (.PEVar "total") (.PEVar "i")),
          .PSLet "x" (.PEBinOp .OpAdd (.PEVar "x") (.PEVar "step"))],
      .PSReturn (.PEVar "total")], #[], "", ""⟩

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
    checkPropIO "SpecCore.Aggregate: SumRange split identity"
      (∀ (xs : Array Int) (mid : Nat),
        mid ≤ xs.size → SumRange xs 0 xs.size = SumRange xs 0 mid + SumRange xs mid xs.size),
    checkPropIO "SpecCore.Aggregate: MaxRange matches IsMaxInRange"
      (∀ (xs : Array Int),
        (match MaxRange xs 0 xs.size with
         | none => decide (xs.size = 0)
         | some m => decide (IsMaxInRange xs 0 xs.size m)) = true),
    checkPropIO "SpecCore.Search: FirstIndexOf matches ExistsInRange"
      (∀ (xs : Array Int) (target : Int),
        (FirstIndexOf xs target).isSome ↔ ExistsInRange xs 0 xs.size (fun x => x = target)),

    -- PyCompat arithmetic & indexing sanity
    checkPropIO "PyCompat: pyDiv/pyMod Euclidean identity (a = b * q + r)"
      (∀ (a b : Int), b ≠ 0 →
        (match pyDiv a b, pyMod a b with
         | .ok q, .ok r => decide (a = b * q + r)
         | _, _ => false) = true),
    checkPropIO "PyCompat: pyGet(-1) returns last element"
      (∀ (xs : Array Int), (h : 0 < xs.size) →
        pyGet xs (-1) = Except.ok (xs[xs.size - 1]'(by omega))),
    checkPropIO "PyCompat: pySlice length bounded by input size"
      (∀ (xs : Array Int) (s e : Int),
        (pySlice xs (some s) (some e)).size ≤ xs.size),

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

    -- Benchmark 5: PyDivIndexing (PyCompat + UInt64 conditional refinement)
    checkPropIO "PyDivIndexing: fastTransformImpl refines pyTransformSpec on valid inputs"
      (∀ (xs : Array Nat) (d : Nat),
        let ixs : Array Int := (xs.push 1).map (fun (n : Nat) => (n : Int))
        let id : Int := ((d + 1 : Nat) : Int)
        Except.ok (fastTransformImpl ixs id) = pyTransformSpec ixs id),
    checkPropIO "PyDivIndexing: empty array raises IndexError"
      (∀ (d : Int), pyTransformSpec #[] d = Except.error .indexError),
    checkPropIO "PyDivIndexing: zero divisor raises ZeroDivisionError"
      (∀ (xs : Array Int), 0 < xs.size → pyTransformSpec xs 0 = Except.error .zeroDivisionError),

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
        reachImpl g 0 (k - 1) = false),

    -- TranspilerCore (Slice 1): Statement & Function Big-Step Semantic Preservation PBT
    checkPropIO "TranspilerCore: pure loop/if/append PyFunc preserves big-step semantics"
      (∀ (x y : Int) (n : Nat),
        let n' : Int := (n % 8 : Nat)
        let args : List Val := [.vInt x, .vInt y, .vInt n']
        let lf := transpile_func_spec mkPureLoopFunc
        exceptValEq (evalLeanFunc emptyFnEnv lf args) (evalPyFunc emptyFnEnv mkPureLoopFunc args) = true),
    checkPropIO "TranspilerCore: fallible div/mod/set/slice/get PyFunc preserves values & PyErrors"
      (∀ (x d i : Int) (xs : Array Int),
        let args : List Val := [.vInt x, .vInt d, .vInt i, toValArray xs]
        let lf := transpile_func_spec mkFallibleFunc
        exceptValEq (evalLeanFunc emptyFnEnv lf args) (evalPyFunc emptyFnEnv mkFallibleFunc args) = true),
    checkPropIO "TranspilerCore: PSSet RHS-first evaluation order preserved on errors"
      (∀ (d i : Int) (xs : Array Int),
        let args : List Val := [.vInt d, .vInt i, toValArray xs]
        let lf := transpile_func_spec mkRhsFirstSetFunc
        exceptValEq (evalLeanFunc emptyFnEnv lf args) (evalPyFunc emptyFnEnv mkRhsFirstSetFunc args) = true),
    checkPropIO "TranspilerCore: for-range captures lo once despite body mutation"
      (∀ (x step : Int),
        let args : List Val := [.vInt x, .vInt step]
        let lf := transpile_func_spec mkLoopCaptureFunc
        exceptValEq (evalLeanFunc emptyFnEnv lf args) (evalPyFunc emptyFnEnv mkLoopCaptureFunc args) = true),
    checkPropIO "TranspilerCore: a fallible Boolean operand is evaluated only if needed"
      (∀ (flag : Bool) (d : Int) (xs : Array Int),
        let pf : PyFunc := ⟨"guard", #[⟨"flag", .PTBool⟩, ⟨"d", .PTInt⟩, ⟨"xs", .PTList .PTInt⟩],
          .PTBool, #[.PSReturn (.PEBinOp .OpOr (.PEVar "flag")
            (.PECmp .CmpEq (.PEBinOp .OpFloorDiv (.PEGet (.PEVar "xs") (.PEInt 0)) (.PEVar "d"))
              (.PEInt 0)))], #[], "", ""⟩
        let args : List Val := [.vBool flag, .vInt d, toValArray xs]
        exceptValEq (evalLeanFunc emptyFnEnv (transpile_func_spec pf) args)
          (evalPyFunc emptyFnEnv pf args) = true),
    expectFailsIO "TranspilerCore: eager Boolean lowering changes a skipped error into an exception"
      (∀ (n : Int),
        let pf : PyFunc := ⟨"guard", #[⟨"n", .PTInt⟩], .PTBool, #[.PSReturn
          (.PEBinOp .OpOr (.PEBool true)
            (.PECmp .CmpEq (.PEBinOp .OpFloorDiv (.PEVar "n") (.PEInt 0)) (.PEInt 0)))], #[], "", ""⟩
        let eager : LeanFunc := ⟨"guard", #[⟨"n", .LTInt⟩], .LTExcept .LTBool, true, #[
          .LSBind "_t0" (.MOPyDiv (.LEVar "n") (.LEInt 0)), .LSReturn (.LEBool true)], #[], "", ""⟩
        exceptValEq (evalLeanFunc emptyFnEnv eager [.vInt n]) (evalPyFunc emptyFnEnv pf [.vInt n])
          = true),
    checkPropIO "TranspilerCore: case bindings and element iteration preserve order"
      (∀ (seed : Int) (xs : Array Int),
        let pf : PyFunc := ⟨"sum", #[⟨"seed", .PTInt⟩, ⟨"xs", .PTList .PTInt⟩], .PTInt, #[
          .PSForElem "x" (.PEVar "xs") #[
            .PSMatch (.PEApply (.PrimCtor "Value" #[0]) #[.PEVar "x"])
              #[(.PatCtor "Value" #[.PatCapture "value"],
                 #[.PSLet "seed" (.PEBinOp .OpAdd (.PEVar "seed") (.PEVar "value"))])]],
          .PSReturn (.PEVar "seed")], #[], "", ""⟩
        let args : List Val := [.vInt seed, toValArray xs]
        exceptValEq (evalLeanFunc emptyFnEnv (transpile_func_spec pf) args)
          (evalPyFunc emptyFnEnv pf args) = true),
    expectFailsIO "TranspilerCore: reversed constructor fields change projection results"
      (∀ (x y : Int),
        let pf : PyFunc := ⟨"first", #[⟨"x", .PTInt⟩, ⟨"y", .PTInt⟩], .PTInt, #[
          .PSReturn (.PEApply (.PrimField "first" 0) #[
            .PEApply (.PrimCtor "Pair.mk" #[0, 1]) #[.PEVar "x", .PEVar "y"]])], #[], "", ""⟩
        let bad : LeanFunc := ⟨"first", #[⟨"x", .LTInt⟩, ⟨"y", .LTInt⟩], .LTInt, false, #[
          .LSReturn (.LEApply (.PrimField "first" 0) #[
            .LEApply (.PrimCtor "Pair.mk" #[1, 0]) #[.LEVar "x", .LEVar "y"]])], #[], "", ""⟩
        let args : List Val := [.vInt x, .vInt y]
        exceptValEq (evalLeanFunc emptyFnEnv bad args) (evalPyFunc emptyFnEnv pf args) = true),
    checkPropIO "TranspilerCore: measured while re-evaluates its condition after mutation"
      (∀ (n : Int) (xs : Array Int),
        let pf : PyFunc := ⟨"loop", #[⟨"n", .PTInt⟩, ⟨"xs", .PTList .PTInt⟩], .PTInt, #[
          .PSLet "acc" (.PEInt 0),
          .PSWhile (.PECmp .CmpGt (.PEVar "n") (.PEInt 0)) (.PEVar "n") #[
            .PSLet "acc" (.PEBinOp .OpAdd (.PEVar "acc") (.PEGet (.PEVar "xs") (.PEInt 0))),
            .PSLet "n" (.PEBinOp .OpSub (.PEVar "n") (.PEInt 1))],
          .PSReturn (.PEVar "acc")], #[], "", ""⟩
        let args : List Val := [.vInt (n % 8), toValArray xs]
        exceptValEq (evalLeanFunc emptyFnEnv (transpile_func_spec pf) args)
          (evalPyFunc emptyFnEnv pf args) = true),
    checkPropIO "TranspilerCore: contract lowering retains quantifiers and comparisons"
      (∀ limit : Int,
        let body := LogicExpr.LogicBind "forall" #[⟨"n", .PTInt⟩] true
          (.LogicOp "le" #[.LogicName "n", .LogicInt limit])
        let d : PyLogicDecl := ⟨"upper_bound", 0, "def", #[], .PTProp, body, #[], ""⟩
        ((lower_logic_decl_spec d).body == body) = true),
    expectFailsIO "TranspilerCore: replacing forall with exists changes the contract"
      (∀ limit : Int,
        let body := LogicExpr.LogicBind "forall" #[⟨"n", .PTInt⟩] true
          (.LogicOp "le" #[.LogicName "n", .LogicInt limit])
        let bad := LogicExpr.LogicBind "exists" #[⟨"n", .PTInt⟩] true
          (.LogicOp "le" #[.LogicName "n", .LogicInt limit])
        (bad == body) = true),
    expectFailsIO "TranspilerCore: broken OpAdd->OpSub mutant rejected by big-step semantics"
      (∀ (x y : Int),
        let pf : PyFunc := ⟨"add", #[⟨"x", .PTInt⟩, ⟨"y", .PTInt⟩], .PTInt,
          #[.PSReturn (.PEBinOp .OpAdd (.PEVar "x") (.PEVar "y"))], #[], "", ""⟩
        let badLf : LeanFunc := ⟨"add", #[⟨"x", .LTInt⟩, ⟨"y", .LTInt⟩], .LTInt, false,
          #[.LSReturn (.LEBinOp .OpSub (.LEVar "x") (.LEVar "y"))], #[], "", ""⟩
        let args : List Val := [.vInt x, .vInt y]
        exceptValEq (evalLeanFunc emptyFnEnv badLf args) (evalPyFunc emptyFnEnv pf args) = true)
  ]
