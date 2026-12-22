import SpecCore
import SpecCore.PBT
import FFI.Codec
import FFI.Transpiler
import TranspilerCore
import TranspilerProof

open SpecCore SpecCore.PBT
open TranspilerCore
open TranspilerProof

private def emptyFnEnv : FnEnv := fun _ _ => .vNone

private def toValArray (xs : Array Int) : Val :=
  .vArray (xs.map Val.vInt)

private def mkPureLoopFunc : PyFunc :=
  ⟨"pure_loop",
    #[⟨"x", .PTInt⟩, ⟨"y", .PTInt⟩, ⟨"n", .PTInt⟩],
    .PTInt,
    #[.PSLet "acc" (.PEInt 0),
      .PSLet "arr" (.PECompRange "i" (.PEInt 0) (.PEVar "n")
        (.PEBinOp .OpSub (.PEVar "i") (.PEVar "x")) true
        (.PECmp .CmpGe (.PEVar "i") (.PEVar "x"))),
      .PSForRange "i" (.PEInt 0) (.PEVar "n")
        #[.PSIf (.PECmp .CmpLt (.PEVar "i") (.PEVar "x"))
            #[.PSLet "acc" (.PEBinOp .OpAdd (.PEVar "acc") (.PEBinOp .OpMul (.PEVar "i") (.PEVar "y")))]
            #[]],
      .PSReturn (.PEBinOp .OpAdd (.PEVar "acc") (.PELen (.PEVar "arr")))], #[], "", ""⟩

private def mkTotalHelpersFunc : PyFunc :=
  ⟨"total_helpers_fn",
    #[⟨"x", .PTInt⟩, ⟨"d", .PTInt⟩, ⟨"i", .PTInt⟩, ⟨"xs", .PTList .PTInt⟩],
    .PTInt,
    #[.PSLet "q" (.PEApply .PrimFDiv #[.PEVar "x", .PEVar "d"]),
      .PSLet "r" (.PEApply .PrimFMod #[.PEVar "x", .PEVar "d"]),
      .PSLet "sliced" (.PEApply .PrimSlice #[.PEVar "xs", .PEInt 0, .PEVar "i"]),
      .PSLet "v" (.PEApply .PrimGetOr #[.PEVar "sliced", .PEInt 0, .PEInt (-1)]),
      .PSLet "mapped" (.PECompElem "e" (.PEVar "sliced") (.PEBinOp .OpAdd (.PEVar "e") (.PEVar "q")) false (.PEBool true)),
      .PSReturn (.PEBinOp .OpAdd (.PEBinOp .OpAdd (.PEVar "v") (.PEVar "r")) (.PELen (.PEVar "mapped")))], #[], "", ""⟩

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

    -- Total stdlib floored arithmetic & extract sanity
    checkPropIO "Stdlib: Int.fdiv/Int.fmod Euclidean identity holds for ALL integers (including b = 0)"
      (∀ (a b : Int), a = b * Int.fdiv a b + Int.fmod a b),
    checkPropIO "Stdlib: Array.extract length bounded by input size"
      (∀ (xs : Array Int) (s e : Int),
        (xs.extract s.toNat e.toNat).size ≤ xs.size),

    -- TranspilerCore: Pure Total Statement & Function Big-Step Semantic Preservation PBT
    checkPropIO "TranspilerCore: pure loop/if/comprehension PyFunc preserves big-step semantics"
      (∀ (x y : Int) (n : Nat),
        let n' : Int := (n % 8 : Nat)
        let args : List Val := [.vInt x, .vInt y, .vInt n']
        let lf := transpile_func_spec mkPureLoopFunc
        (evalLeanFunc emptyFnEnv lf args == evalPyFunc emptyFnEnv mkPureLoopFunc args) = true),
    checkPropIO "TranspilerCore: total fdiv/fmod/slice/get_or/comp PyFunc preserves big-step semantics"
      (∀ (x d i : Int) (xs : Array Int),
        let args : List Val := [.vInt x, .vInt d, .vInt i, toValArray xs]
        let lf := transpile_func_spec mkTotalHelpersFunc
        (evalLeanFunc emptyFnEnv lf args == evalPyFunc emptyFnEnv mkTotalHelpersFunc args) = true),
    checkPropIO "TranspilerCore: for-range captures lo once despite body rebinding"
      (∀ (x step : Int),
        let args : List Val := [.vInt x, .vInt step]
        let lf := transpile_func_spec mkLoopCaptureFunc
        (evalLeanFunc emptyFnEnv lf args == evalPyFunc emptyFnEnv mkLoopCaptureFunc args) = true),
    checkPropIO "TranspilerCore: PEIf conditional preserves big-step semantics"
      (∀ (flag : Bool) (a b : Int),
        let pf : PyFunc := ⟨"choose", #[⟨"flag", .PTBool⟩, ⟨"a", .PTInt⟩, ⟨"b", .PTInt⟩],
          .PTInt, #[.PSReturn (.PEIf (.PEVar "flag") (.PEVar "a") (.PEVar "b"))], #[], "", ""⟩
        let args : List Val := [.vBool flag, .vInt a, .vInt b]
        (evalLeanFunc emptyFnEnv (transpile_func_spec pf) args == evalPyFunc emptyFnEnv pf args) = true),
    checkPropIO "TranspilerCore: case bindings and element iteration preserve order"
      (∀ (seed : Int) (xs : Array Int),
        let pf : PyFunc := ⟨"sum", #[⟨"seed", .PTInt⟩, ⟨"xs", .PTList .PTInt⟩], .PTInt, #[
          .PSForElem "x" (.PEVar "xs") #[
            .PSMatch (.PEApply (.PrimCtor "Value" #[0]) #[.PEVar "x"])
              #[(.PatCtor "Value" #[.PatCapture "value"],
                 #[.PSLet "seed" (.PEBinOp .OpAdd (.PEVar "seed") (.PEVar "value"))])]],
          .PSReturn (.PEVar "seed")], #[], "", ""⟩
        let args : List Val := [.vInt seed, toValArray xs]
        (evalLeanFunc emptyFnEnv (transpile_func_spec pf) args == evalPyFunc emptyFnEnv pf args) = true),
    expectFailsIO "TranspilerCore: reversed constructor fields change projection results"
      (∀ (x y : Int),
        let pf : PyFunc := ⟨"first", #[⟨"x", .PTInt⟩, ⟨"y", .PTInt⟩], .PTInt, #[
          .PSReturn (.PEApply (.PrimField "first" 0) #[
            .PEApply (.PrimCtor "Pair.mk" #[0, 1]) #[.PEVar "x", .PEVar "y"]])], #[], "", ""⟩
        let bad : LeanFunc := ⟨"first", #[⟨"x", .LTInt⟩, ⟨"y", .LTInt⟩], .LTInt, #[
          .LSReturn (.LEApply (.PrimField "first" 0) #[
            .LEApply (.PrimCtor "Pair.mk" #[1, 0]) #[.LEVar "x", .LEVar "y"]])], #[], "", ""⟩
        let args : List Val := [.vInt x, .vInt y]
        (evalLeanFunc emptyFnEnv bad args == evalPyFunc emptyFnEnv pf args) = true),
    checkPropIO "TranspilerCore: while (with or without variant) re-evaluates its condition and iterates exactly"
      (∀ (n : Int) (xs : Array Int) (hinted : Bool),
        let pf : PyFunc := ⟨"loop", #[⟨"n", .PTInt⟩, ⟨"xs", .PTList .PTInt⟩], .PTInt, #[
          .PSLet "acc" (.PEInt 0),
          .PSWhile (.PECmp .CmpGt (.PEVar "n") (.PEInt 0)) (if hinted then #[.PEVar "n"] else #[]) #[
            .PSLet "acc" (.PEBinOp .OpAdd (.PEVar "acc") (.PEApply .PrimGetOr #[.PEVar "xs", .PEInt 0, .PEInt 0])),
            .PSLet "n" (.PEBinOp .OpSub (.PEVar "n") (.PEInt 1))],
          .PSReturn (.PEVar "acc")], #[], "", ""⟩
        let args : List Val := [.vInt (n % 8), toValArray xs]
        (evalLeanFunc emptyFnEnv (transpile_func_spec pf) args == evalPyFunc emptyFnEnv pf args &&
          evalPyFunc emptyFnEnv pf args == .vInt ((n % 8) * xs.getD 0 0)) = true),
    checkPropIO "TranspilerCore: a bogus (non-decreasing) variant does not change while semantics"
      (∀ (n : Int),
        let body (vs : Array PyExpr) : PyFunc := ⟨"count", #[⟨"n", .PTInt⟩], .PTInt, #[
          .PSLet "i" (.PEInt 0),
          .PSWhile (.PECmp .CmpLt (.PEVar "i") (.PEVar "n")) vs #[
            .PSLet "i" (.PEBinOp .OpAdd (.PEVar "i") (.PEInt 1))],
          .PSReturn (.PEVar "i")], #[], "", ""⟩
        let args : List Val := [.vInt (n % 8)]
        (evalPyFunc emptyFnEnv (body #[.PEInt 7]) args == evalPyFunc emptyFnEnv (body #[]) args &&
          evalPyFunc emptyFnEnv (body #[]) args == .vInt (n % 8)) = true),
    checkPropIO "TranspilerCore: contract lowering retains quantifiers and comparisons"
      (∀ (limit : Int) (every : Bool),
        let body := PyForm.FQuant every #[⟨"n", .PTInt⟩] (.FCompare "le" (.FName "n") (.FInt limit))
        let d : PyLogicDecl := ⟨"upper_bound", 0, "def", #[], .PTProp, body, #[], ""⟩
        ((lower_logic_decl_spec d).body == .LogicBind (if every then "forall" else "exists") #[⟨"n", .PTInt⟩] true
          (.LogicOp "le" #[.LogicName "n", .LogicInt limit])) = true),
    expectFailsIO "TranspilerCore: replacing forall with exists changes the contract"
      (∀ limit : Int,
        let body (every : Bool) := PyForm.FQuant every #[⟨"n", .PTInt⟩] (.FCompare "le" (.FName "n") (.FInt limit))
        (lower_form_spec (body false) true == lower_form_spec (body true) true) = true),
    expectFailsIO "TranspilerCore: broken OpAdd->OpSub mutant rejected by big-step semantics"
      (∀ (x y : Int),
        let pf : PyFunc := ⟨"add", #[⟨"x", .PTInt⟩, ⟨"y", .PTInt⟩], .PTInt,
          #[.PSReturn (.PEBinOp .OpAdd (.PEVar "x") (.PEVar "y"))], #[], "", ""⟩
        let badLf : LeanFunc := ⟨"add", #[⟨"x", .LTInt⟩, ⟨"y", .LTInt⟩], .LTInt,
          #[.LSReturn (.LEBinOp .OpSub (.LEVar "x") (.LEVar "y"))], #[], "", ""⟩
        let args : List Val := [.vInt x, .vInt y]
        (evalLeanFunc emptyFnEnv badLf args == evalPyFunc emptyFnEnv pf args) = true),
    checkPropIO "FFI.Codec: encProd/decProd round-trip on (Int × Bool)"
      (∀ (x : Int) (b : Bool),
        let buf := FFI.Codec.encProd FFI.Codec.encInt FFI.Codec.encBool ByteArray.empty (x, b)
        (match FFI.Codec.decProd FFI.Codec.decInt FFI.Codec.decBool ⟨buf, 0⟩ with
         | some ((x', b'), c') => decide (x' = x ∧ b' = b ∧ c'.pos = buf.size)
         | none => false) = true),
    checkPropIO "FFI.Transpiler: corrupted request returns 0xFF protocol error tag"
      (∀ (b : UInt8),
        let req := ByteArray.empty.push b
        FFI.Codec.respTag (FFI.Transpiler.export_transpile_module req) = some 255)
  ]
