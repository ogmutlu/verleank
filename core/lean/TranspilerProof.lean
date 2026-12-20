import SpecCore
import TranspilerCore

/-!
# Formal Verification of the Pure Total Self-Hosted `TranspilerCore`

Mechanically proves compiler soundness and big-step semantic preservation directly on
`TranspilerCore`, which is auto-transpiled from `core/python/pyspec/transpiler_core.py`:

1. **`lower_logic_decl_preserves_formulas`**: Type lowering preserves every contract formula and
   ordered `@inductive` Horn clause identically.
2. **`lower_expr_preserves_semantics`**: Full big-step semantic preservation for all 16 pure total
   `PyExpr` constructors (including `PEIf`, `PECompElem`, `PECompRange`, and all 21 `PurePrimitive`s).
3. **`lower_stmt_preserves_semantics`**, **`lower_stmts_preserves_semantics`**, and
   **`transpile_func_preserves_semantics`**: Full big-step semantic preservation for all 7 pure total
   `PyStmt` constructors (`PSLet`, `PSIf`, `PSForRange`, `PSForElem`, `PSMatch`, `PSWhile`, `PSReturn`)
   and whole functions in pure total Lean 4. `while` is modelled by `execWhile` (Lean's own
   `Loop.forIn` least fixpoint, independent of the optional variant; see `execWhile_unfold`), so
   loops are covered for partial correctness with or without a `variant(...)` hint.
-/

namespace TranspilerProof

open SpecCore TranspilerCore

/-! ## Structural Helpers -/

private theorem id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl

private theorem array_attach_map_eq {α β : Type} (xs : Array α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  simp

private theorem sizeOf_mem_array {α : Type} [SizeOf α] {xs : Array α} {x : α} (hx : x ∈ xs.toList) :
    sizeOf x < sizeOf xs := by
  have h1 : sizeOf x < sizeOf xs.toList := List.sizeOf_lt_of_mem hx
  have h2 : sizeOf xs.toList < sizeOf xs := by cases xs; simp +arith
  omega

private theorem sizeOf_mem_arm {α : Type} [SizeOf α]
    {arms : Array (PyPattern × Array α)} {arm : PyPattern × Array α} {x : α}
    (ha : arm ∈ arms.toList) (hx : x ∈ arm.2.toList) : sizeOf x < sizeOf arms := by
  have haSize := sizeOf_mem_array ha
  have hxSize := sizeOf_mem_array hx
  cases arm
  simp +arith at *
  omega

/-! ## Theorem 1: Contract & Inductive Formula Preservation -/

/-- Type lowering keeps the shared formula tree and each ordered Horn clause. -/
theorem lower_logic_decl_preserves_formulas (decl : PyLogicDecl) :
    (lower_logic_decl_spec decl).body = decl.body ∧
    (lower_logic_decl_spec decl).rules.toList.map (fun r => (r.premises, r.conclusion)) =
      decl.rules.toList.map (fun r => (r.premises, r.conclusion)) := by
  unfold lower_logic_decl_spec
  refine ⟨rfl, ?_⟩
  simp [lower_logic_rule_spec]

/-! ## Dynamic Value Domain & Pure Primitives -/

/-- Dynamic value domain shared by `PyExpr` and `LeanExpr` big-step semantics. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStr (s : String)
  | vNone
  | vArray (elems : Array Val)
  | vTuple (elems : Array Val)
  | vRecord (ctor : String) (fields : Array Val)
  | vSome (value : Val)
  | vUnit
  deriving Repr, BEq

def evalPrimitive (op : PurePrimitive) (args : Array Val) : Val :=
  match op, args.toList with
  | .PrimTuple, _ => .vTuple args
  | .PrimTupleGet i _, [.vTuple elems] => (elems[i.toNat]?).getD .vNone
  | .PrimCtor ctor order, _ => .vRecord ctor (order.map fun i => (args[i.toNat]?).getD .vNone)
  | .PrimField _ i, [.vRecord _ fields] => (fields[i.toNat]?).getD .vNone
  | .PrimConcat, [.vArray a, .vArray b] => .vArray (a ++ b)
  | .PrimConcat, [.vStr a, .vStr b] => .vStr (a ++ b)
  | .PrimStrInt, [.vInt n] => .vStr (toString n)
  | .PrimStrBool, [.vBool b] => .vStr (if b then "True" else "False")
  | .PrimSome, [v] => .vSome v
  | .PrimLiteralIndex i, [.vArray xs] => (xs[i.toNat]?).getD .vNone
  | .PrimToNat, [.vInt n] => .vInt (n.toNat : Int)
  | .PrimOptionToInt, [v] => v
  | .PrimDecide, [.vBool b] => .vBool b
  | .PrimProvenIndex, [.vArray xs, .vInt idx] => (xs[idx.toNat]?).getD .vNone
  | .PrimUnit, [] => .vUnit
  | .PrimSafeDiv, [.vInt a, .vInt b] => if b == 0 then .vNone else .vSome (.vInt (Int.fdiv a b))
  | .PrimSafeMod, [.vInt a, .vInt b] => if b == 0 then .vNone else .vSome (.vInt (Int.fmod a b))
  | .PrimFDiv, [.vInt a, .vInt b] => .vInt (Int.fdiv a b)
  | .PrimFMod, [.vInt a, .vInt b] => .vInt (Int.fmod a b)
  | .PrimGetOpt, [.vArray xs, .vInt i] =>
      if i < 0 then .vNone else match xs[i.toNat]? with | some v => .vSome v | none => .vNone
  | .PrimGetOr, [.vArray xs, .vInt i, d] =>
      if i < 0 then d else (xs[i.toNat]?).getD d
  | .PrimSlice, [.vArray xs, .vInt lo, .vInt hi] =>
      .vArray (xs.extract lo.toNat hi.toNat)
  | _, _ => .vNone

abbrev Env := String → Option Val
abbrev FnEnv := String → Array Val → Val

def Env.set (env : Env) (x : String) (v : Val) : Env :=
  fun y => if y == x then some v else env y

def evalPureBinOp : PyBinOp → Val → Val → Val
  | .OpAdd, .vInt a, .vInt b => .vInt (a + b)
  | .OpAdd, .vStr a, .vStr b => .vStr (a ++ b)
  | .OpSub, .vInt a, .vInt b => .vInt (a - b)
  | .OpMul, .vInt a, .vInt b => .vInt (a * b)
  | .OpAnd, .vBool false, _ => .vBool false
  | .OpAnd, .vBool true, .vBool b => .vBool b
  | .OpOr, .vBool true, _ => .vBool true
  | .OpOr, .vBool false, .vBool b => .vBool b
  | _, _, _ => .vNone

def evalUnOp : PyUnOp → Val → Val
  | .UnNeg, .vInt a => .vInt (-a)
  | .UnNot, .vBool b => .vBool (!b)
  | _, _ => .vNone

def evalCmpOp : PyCmpOp → Val → Val → Val
  | .CmpEq, v1, v2 => .vBool (v1 == v2)
  | .CmpNe, v1, v2 => .vBool (v1 != v2)
  | .CmpLt, .vInt a, .vInt b => .vBool (decide (a < b))
  | .CmpLe, .vInt a, .vInt b => .vBool (decide (a ≤ b))
  | .CmpGt, .vInt a, .vInt b => .vBool (decide (a > b))
  | .CmpGe, .vInt a, .vInt b => .vBool (decide (a ≥ b))
  | _, _, _ => .vBool false

def evalLenVal : Val → Val
  | .vArray xs => .vInt (xs.size : Int)
  | .vStr s => .vInt (s.length : Int)
  | _ => .vNone

private def matchesBool : Val → Bool → Bool
  | .vBool b, expected => b == expected
  | _, _ => false

private def evalCompElems (evalBody : Env → Val) (evalCond : Env → Val)
    (var : String) (hasCond : Bool) (env : Env) (xs : Array Val) : Val :=
  if hasCond then
    .vArray (xs.filterMap (fun x =>
      let e := env.set var x
      if matchesBool (evalCond e) true then some (evalBody e) else none))
  else
    .vArray (xs.map (fun x => evalBody (env.set var x)))

private def evalCompRangeVals (evalBody : Env → Val) (evalCond : Env → Val)
    (var : String) (hasCond : Bool) (env : Env) (lo hi : Int) : Val :=
  let ints := Array.ofFn (n := (hi - lo).toNat) (fun idx => Val.vInt (lo + (idx.val : Int)))
  evalCompElems evalBody evalCond var hasCond env ints

/-! ## Pure Total Expression Evaluators (`PyExpr` and `LeanExpr`) -/

mutual
def evalPyExpr (fnEnv : FnEnv) (env : Env) (e : PyExpr) : Val :=
  match e with
  | .PEInt n => .vInt n
  | .PEBool b => .vBool b
  | .PEStr s => .vStr s
  | .PENone => .vNone
  | .PEVar x => (env x).getD .vNone
  | .PEBinOp op l r =>
      let lv := evalPyExpr fnEnv env l
      match op with
      | .OpAnd => if matchesBool lv false then .vBool false else evalPureBinOp op lv (evalPyExpr fnEnv env r)
      | .OpOr => if matchesBool lv true then .vBool true else evalPureBinOp op lv (evalPyExpr fnEnv env r)
      | _ => evalPureBinOp op lv (evalPyExpr fnEnv env r)
  | .PEUnOp op o => evalUnOp op (evalPyExpr fnEnv env o)
  | .PECmp op l r => evalCmpOp op (evalPyExpr fnEnv env l) (evalPyExpr fnEnv env r)
  | .PEIf c t f =>
      if matchesBool (evalPyExpr fnEnv env c) true then evalPyExpr fnEnv env t else evalPyExpr fnEnv env f
  | .PELen a => evalLenVal (evalPyExpr fnEnv env a)
  | .PEList elems => .vArray (evalPyList fnEnv env elems.toList #[])
  | .PECompElem var items body hasCond cond =>
      match evalPyExpr fnEnv env items with
      | .vArray xs =>
          evalCompElems (fun e => evalPyExpr fnEnv e body) (fun e => evalPyExpr fnEnv e cond)
            var hasCond env xs
      | _ => .vNone
  | .PECompRange var lo hi body hasCond cond =>
      match evalPyExpr fnEnv env lo, evalPyExpr fnEnv env hi with
      | .vInt l, .vInt h =>
          evalCompRangeVals (fun e => evalPyExpr fnEnv e body) (fun e => evalPyExpr fnEnv e cond)
            var hasCond env l h
      | _, _ => .vNone
  | .PECall fn args => fnEnv fn (evalPyList fnEnv env args.toList #[])
  | .PEApply op args => evalPrimitive op (evalPyList fnEnv env args.toList #[])
  | .PEAscribe v _ => evalPyExpr fnEnv env v
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have h1 : sizeOf elems.toList < sizeOf elems := by cases elems; simp +arith
       simp +arith; omega)
    | (have h1 : sizeOf args.toList < sizeOf args := by cases args; simp +arith
       simp +arith; omega)

def evalPyList (fnEnv : FnEnv) (env : Env) (xs : List PyExpr) (acc : Array Val) : Array Val :=
  match xs with
  | [] => acc
  | x :: rest => evalPyList fnEnv env rest (acc.push (evalPyExpr fnEnv env x))
termination_by sizeOf xs
end

mutual
def evalLeanExpr (fnEnv : FnEnv) (env : Env) (e : LeanExpr) : Val :=
  match e with
  | .LEInt n => .vInt n
  | .LEBool b => .vBool b
  | .LEStr s => .vStr s
  | .LENone => .vNone
  | .LEVar x => (env x).getD .vNone
  | .LEBinOp op l r =>
      let lv := evalLeanExpr fnEnv env l
      match op with
      | .OpAnd => if matchesBool lv false then .vBool false else evalPureBinOp op lv (evalLeanExpr fnEnv env r)
      | .OpOr => if matchesBool lv true then .vBool true else evalPureBinOp op lv (evalLeanExpr fnEnv env r)
      | _ => evalPureBinOp op lv (evalLeanExpr fnEnv env r)
  | .LEUnOp op o => evalUnOp op (evalLeanExpr fnEnv env o)
  | .LECmp op l r => evalCmpOp op (evalLeanExpr fnEnv env l) (evalLeanExpr fnEnv env r)
  | .LEIf c t f =>
      if matchesBool (evalLeanExpr fnEnv env c) true then evalLeanExpr fnEnv env t else evalLeanExpr fnEnv env f
  | .LESizeInt a => evalLenVal (evalLeanExpr fnEnv env a)
  | .LEArray elems => .vArray (evalLeanList fnEnv env elems.toList #[])
  | .LECompElem var items body hasCond cond =>
      match evalLeanExpr fnEnv env items with
      | .vArray xs =>
          evalCompElems (fun e => evalLeanExpr fnEnv e body) (fun e => evalLeanExpr fnEnv e cond)
            var hasCond env xs
      | _ => .vNone
  | .LECompRange var lo hi body hasCond cond =>
      match evalLeanExpr fnEnv env lo, evalLeanExpr fnEnv env hi with
      | .vInt l, .vInt h =>
          evalCompRangeVals (fun e => evalLeanExpr fnEnv e body) (fun e => evalLeanExpr fnEnv e cond)
            var hasCond env l h
      | _, _ => .vNone
  | .LECall fn args => fnEnv fn (evalLeanList fnEnv env args.toList #[])
  | .LEApply op args => evalPrimitive op (evalLeanList fnEnv env args.toList #[])
  | .LEAscribe v _ => evalLeanExpr fnEnv env v
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have h1 : sizeOf elems.toList < sizeOf elems := by cases elems; simp +arith
       simp +arith; omega)
    | (have h1 : sizeOf args.toList < sizeOf args := by cases args; simp +arith
       simp +arith; omega)

def evalLeanList (fnEnv : FnEnv) (env : Env) (xs : List LeanExpr) (acc : Array Val) : Array Val :=
  match xs with
  | [] => acc
  | x :: rest => evalLeanList fnEnv env rest (acc.push (evalLeanExpr fnEnv env x))
termination_by sizeOf xs
end

private theorem evalLeanList_map (fnEnv : FnEnv) (env : Env) (xs : List PyExpr) (acc : Array Val)
    (hxs : ∀ x ∈ xs, evalLeanExpr fnEnv env (lower_expr_spec x) = evalPyExpr fnEnv env x) :
    evalLeanList fnEnv env (xs.map lower_expr_spec) acc = evalPyList fnEnv env xs acc := by
  induction xs generalizing acc with
  | nil => simp [evalLeanList, evalPyList]
  | cons a t ih =>
    simp only [List.map_cons, evalLeanList, evalPyList]
    rw [hxs a (List.mem_cons_self ..)]
    exact ih (acc.push (evalPyExpr fnEnv env a)) (fun x hx => hxs x (List.mem_cons_of_mem _ hx))

/-! ## Theorem 2: Expression Big-Step Semantic Preservation -/

/-- Exact big-step semantic preservation for `lower_expr_spec` on all `PyExpr` constructors. -/
theorem lower_expr_preserves_semantics (fnEnv : FnEnv) (env : Env) (e : PyExpr) :
    evalLeanExpr fnEnv env (lower_expr_spec e) = evalPyExpr fnEnv env e := by
  match e with
  | .PEInt _ | .PEBool _ | .PEStr _ | .PENone | .PEVar _ =>
    unfold lower_expr_spec
    simp [Id.run, id_pure_eq, evalLeanExpr, evalPyExpr]
  | .PEBinOp op l r =>
    have ihl := lower_expr_preserves_semantics fnEnv env l
    have ihr := lower_expr_preserves_semantics fnEnv env r
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq]
    cases op <;> simp only [evalLeanExpr, evalPyExpr, ihl, ihr]
  | .PEUnOp op o =>
    have iho := lower_expr_preserves_semantics fnEnv env o
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, evalLeanExpr, evalPyExpr, iho]
  | .PECmp op l r =>
    have ihl := lower_expr_preserves_semantics fnEnv env l
    have ihr := lower_expr_preserves_semantics fnEnv env r
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, evalLeanExpr, evalPyExpr, ihl, ihr]
  | .PEIf c t f =>
    have ihc := lower_expr_preserves_semantics fnEnv env c
    have iht := lower_expr_preserves_semantics fnEnv env t
    have ihf := lower_expr_preserves_semantics fnEnv env f
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, evalLeanExpr, evalPyExpr, ihc, iht, ihf]
  | .PELen a =>
    have iha := lower_expr_preserves_semantics fnEnv env a
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, evalLeanExpr, evalPyExpr, iha]
  | .PEList elems =>
    have hxs : ∀ x ∈ elems.toList, evalLeanExpr fnEnv env (lower_expr_spec x) = evalPyExpr fnEnv env x :=
      fun x hx => lower_expr_preserves_semantics fnEnv env x
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, array_attach_map_eq, evalLeanExpr, evalPyExpr, Array.toList_map]
    rw [evalLeanList_map fnEnv env elems.toList #[] hxs]
  | .PECompElem var items body hasCond cond =>
    have ihi := lower_expr_preserves_semantics fnEnv env items
    have ihb : (fun e' => evalLeanExpr fnEnv e' (lower_expr_spec body)) = (fun e' => evalPyExpr fnEnv e' body) :=
      funext fun e' => lower_expr_preserves_semantics fnEnv e' body
    have ihc : (fun e' => evalLeanExpr fnEnv e' (lower_expr_spec cond)) = (fun e' => evalPyExpr fnEnv e' cond) :=
      funext fun e' => lower_expr_preserves_semantics fnEnv e' cond
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, evalLeanExpr, evalPyExpr, ihi, ihb, ihc]
  | .PECompRange var lo hi body hasCond cond =>
    have ihl := lower_expr_preserves_semantics fnEnv env lo
    have ihh := lower_expr_preserves_semantics fnEnv env hi
    have ihb : (fun e' => evalLeanExpr fnEnv e' (lower_expr_spec body)) = (fun e' => evalPyExpr fnEnv e' body) :=
      funext fun e' => lower_expr_preserves_semantics fnEnv e' body
    have ihc : (fun e' => evalLeanExpr fnEnv e' (lower_expr_spec cond)) = (fun e' => evalPyExpr fnEnv e' cond) :=
      funext fun e' => lower_expr_preserves_semantics fnEnv e' cond
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, evalLeanExpr, evalPyExpr, ihl, ihh, ihb, ihc]
  | .PECall fn args =>
    have hxs : ∀ x ∈ args.toList, evalLeanExpr fnEnv env (lower_expr_spec x) = evalPyExpr fnEnv env x :=
      fun x hx => lower_expr_preserves_semantics fnEnv env x
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, array_attach_map_eq, evalLeanExpr, evalPyExpr, Array.toList_map]
    rw [evalLeanList_map fnEnv env args.toList #[] hxs]
  | .PEApply op args =>
    have hxs : ∀ x ∈ args.toList, evalLeanExpr fnEnv env (lower_expr_spec x) = evalPyExpr fnEnv env x :=
      fun x hx => lower_expr_preserves_semantics fnEnv env x
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, array_attach_map_eq, evalLeanExpr, evalPyExpr, Array.toList_map]
    rw [evalLeanList_map fnEnv env args.toList #[] hxs]
  | .PEAscribe v _ =>
    have ihv := lower_expr_preserves_semantics fnEnv env v
    unfold lower_expr_spec
    simp only [Id.run, id_pure_eq, evalLeanExpr, evalPyExpr, ihv]
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

/-! ## Pure Total Statement & Function Evaluators -/

/-- Big-step outcome of executing a pure total statement or block: normal continuation or `return`. -/
inductive StmtOutcome where
  | cont (env : Env)
  | ret (v : Val)

/-- Shared finite `for var in range(lo, hi)` big-step iterator. -/
def execForLoop (step : Env → StmtOutcome) (var : String) (cur : Int) : Nat → Env → StmtOutcome
  | 0, env => .cont env
  | n + 1, env =>
      match step (Env.set env var (.vInt cur)) with
      | .ret v => .ret v
      | .cont env' => execForLoop step var (cur + 1) n env'

private def execForElements (step : Env → StmtOutcome) (var : String) : List Val → Env → StmtOutcome
  | [], env => .cont env
  | x :: xs, env =>
      match step (Env.set env var x) with
      | .ret v => .ret v
      | .cont env' => execForElements step var xs env'

/-- One iteration of a `while` loop over the loop state (`.ret` only ever leaves the loop). -/
private def whileBody (test : Env → Val) (step : Env → StmtOutcome) :
    StmtOutcome → Id (ForInStep StmtOutcome)
  | .ret v => pure (.done (.ret v))
  | .cont env =>
    if matchesBool (test env) true then
      match step env with
      | .ret v => pure (.done (.ret v))
      | .cont env' => pure (.yield (.cont env'))
    else
      pure (.done (.cont env))

/-- Unbounded `while` semantics, independent of any `variant(...)` measure.

It is `Lean.Loop.forIn` — the least fixpoint `repeatM` that a printed `while ... do` elaborates
to — so a terminating loop has exactly its iterated result (`execWhile_unfold`), and a
non-terminating one denotes the unspecified bottom value (partial correctness). -/
def execWhile (test : Env → Val) (step : Env → StmtOutcome) (env : Env) : StmtOutcome :=
  Id.run (Lean.Loop.forIn {} (StmtOutcome.cont env) fun _ st => whileBody test step st)

/-- Adequacy of the loop model: `execWhile` satisfies the operational unfolding of Python's `while`. -/
theorem execWhile_unfold (test : Env → Val) (step : Env → StmtOutcome) (env : Env) :
    execWhile test step env =
      if matchesBool (test env) true then
        match step env with
        | .ret v => .ret v
        | .cont env' => execWhile test step env'
      else
        .cont env := by
  unfold execWhile
  rw [Lean.Loop.forIn_eq_of_monadTail]
  by_cases h : matchesBool (test env) true
  · simp only [whileBody, h, ite_true]
    cases step env <;> rfl
  · simp only [whileBody, h]
    rfl

private abbrev Bindings := List (String × Val)

mutual
private def matchPattern (pat : PyPattern) (value : Val) : Option Bindings :=
  match pat, value with
  | .PatWildcard, _ => some []
  | .PatCapture name, v => some [(name, v)]
  | .PatAs sub name, v => (matchPattern sub v).map (fun bs => (name, v) :: bs)
  | .PatInt i, .vInt j => if i == j then some [] else none
  | .PatBool a, .vBool b => if a == b then some [] else none
  | .PatStr a, .vStr b => if a == b then some [] else none
  | .PatNone, .vNone => some []
  | .PatCtor ctor pats, .vRecord tag fields =>
    if ctor == tag then matchFields pats.toList fields.toList else none
  | .PatCtor "some" pats, .vSome v =>
    match _h : pats.toList with
    | [p] => matchPattern p v
    | _ => none
  | .PatOr pats, v => matchAlternatives pats.toList v
  | _, _ => none
termination_by sizeOf pat
decreasing_by
  all_goals first
    | (simp +arith; done)
    | (have : sizeOf pats.toList < sizeOf pats := by cases pats; simp +arith
       simp +arith; omega)
    | (have h1 : sizeOf p < sizeOf pats.toList := by rw [_h]; simp +arith
       have h2 : sizeOf pats.toList < sizeOf pats := by cases pats; simp +arith
       simp +arith; omega)

private def matchFields (pats : List PyPattern) (vs : List Val) : Option Bindings :=
  match pats, vs with
  | [], [] => some []
  | pat :: rest, v :: more => do
    let here ← matchPattern pat v
    let there ← matchFields rest more
    return here ++ there
  | _, _ => none
termination_by sizeOf pats

private def matchAlternatives (pats : List PyPattern) (v : Val) : Option Bindings :=
  match pats with
  | [] => none
  | p :: ps =>
    match matchPattern p v with
    | none => matchAlternatives ps v
    | hit => hit
termination_by sizeOf pats
end

private def installBindings (env : Env) (bindings : Bindings) : Env :=
  bindings.foldl (fun e (x, v) => e.set x v) env

mutual
def evalPyStmt (fnEnv : FnEnv) (env : Env) (s : PyStmt) : StmtOutcome :=
  match s with
  | .PSLet name val => .cont (Env.set env name (evalPyExpr fnEnv env val))
  | .PSIf cond tb eb =>
      match evalPyExpr fnEnv env cond with
      | .vBool true => evalPyStmts fnEnv env tb.toList
      | _ => evalPyStmts fnEnv env eb.toList
  | .PSForRange var lo hi body =>
      match evalPyExpr fnEnv env lo, evalPyExpr fnEnv env hi with
      | .vInt l, .vInt h =>
          execForLoop (fun e => evalPyStmts fnEnv e body.toList) var l (h - l).toNat env
      | _, _ => .cont env
  | .PSForElem var items body =>
      match evalPyExpr fnEnv env items with
      | .vArray xs => execForElements (fun e => evalPyStmts fnEnv e body.toList) var xs.toList env
      | _ => .cont env
  | .PSMatch subject arms =>
      evalPyArms fnEnv env (evalPyExpr fnEnv env subject) arms.toList
  | .PSWhile cond _ body =>
      execWhile (fun e => evalPyExpr fnEnv e cond) (fun e => evalPyStmts fnEnv e body.toList) env
  | .PSReturn val => .ret (evalPyExpr fnEnv env val)
termination_by sizeOf s
decreasing_by
  all_goals
    first
    | (have h2 : sizeOf arms.toList < sizeOf arms := by cases arms; simp +arith
       simp +arith; omega)
    | (have h2 : sizeOf tb.toList < sizeOf tb := by cases tb; simp +arith
       simp +arith; omega)
    | (have h2 : sizeOf eb.toList < sizeOf eb := by cases eb; simp +arith
       simp +arith; omega)
    | (have h2 : sizeOf body.toList < sizeOf body := by cases body; simp +arith
       simp +arith; omega)

def evalPyStmts (fnEnv : FnEnv) (env : Env) (ss : List PyStmt) : StmtOutcome :=
  match ss with
  | [] => .cont env
  | s :: rest =>
      match evalPyStmt fnEnv env s with
      | .ret v => .ret v
      | .cont env' => evalPyStmts fnEnv env' rest
termination_by sizeOf ss

private def evalPyArms (fnEnv : FnEnv) (env : Env) (value : Val)
    (arms : List (PyPattern × Array PyStmt)) : StmtOutcome :=
  match arms with
  | [] => .cont env
  | (pat, body) :: rest =>
      match matchPattern pat value with
      | some bs => evalPyStmts fnEnv (installBindings env bs) body.toList
      | none => evalPyArms fnEnv env value rest
termination_by sizeOf arms
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have h2 : sizeOf body.toList < sizeOf body := by cases body; simp +arith
       simp +arith; omega)
end

mutual
def evalLeanStmt (fnEnv : FnEnv) (env : Env) (s : LeanStmt) : StmtOutcome :=
  match s with
  | .LSAssign name val => .cont (Env.set env name (evalLeanExpr fnEnv env val))
  | .LSIf cond tb eb =>
      match evalLeanExpr fnEnv env cond with
      | .vBool true => evalLeanStmts fnEnv env tb.toList
      | _ => evalLeanStmts fnEnv env eb.toList
  | .LSForRange var lo hi body =>
      match evalLeanExpr fnEnv env lo, evalLeanExpr fnEnv env hi with
      | .vInt l, .vInt h =>
          execForLoop (fun e => evalLeanStmts fnEnv e body.toList) var l (h - l).toNat env
      | _, _ => .cont env
  | .LSForElem var items body =>
      match evalLeanExpr fnEnv env items with
      | .vArray xs => execForElements (fun e => evalLeanStmts fnEnv e body.toList) var xs.toList env
      | _ => .cont env
  | .LSMatch subject arms =>
      evalLeanArms fnEnv env (evalLeanExpr fnEnv env subject) arms.toList
  | .LSWhile cond _ body =>
      execWhile (fun e => evalLeanExpr fnEnv e cond) (fun e => evalLeanStmts fnEnv e body.toList) env
  | .LSReturn val => .ret (evalLeanExpr fnEnv env val)
termination_by sizeOf s
decreasing_by
  all_goals
    first
    | (have h2 : sizeOf arms.toList < sizeOf arms := by cases arms; simp +arith
       simp +arith; omega)
    | (have h2 : sizeOf tb.toList < sizeOf tb := by cases tb; simp +arith
       simp +arith; omega)
    | (have h2 : sizeOf eb.toList < sizeOf eb := by cases eb; simp +arith
       simp +arith; omega)
    | (have h2 : sizeOf body.toList < sizeOf body := by cases body; simp +arith
       simp +arith; omega)

def evalLeanStmts (fnEnv : FnEnv) (env : Env) (ss : List LeanStmt) : StmtOutcome :=
  match ss with
  | [] => .cont env
  | s :: rest =>
      match evalLeanStmt fnEnv env s with
      | .ret v => .ret v
      | .cont env' => evalLeanStmts fnEnv env' rest
termination_by sizeOf ss

private def evalLeanArms (fnEnv : FnEnv) (env : Env) (value : Val)
    (arms : List (PyPattern × Array LeanStmt)) : StmtOutcome :=
  match arms with
  | [] => .cont env
  | (pat, body) :: rest =>
      match matchPattern pat value with
      | some bs => evalLeanStmts fnEnv (installBindings env bs) body.toList
      | none => evalLeanArms fnEnv env value rest
termination_by sizeOf arms
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have h2 : sizeOf body.toList < sizeOf body := by cases body; simp +arith
       simp +arith; omega)
end

def bindParams (params : List String) (args : List Val) (env : Env) : Env :=
  match params, args with
  | p :: ps, a :: as => bindParams ps as (Env.set env p a)
  | _, _ => env

def evalPyFunc (fnEnv : FnEnv) (f : PyFunc) (args : List Val) : Val :=
  let initEnv := bindParams (f.params.toList.map PyParam.name) args (fun _ => none)
  match evalPyStmts fnEnv initEnv f.body.toList with
  | .ret v => v
  | .cont _ => .vNone

def evalLeanFunc (fnEnv : FnEnv) (f : LeanFunc) (args : List Val) : Val :=
  let initEnv := bindParams (f.params.toList.map LeanParam.name) args (fun _ => none)
  match evalLeanStmts fnEnv initEnv f.body.toList with
  | .ret v => v
  | .cont _ => .vNone

/-! ## Theorem 3: Statement & Function Big-Step Semantic Preservation -/

private theorem evalLeanStmts_map (fnEnv : FnEnv) (ss : List PyStmt)
    (hss : ∀ s ∈ ss, ∀ env, evalLeanStmt fnEnv env (lower_stmt_spec s) = evalPyStmt fnEnv env s)
    (env : Env) :
    evalLeanStmts fnEnv env (ss.map lower_stmt_spec) = evalPyStmts fnEnv env ss := by
  induction ss generalizing env with
  | nil => simp [evalLeanStmts, evalPyStmts]
  | cons s rest ih =>
    simp only [List.map_cons, evalLeanStmts, evalPyStmts]
    rw [hss s (List.mem_cons_self ..) env]
    cases evalPyStmt fnEnv env s with
    | ret v => rfl
    | cont env' => exact ih (fun x hx => hss x (List.mem_cons_of_mem _ hx)) env'

private theorem evalLeanArms_map (fnEnv : FnEnv) (arms : List (PyPattern × Array PyStmt))
    (harms : ∀ a ∈ arms, ∀ s ∈ a.2.toList, ∀ env,
      evalLeanStmt fnEnv env (lower_stmt_spec s) = evalPyStmt fnEnv env s)
    (env : Env) (value : Val) :
    evalLeanArms fnEnv env value (arms.map (fun arm => (arm.1, arm.2.map lower_stmt_spec))) =
      evalPyArms fnEnv env value arms := by
  induction arms with
  | nil => simp [evalLeanArms, evalPyArms]
  | cons a rest ih =>
    cases a with
    | mk pat body =>
      simp only [List.map_cons, evalLeanArms, evalPyArms]
      cases matchPattern pat value with
      | none => exact ih (fun x hx => harms x (List.mem_cons_of_mem _ hx))
      | some bs =>
        simp only [Array.toList_map]
        exact evalLeanStmts_map fnEnv body.toList
          (fun s hs => harms (pat, body) (List.mem_cons_self ..) s hs) (installBindings env bs)

/-- Exact big-step semantic preservation for `lower_stmt_spec` on all `PyStmt` constructors. -/
theorem lower_stmt_preserves_semantics (fnEnv : FnEnv) (env : Env) (s : PyStmt) :
    evalLeanStmt fnEnv env (lower_stmt_spec s) = evalPyStmt fnEnv env s := by
  match s with
  | .PSLet name val =>
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, evalLeanStmt, evalPyStmt, lower_expr_preserves_semantics]
  | .PSIf cond tb eb =>
    have htb : ∀ st ∈ tb.toList, ∀ e, evalLeanStmt fnEnv e (lower_stmt_spec st) = evalPyStmt fnEnv e st :=
      fun st hst e => lower_stmt_preserves_semantics fnEnv e st
    have heb : ∀ st ∈ eb.toList, ∀ e, evalLeanStmt fnEnv e (lower_stmt_spec st) = evalPyStmt fnEnv e st :=
      fun st hst e => lower_stmt_preserves_semantics fnEnv e st
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, array_attach_map_eq, evalLeanStmt, evalPyStmt,
      lower_expr_preserves_semantics, Array.toList_map]
    cases evalPyExpr fnEnv env cond with
    | vBool b =>
      cases b
      · exact evalLeanStmts_map fnEnv eb.toList heb env
      · exact evalLeanStmts_map fnEnv tb.toList htb env
    | _ => exact evalLeanStmts_map fnEnv eb.toList heb env
  | .PSForRange var lo hi body =>
    have hbd : ∀ st ∈ body.toList, ∀ e, evalLeanStmt fnEnv e (lower_stmt_spec st) = evalPyStmt fnEnv e st :=
      fun st hst e => lower_stmt_preserves_semantics fnEnv e st
    have hstep : (fun e => evalLeanStmts fnEnv e (body.toList.map lower_stmt_spec)) =
        (fun e => evalPyStmts fnEnv e body.toList) :=
      funext fun e => evalLeanStmts_map fnEnv body.toList hbd e
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, array_attach_map_eq, evalLeanStmt, evalPyStmt,
      lower_expr_preserves_semantics, Array.toList_map, hstep]
  | .PSForElem var items body =>
    have hbd : ∀ st ∈ body.toList, ∀ e, evalLeanStmt fnEnv e (lower_stmt_spec st) = evalPyStmt fnEnv e st :=
      fun st hst e => lower_stmt_preserves_semantics fnEnv e st
    have hstep : (fun e => evalLeanStmts fnEnv e (body.toList.map lower_stmt_spec)) =
        (fun e => evalPyStmts fnEnv e body.toList) :=
      funext fun e => evalLeanStmts_map fnEnv body.toList hbd e
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, array_attach_map_eq, evalLeanStmt, evalPyStmt,
      lower_expr_preserves_semantics, Array.toList_map, hstep]
  | .PSMatch subject arms =>
    have harms : ∀ a ∈ arms.toList, ∀ st ∈ a.2.toList, ∀ e,
        evalLeanStmt fnEnv e (lower_stmt_spec st) = evalPyStmt fnEnv e st :=
      fun a ha st hst e => lower_stmt_preserves_semantics fnEnv e st
    unfold lower_stmt_spec
    have hmap :
        (arms.attach.map (fun ⟨arm, _⟩ => (arm.1, arm.2.attach.map (fun ⟨bs, _⟩ => lower_stmt_spec bs)))).toList =
        arms.toList.map (fun arm => (arm.1, arm.2.map lower_stmt_spec)) := by
      have hinner :
          (arms.attach.map (fun ⟨arm, _⟩ => (arm.1, arm.2.attach.map (fun ⟨bs, _⟩ => lower_stmt_spec bs)))) =
          (arms.attach.map (fun ⟨arm, _⟩ => (arm.1, arm.2.map lower_stmt_spec))) := by
        congr 1; funext ⟨arm, _⟩; simp
      rw [hinner, array_attach_map_eq arms (fun arm => (arm.1, arm.2.map lower_stmt_spec)), Array.toList_map]
    simp only [Id.run, id_pure_eq, evalLeanStmt, evalPyStmt, lower_expr_preserves_semantics, hmap]
    exact evalLeanArms_map fnEnv arms.toList harms env (evalPyExpr fnEnv env subject)
  | .PSWhile cond variants body =>
    have hbd : ∀ st ∈ body.toList, ∀ e, evalLeanStmt fnEnv e (lower_stmt_spec st) = evalPyStmt fnEnv e st :=
      fun st hst e => lower_stmt_preserves_semantics fnEnv e st
    have hcond : (fun e => evalLeanExpr fnEnv e (lower_expr_spec cond)) = (fun e => evalPyExpr fnEnv e cond) :=
      funext fun e => lower_expr_preserves_semantics fnEnv e cond
    have hstep : (fun e => evalLeanStmts fnEnv e (body.toList.map lower_stmt_spec)) =
        (fun e => evalPyStmts fnEnv e body.toList) :=
      funext fun e => evalLeanStmts_map fnEnv body.toList hbd e
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, array_attach_map_eq, evalLeanStmt, evalPyStmt,
      Array.toList_map, hcond, hstep]
  | .PSReturn val =>
    unfold lower_stmt_spec
    simp only [Id.run, id_pure_eq, evalLeanStmt, evalPyStmt, lower_expr_preserves_semantics]
termination_by sizeOf s
decreasing_by
  all_goals
    simp_wf
    grind only [→ sizeOf_mem_array, → sizeOf_mem_arm]

/-- Exact big-step semantic preservation for `lower_stmts_spec`. -/
theorem lower_stmts_preserves_semantics (fnEnv : FnEnv) (env : Env) (ss : Array PyStmt) :
    evalLeanStmts fnEnv env (lower_stmts_spec ss).toList = evalPyStmts fnEnv env ss.toList := by
  unfold lower_stmts_spec
  simp only [array_attach_map_eq, Array.toList_map]
  exact evalLeanStmts_map fnEnv ss.toList (fun s _ e => lower_stmt_preserves_semantics fnEnv e s) env

/-- Exact whole-function big-step semantic preservation for `transpile_func_spec`. -/
theorem transpile_func_preserves_semantics (fnEnv : FnEnv) (f : PyFunc) (args : List Val) :
    evalLeanFunc fnEnv (transpile_func_spec f) args = evalPyFunc fnEnv f args := by
  unfold evalLeanFunc evalPyFunc transpile_func_spec
  have hnames :
      ((f.params.attach.map (fun ⟨p, _⟩ => LeanParam.mk p.name (lower_type_spec p.ty))).toList.map LeanParam.name) =
      f.params.toList.map PyParam.name := by
    simp [Function.comp_def]
  simp only [hnames]
  rw [lower_stmts_preserves_semantics]

end TranspilerProof
