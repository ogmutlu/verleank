import SpecCore
import TranspilerProof

/-!
# Contracts Mean the Same in Python and Lean

`lower_form_spec` (generated from `core/python/pyspec/transpiler_core.py`) turns a contract written
in Python into the formula that is printed into `GeneratedSpec.lean`. This file gives both sides a
meaning and proves that they agree:

* `evalForm` is **Python's** meaning. It returns `none` where Python raises an exception, where the
  checker rejects the contract, and for the constructs that are not covered yet (see below).
* `meaning` is **Lean's** meaning of the formula. A Lean `Prop` is represented by its truth value.
* `lower_form_sound`: if Python evaluates a contract to `v`, the Lean formula also means `v`.
* `contract_sound`: hence a Lean `_pre` / `_post` holds exactly when the Python contract is `True`.

An optional value is written the way Python sees it: the value itself, or `vNone`. Lean's `some` therefore
returns its argument, and the coercion that inserts it does not appear. That is only faithful without optionals
inside optionals, which the checker and `ast_lower.py` reject; `some none` means nothing here.

Not covered (`evalForm` is `none`): a named function as the predicate of `count_p`, `forall_in_range` and
`exists_in_range`.

Assumed, and covered by tests only: parsing, name and `+` resolution (`ast_lower.py`), printing
(`lean_printer.py`), Lean's elaboration of the printed text, and that a `SpecCore` predicate without a
function argument, a user's `@spec` function, a field access or a `case` pattern means the same on both sides
(`Model`, `matchPat`).
-/

namespace ContractProof

open TranspilerCore TranspilerProof

/-- What both languages share. The theorems hold for every choice of these. -/
structure Model where
  /-- `@spec` functions, constructors and `SpecCore` predicates. -/
  call : String → Array Val → Val
  /-- Field access. -/
  field : String → Val → Val
  /-- The values that `forall(T, ...)` ranges over. -/
  hasType : PyType → Val → Prop
  hasType_int : ∀ v, hasType .PTInt v ↔ ∃ n, v = .vInt n
  /-- What Lean returns for `xs[i]!` out of bounds, and for formulas that do not elaborate. -/
  junk : Val

/-- The `bool` that says whether `p` holds. -/
noncomputable def truth (p : Prop) : Val := .vBool (@decide p (Classical.propDecidable p))

/-- `v` is the value `True`. -/
abbrev IsTrue (v : Val) : Prop := v = .vBool true

theorem isTrue_truth {p : Prop} : IsTrue (truth p) ↔ p := by simp [truth]

theorem vBool_decide {p : Prop} [Decidable p] : Val.vBool (decide p) = truth p := by
  unfold truth; congr

theorem truth_congr {p q : Prop} (h : p ↔ q) : truth p = truth q := by rw [propext h]

/-- Assignments to the variables of a quantifier; `typed` ones only range over the given types. -/
def Assigns (M : Model) (typed : Bool) (params : Array PyParam) (vs : List Val) : Prop :=
  vs.length = params.toList.length ∧
    (typed = true → ∀ pv ∈ params.toList.zip vs, M.hasType pv.1.ty pv.2)

/-- Give the variables `params` the values `vs`. -/
def bind (params : Array PyParam) (vs : List Val) (env : Env) : Env :=
  bindParams (params.toList.map PyParam.name) vs env

/-! ## Equality of values can be computed -/

mutual
private def eqVal : Val → Val → Bool
  | .vInt a, .vInt b => a == b
  | .vBool a, .vBool b => a == b
  | .vStr a, .vStr b => a == b
  | .vNone, .vNone | .vUnit, .vUnit => true
  | .vArray ⟨xs⟩, .vArray ⟨ys⟩ | .vTuple ⟨xs⟩, .vTuple ⟨ys⟩ => eqVals xs ys
  | .vRecord c ⟨xs⟩, .vRecord d ⟨ys⟩ => c == d && eqVals xs ys
  | .vSome a, .vSome b => eqVal a b
  | _, _ => false

private def eqVals : List Val → List Val → Bool
  | [], [] => true
  | a :: xs, b :: ys => eqVal a b && eqVals xs ys
  | _, _ => false
end

mutual
private theorem eqVal_iff (a b : Val) : eqVal a b = true ↔ a = b := by
  match a with
  | .vArray ⟨xs⟩ => cases b with
    | vArray ys => obtain ⟨ys⟩ := ys; simp [eqVal, eqVals_iff xs ys]
    | _ => simp [eqVal]
  | .vTuple ⟨xs⟩ => cases b with
    | vTuple ys => obtain ⟨ys⟩ := ys; simp [eqVal, eqVals_iff xs ys]
    | _ => simp [eqVal]
  | .vRecord _ ⟨xs⟩ => cases b with
    | vRecord _ ys => obtain ⟨ys⟩ := ys; simp [eqVal, eqVals_iff xs ys]
    | _ => simp [eqVal]
  | .vSome a => cases b with
    | vSome b => simp [eqVal, eqVal_iff a b]
    | _ => simp [eqVal]
  | .vInt _ | .vBool _ | .vStr _ | .vNone | .vUnit => cases b <;> simp [eqVal]

private theorem eqVals_iff (xs ys : List Val) : eqVals xs ys = true ↔ xs = ys := by
  match xs, ys with
  | [], [] | [], _ :: _ | _ :: _, [] => simp [eqVals]
  | a :: xs, b :: ys => simp [eqVals, eqVal_iff a b, eqVals_iff xs ys]
end

instance : DecidableEq Val := fun a b => decidable_of_iff _ (eqVal_iff a b)

/-! ## Python -/

/-- All values, unless evaluating one of them raises. -/
def strict : List (Option Val) → Option (List Val)
  | [] => some []
  | none :: _ => none
  | some v :: rest => (strict rest).map (v :: ·)

/-- `a and b and ...`, which stops at the first `False`. -/
def pyAnd : List (Option Val) → Option Val
  | [] => some (.vBool true)
  | some (.vBool true) :: rest => pyAnd rest
  | some (.vBool false) :: _ => some (.vBool false)
  | _ => none

/-- `a or b or ...`, which stops at the first `True`. -/
def pyOr : List (Option Val) → Option Val
  | [] => some (.vBool false)
  | some (.vBool false) :: rest => pyOr rest
  | some (.vBool true) :: _ => some (.vBool true)
  | _ => none

/-- `all(b for ... if g)` (`every`) or `any(b for ... if g)` over the pairs `(g, b)`: elements with a
false `g` are skipped, and the loop stops as soon as the result is known. -/
def pyLoop (every : Bool) : List (Option Val × Option Val) → Option Val
  | [] => some (.vBool every)
  | (some (.vBool false), _) :: rest => pyLoop every rest
  | (some (.vBool true), some (.vBool b)) :: rest => if b = every then pyLoop every rest else some (.vBool b)
  | _ => none

/-- `[b for ... if g]` over the pairs `(g, b)`. -/
def pyComp : List (Option Val × Option Val) → Option (List Val)
  | [] => some []
  | (some (.vBool false), _) :: rest => pyComp rest
  | (some (.vBool true), some v) :: rest => (pyComp rest).map (v :: ·)
  | _ => none

/-- `range(lo, hi)` -/
def pyRange (lo hi : Int) : List Int := (List.range (hi - lo).toNat).map fun (i : Nat) => lo + (i : Int)

def pyCompare (op : String) (a b : Val) : Option Val :=
  if op = "eq" then some (.vBool (decide (a = b)))
  else if op = "ne" then some (.vBool (decide (a ≠ b)))
  else
    match a, b with
    | .vInt x, .vInt y =>
      if op = "lt" then some (.vBool (decide (x < y)))
      else if op = "le" then some (.vBool (decide (x ≤ y)))
      else if op = "gt" then some (.vBool (decide (x > y)))
      else if op = "ge" then some (.vBool (decide (x ≥ y)))
      else none
    | .vStr x, .vStr y =>
      if op = "lt" then some (.vBool (decide (x < y)))
      else if op = "le" then some (.vBool (decide (x ≤ y)))
      else if op = "gt" then some (.vBool (decide (x > y)))
      else if op = "ge" then some (.vBool (decide (x ≥ y)))
      else none
    | x, .vArray xs =>
      if op = "mem" then some (.vBool (decide (∃ y ∈ xs.toList, y = x)))
      else if op = "not_mem" then some (.vBool (decide (¬ ∃ y ∈ xs.toList, y = x)))
      else none
    | _, _ => none

/-- `get_opt(xs, i)`. When the element itself is `None`, Lean has `some none`, which is not `none`. -/
def pyGetOpt (xs : Array Val) (i : Int) : Option Val :=
  match (if 0 ≤ i then xs[i.toNat]? else none) with
  | none => some .vNone
  | some v => if v = .vNone then none else some v

/-- Built-in total functions, as `pyspec.predicates` implements them. -/
def pyTotal (name : String) (args : List Val) : Option Val :=
  match args with
  | [.vInt a] =>
    if name = "neg" then some (.vInt (-a))
    else if name = "abs" then some (.vInt (if a < 0 then -a else a))
    else if name = "to_nat" then some (.vInt (max 0 a))
    else if name = "str" then some (.vStr (toString a))
    else if name = "int_cast" then some (.vInt a)
    else if name = "option_int" then some (.vInt a)
    else none
  | [.vArray xs] => if name = "len" then some (.vInt xs.size) else none
  | [.vNone] => if name = "option_int" then some .vNone else none
  | [.vStr s] => if name = "str_len" then some (.vInt s.length) else none
  | [.vInt a, .vInt b] =>
    if name = "add" then some (.vInt (a + b))
    else if name = "sub" then some (.vInt (a - b))
    else if name = "mul" then some (.vInt (a * b))
    else if name = "min" then some (.vInt (if b < a then b else a))
    else if name = "max" then some (.vInt (if b > a then b else a))
    else if name = "fdiv" then some (.vInt (if b = 0 then 0 else Int.fdiv a b))
    else if name = "fmod" then some (.vInt (if b = 0 then a else Int.fmod a b))
    else if name = "range" then some (.vArray ((pyRange a b).map Val.vInt).toArray)
    else if name = "safe_div" then some (if b = 0 then .vNone else .vInt (Int.fdiv a b))
    else if name = "safe_mod" then some (if b = 0 then .vNone else .vInt (Int.fmod a b))
    else none
  | [.vArray xs, .vArray ys] => if name = "concat" then some (.vArray (xs ++ ys)) else none
  | [.vStr s, .vStr t] => if name = "concat" then some (.vStr (s ++ t)) else none
  | [.vArray xs, .vInt i] =>
    -- An index outside the list raises or counts from the end, so the checker demands a guard.
    if name = "index" then if 0 ≤ i then xs.toList[i.toNat]? else none
    else if name = "get_opt" then pyGetOpt xs i
    else none
  | [.vArray xs, .vInt i, d] =>
    if name = "get_or" then some (if 0 ≤ i then (xs.toList[i.toNat]?).getD d else d)
    else match d with
      | .vInt hi =>
        if name = "slice_list" then
          some (.vArray ((xs.toList.take (max 0 hi).toNat).drop (max 0 i).toNat).toArray)
        else none
      | _ => none
  | _ => none

/-- The Lean functions that take a function. -/
def higherOrder : List String :=
  ["SpecCore.CountP", "SpecCore.ForallInRange", "SpecCore.ExistsInRange", "Array.map", "Array.filter"]

/-- Lean names with a fixed meaning. The checker does not let a function or variable reuse them. -/
def leanBuiltins : List String :=
  ["decide", "Int.fdiv", "Int.fmod", "Int.toNat", "Int.natAbs", "toString", "String.length", "min", "max"] ++ higherOrder

def isBool : Val → Bool
  | .vBool _ => true
  | _ => false

def pyCall (M : Model) (name result : String) (args : List Val) : Option Val :=
  let v := M.call name args.toArray
  if name ∈ leanBuiltins then none
  else if (result = "bool" ∨ result = "prop") ∧ isBool v = false then none
  else some v

/-- How many of the results are `True`. -/
def pyCount : List (Option Val) → Option Int
  | [] => some 0
  | some (.vBool b) :: rest => (pyCount rest).map ((if b then 1 else 0) + ·)
  | _ => none

/-- `count_p`, `forall_in_range` and `exists_in_range`: `body` on the elements from `lo` to `hi` (exclusive). -/
def pySpan (name : String) (xs : Array Val) (lo hi : Int) (body : Val → Option Val) : Option Val :=
  let elems := (xs.toList.take hi.toNat).drop lo.toNat
  if name = "count_p" then (pyCount (elems.map body)).map .vInt
  else if name = "forall_in_range" then pyLoop true (elems.map fun v => (some (.vBool true), body v))
  else if name = "exists_in_range" then pyLoop false (elems.map fun v => (some (.vBool true), body v))
  else none

mutual
/-- The variables that a `case` pattern binds, or `none` if it does not match. `PatCtor "some"` is a pattern
for the value of an optional that is not `None`. -/
def matchPat (pat : PyPattern) (v : Val) : Option (List (String × Val)) :=
  match pat with
  | .PatWildcard => some []
  | .PatCapture x => some [(x, v)]
  | .PatAs sub x => (matchPat sub v).map ((x, v) :: ·)
  | .PatInt n => if v = .vInt n then some [] else none
  | .PatBool b => if v = .vBool b then some [] else none
  | .PatStr s => if v = .vStr s then some [] else none
  | .PatNone => if v = .vNone then some [] else none
  | .PatOr pats => matchAny pats.toList v
  | .PatCtor ctor pats =>
    if ctor = "some" then if v = .vNone then none else matchAll pats.toList [v]
    else match v with
      | .vRecord c vs => if ctor = c then matchAll pats.toList vs.toList else none
      | _ => none
termination_by sizeOf pat
decreasing_by
  all_goals first
    | (simp +arith; done)
    | (have : sizeOf pats.toList < sizeOf pats := by cases pats; simp +arith
       simp +arith; omega)

def matchAll (pats : List PyPattern) (vs : List Val) : Option (List (String × Val)) :=
  match pats, vs with
  | [], [] => some []
  | p :: ps, v :: vs => (matchPat p v).bind fun bs => (matchAll ps vs).map (bs ++ ·)
  | _, _ => none
termination_by sizeOf pats

def matchAny (pats : List PyPattern) (v : Val) : Option (List (String × Val)) :=
  match pats with
  | [] => none
  | p :: ps => (matchPat p v).or (matchAny ps v)
termination_by sizeOf pats
end

/-- Give the variables of a pattern their values. -/
def install (bindings : List (String × Val)) (env : Env) : Env :=
  bindings.foldl (fun e (x, v) => e.set x v) env

/-- The result of the first arm that matches. -/
def firstArm {α : Type} : List (Option α) → Option α
  | [] => none
  | some r :: _ => some r
  | none :: rest => firstArm rest

/-- Whether the name `x` occurs in `f`, free or bound. -/
def mentions (x : String) (f : PyForm) : Bool :=
  match f with
  | .FName y => x == y
  | .FInt _ | .FBool _ | .FStr _ | .FNone => false
  | .FField b _ => mentions x b
  | .FList items | .FTuple items | .FAnd items | .FOr items | .FTotal _ items | .FCall _ items _ =>
    (items.attach.map fun ⟨i, _⟩ => mentions x i).toList.any id
  | .FTupleGet b _ _ | .FNot b | .FSome b => mentions x b
  | .FCompare _ l r | .FImplies l r | .FIff l r => mentions x l || mentions x r
  | .FIf t y n => mentions x t || mentions x y || mentions x n
  | .FRange _ v lo hi guards body =>
    x == v || mentions x lo || mentions x hi ||
      (guards.attach.map fun ⟨g, _⟩ => mentions x g).toList.any id || mentions x body
  | .FEach _ v items guards body | .FComp ⟨v, _⟩ _ items guards body =>
    x == v || mentions x items || (guards.attach.map fun ⟨g, _⟩ => mentions x g).toList.any id || mentions x body
  | .FSpan _ items lo hi ⟨v, _⟩ _ body => x == v || mentions x items || mentions x lo || mentions x hi || mentions x body
  | .FQuant _ params body => (params.toList.map PyParam.name).contains x || mentions x body
  -- A `match` is a statement, so it is never inside an expression.
  | .FMatch _ _ | .FArm _ _ => true

open Classical in
/-- `forall` (`every`) or `exists` over all assignments, where `body` has to be a `bool` for each. -/
noncomputable def pyQuant (M : Model) (every : Bool) (params : Array PyParam) (body : List Val → Option Val) :
    Option Val :=
  if ∀ vs, Assigns M true params vs → ∃ b, body vs = some (.vBool b) then
    some (truth (if every then ∀ vs, Assigns M true params vs → body vs = some (.vBool true)
      else ∃ vs, Assigns M true params vs ∧ body vs = some (.vBool true)))
  else none

/-- The value of a contract formula in Python, or `none` if it has none (see the file header).
`quant` gives `forall` and `exists` their meaning. Everything else can be computed, so
`tests/test_contract_fuzz.py` compares this definition with CPython on random contracts.

`implies(a, b)` is `True` when `a` is `False` even if `b` would raise, as in
`forall(int, lambda i: implies(0 <= i < len(xs), ...))`. A call would raise in Python, so the checker
accepts such a `b` only below `forall` and `exists`. -/
def evalWith (quant : Bool → Array PyParam → (List Val → Option Val) → Option Val) (M : Model) (env : Env)
    (f : PyForm) : Option Val :=
  match f with
  | .FName x => env x
  | .FInt n => some (.vInt n)
  | .FBool b => some (.vBool b)
  | .FStr s => some (.vStr s)
  | .FNone => some .vNone
  | .FSome item =>
    match evalWith quant M env item with
    | some .vNone => none
    | r => r
  | .FField base attr => (evalWith quant M env base).map (M.field attr)
  | .FList items =>
    (strict (items.attach.map fun ⟨i, _⟩ => evalWith quant M env i).toList).map fun vs => .vArray vs.toArray
  | .FTuple items =>
    (strict (items.attach.map fun ⟨i, _⟩ => evalWith quant M env i).toList).map fun vs => .vTuple vs.toArray
  | .FTupleGet base i arity =>
    match evalWith quant M env base with
    | some (.vTuple vs) => if vs.size = arity ∧ 0 ≤ i then vs.toList[i.toNat]? else none
    | _ => none
  | .FCompare op l r =>
    match evalWith quant M env l, evalWith quant M env r with
    | some a, some b => pyCompare op a b
    | _, _ => none
  | .FAnd items => pyAnd (items.attach.map fun ⟨i, _⟩ => evalWith quant M env i).toList
  | .FOr items => pyOr (items.attach.map fun ⟨i, _⟩ => evalWith quant M env i).toList
  | .FNot item =>
    match evalWith quant M env item with
    | some (.vBool b) => some (.vBool !b)
    | _ => none
  | .FImplies l r =>
    match evalWith quant M env l with
    | some (.vBool false) => some (.vBool true)
    | some (.vBool true) =>
      match evalWith quant M env r with
      | some (.vBool b) => some (.vBool b)
      | _ => none
    | _ => none
  | .FIff l r =>
    match evalWith quant M env l, evalWith quant M env r with
    | some (.vBool a), some (.vBool b) => some (.vBool (a == b))
    | _, _ => none
  | .FIf t y n =>
    match evalWith quant M env t with
    | some (.vBool true) => evalWith quant M env y
    | some (.vBool false) => evalWith quant M env n
    | _ => none
  | .FTotal name args =>
    (strict (args.attach.map fun ⟨a, _⟩ => evalWith quant M env a).toList).bind (pyTotal name)
  | .FCall name args result =>
    (strict (args.attach.map fun ⟨a, _⟩ => evalWith quant M env a).toList).bind (pyCall M name result)
  | .FRange every x lo hi guards body =>
    -- The checker rejects a loop variable that also occurs in the bounds.
    if mentions x lo || mentions x hi then none
    else
      match evalWith quant M env lo, evalWith quant M env hi with
      | some (.vInt l), some (.vInt h) =>
        pyLoop every ((pyRange l h).map fun n =>
          (pyAnd (guards.attach.map fun ⟨g, _⟩ => evalWith quant M (env.set x (.vInt n)) g).toList,
            evalWith quant M (env.set x (.vInt n)) body))
      | _, _ => none
  | .FEach every x items guards body =>
    if mentions x items then none
    else
      match evalWith quant M env items with
      | some (.vArray xs) =>
        pyLoop every (xs.toList.map fun v =>
          (pyAnd (guards.attach.map fun ⟨g, _⟩ => evalWith quant M (env.set x v) g).toList,
            evalWith quant M (env.set x v) body))
      | _ => none
  | .FComp ⟨x, _⟩ _ items guards body =>
    match evalWith quant M env items with
    | some (.vArray xs) =>
      (pyComp (xs.toList.map fun v =>
        (pyAnd (guards.attach.map fun ⟨g, _⟩ => evalWith quant M (env.set x v) g).toList,
          evalWith quant M (env.set x v) body))).map fun vs => .vArray vs.toArray
    | _ => none
  | .FSpan name items lo hi ⟨x, _⟩ _ body =>
    match evalWith quant M env items, evalWith quant M env lo, evalWith quant M env hi with
    | some (.vArray xs), some (.vInt l), some (.vInt h) =>
      pySpan name xs l h fun v => evalWith quant M (env.set x v) body
    | _, _, _ => none
  | .FQuant every params body => quant every params fun vs => evalWith quant M (bind params vs env) body
  | .FMatch subject arms =>
    match evalWith quant M env subject with
    | some v => (firstArm (arms.attach.map fun ⟨a, _⟩ =>
        match _h : a with
        | .FArm pat body => (matchPat pat v).map fun bs => evalWith quant M (install bs env) body
        | _ => some none).toList).join
    | none => none
  | .FArm _ _ => none
termination_by sizeOf f
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := Array.sizeOf_lt_of_mem ‹_ ∈ _›; simp +arith at this ⊢; omega)

/-- `evalWith` for the quantifiers, which cannot run in Python: they mean what their names say. -/
noncomputable abbrev evalForm (M : Model) : Env → PyForm → Option Val := evalWith (pyQuant M) M

/-! ## Lean -/

/-- `p → q → ... → r` -/
def arrows : List Val → Prop
  | [] => True
  | [v] => IsTrue v
  | v :: w :: rest => IsTrue v → arrows (w :: rest)

/-- An `Option` the way Python sees it. `some none` has no counterpart there. -/
def flatten (M : Model) : Val → Val
  | .vSome .vNone => M.junk
  | .vSome v => v
  | v => v

/-- A function on two integers. -/
def onInts (M : Model) (f : Int → Int → Val) : List Val → Val
  | [.vInt a, .vInt b] => f a b
  | _ => M.junk

/-- An order on integers or strings. -/
noncomputable def order (M : Model) (int : Int → Int → Prop) (str : String → String → Prop) : List Val → Val
  | [.vInt a, .vInt b] => truth (int a b)
  | [.vStr a, .vStr b] => truth (str a b)
  | _ => M.junk

noncomputable def member (M : Model) (p : Val → Array Val → Prop) : List Val → Val
  | [a, .vArray xs] => truth (p a xs)
  | _ => M.junk

noncomputable def onProps (M : Model) (p : Val → Val → Prop) : List Val → Val
  | [a, b] => truth (p a b)
  | _ => M.junk

def tupleGet (M : Model) : List Val → Val
  | [.vTuple vs, .vInt i, .vInt _] => (vs[i.toNat]?).getD M.junk
  | _ => M.junk

def arrayIndex (M : Model) : List Val → Val
  | [.vArray xs, .vInt i] => (xs[i.toNat]?).getD M.junk
  | _ => M.junk

def single (M : Model) (f : Val → Val) : List Val → Val
  | [v] => f v
  | _ => M.junk

def onInt (M : Model) (f : Int → Val) : Val → Val
  | .vInt a => f a
  | _ => M.junk

open Classical in
noncomputable def leanIf (M : Model) : List Val → Val
  | [c, a, b] => if IsTrue c then a else b
  | _ => M.junk

/-- The Lean operators that `lean_printer.py` prints for `LogicOp kind`. -/
noncomputable def leanOp (M : Model) (kind : String) (args : List Val) : Val :=
  match kind with
  | "none" => .vNone
  | "some" => flatten M (evalPrimitive .PrimSome args.toArray)
  | "array" => .vArray args.toArray
  | "tuple" => .vTuple args.toArray
  | "tuple_get" => tupleGet M args
  | "eq" => onProps M (· = ·) args
  | "ne" => onProps M (· ≠ ·) args
  | "lt" => order M (· < ·) (· < ·) args
  | "le" => order M (· ≤ ·) (· ≤ ·) args
  | "gt" => order M (· > ·) (· > ·) args
  | "ge" => order M (· ≥ ·) (· ≥ ·) args
  | "mem" => member M (· ∈ ·) args
  | "not_mem" => member M (· ∉ ·) args
  | "and" => truth (∀ v ∈ args, IsTrue v)
  | "or" => truth (∃ v ∈ args, IsTrue v)
  | "implies" => truth (arrows args)
  | "iff" => onProps M (fun a b => IsTrue a ↔ IsTrue b) args
  | "not" => single M (fun a => truth (¬ IsTrue a)) args
  | "bool_not" => single M (fun | .vBool b => .vBool !b | _ => M.junk) args
  | "if" => leanIf M args
  | "add" => onInts M (fun a b => .vInt (a + b)) args
  | "sub" => onInts M (fun a b => .vInt (a - b)) args
  | "mul" => onInts M (fun a b => .vInt (a * b)) args
  | "neg" => single M (onInt M fun a => .vInt (-a)) args
  | "range" => onInts M (fun a b => .vArray (Array.ofFn (n := (b - a).toNat) fun k => .vInt (a + (k.val : Int)))) args
  | "concat" => evalPrimitive .PrimConcat args.toArray
  | "len" => single M (fun | .vArray xs => .vInt xs.size | _ => M.junk) args
  | "int_cast" | "option_int" => single M id args
  | "index" => arrayIndex M args
  | "safe_div" => flatten M (evalPrimitive .PrimSafeDiv args.toArray)
  | "safe_mod" => flatten M (evalPrimitive .PrimSafeMod args.toArray)
  | "get_opt" => flatten M (evalPrimitive .PrimGetOpt args.toArray)
  | "get_or" => evalPrimitive .PrimGetOr args.toArray
  | "slice_list" => evalPrimitive .PrimSlice args.toArray
  | _ => M.junk

/-- A predicate that takes a sequence, a range and a function. -/
def onSpan (M : Model) (p : Array Val → Nat → Nat → (Val → Val) → Val) : List Val → List (Val → Val) → Val
  | [.vArray xs, .vInt lo, .vInt hi, _], [_, _, _, fn] => p xs lo.toNat hi.toNat fn
  | _, _ => M.junk

open Classical in
/-- `CountP` takes the function first. -/
noncomputable def leanCount (M : Model) : List Val → List (Val → Val) → Val
  | [_, .vArray xs, .vInt lo, .vInt hi], fn :: _ =>
    .vInt (SpecCore.CountP (fun v => decide (IsTrue (fn v))) xs lo.toNat hi.toNat)
  | _, _ => M.junk

/-- A function that takes a function and an array. -/
def onArray (M : Model) (f : (Val → Val) → Array Val → Array Val) : List Val → List (Val → Val) → Val
  | [_, .vArray xs], fn :: _ => .vArray (f fn xs)
  | _, _ => M.junk

open Classical in
/-- Lean functions that `lower_form_spec` calls by name; every other name is in the `Model`. `fns` has the
arguments that are lambdas, as functions. The `SpecCore` definitions are the ones that contracts use. -/
noncomputable def leanCall (M : Model) (name : String) (args : List Val) (fns : List (Val → Val)) : Val :=
  match name with
  | "decide" => single M id args
  | "Int.fdiv" => onInts M (fun a b => .vInt (Int.fdiv a b)) args
  | "Int.fmod" => onInts M (fun a b => .vInt (Int.fmod a b)) args
  | "Int.toNat" => single M (onInt M fun a => .vInt a.toNat) args
  | "Int.natAbs" => single M (onInt M fun a => .vInt a.natAbs) args
  | "toString" => single M (onInt M fun a => .vStr (toString a)) args
  | "String.length" => single M (fun | .vStr s => .vInt s.length | _ => M.junk) args
  | "min" => onInts M (fun a b => .vInt (min a b)) args
  | "max" => onInts M (fun a b => .vInt (max a b)) args
  | "SpecCore.CountP" => leanCount M args fns
  | "SpecCore.ForallInRange" =>
    onSpan M (fun xs lo hi fn => truth (SpecCore.ForallInRange xs lo hi fun v => IsTrue (fn v))) args fns
  | "SpecCore.ExistsInRange" =>
    onSpan M (fun xs lo hi fn => truth (SpecCore.ExistsInRange xs lo hi fun v => IsTrue (fn v))) args fns
  | "Array.map" => onArray M (fun fn xs => xs.map fn) args fns
  | "Array.filter" => onArray M (fun fn xs => xs.filter fun v => decide (IsTrue (fn v))) args fns
  | _ => M.call name args.toArray

/-- Whether the printed formula is a `Prop`, not a `Bool`. -/
def isProp (e : LogicExpr) : Bool :=
  match e with
  | .LogicBool _ proposition => proposition
  | .LogicBind kind _ _ _ => kind != "lambda"
  | .LogicOp kind args =>
    if kind = "if" then ((args.attach.map fun ⟨a, _⟩ => isProp a).toList.drop 1).any id
    else kind ∈ ["eq", "ne", "lt", "le", "gt", "ge", "mem", "not_mem", "and", "or", "implies", "iff", "not"]
  | .LogicMatch _ _ => true
  | _ => false

/-- The value of a Lean formula. -/
noncomputable def meaning (M : Model) (env : Env) (e : LogicExpr) : Val :=
  match e with
  | .LogicName x => (env x).getD M.junk
  | .LogicInt n => .vInt n
  | .LogicBool b _ => .vBool b
  | .LogicStr s => .vStr s
  | .LogicCall name args =>
    leanCall M name (args.attach.map fun ⟨a, _⟩ => meaning M env a).toList
      (args.attach.map fun ⟨a, _⟩ => fun v =>
        match _h : a with
        | .LogicBind _ params _ body => meaning M (bind params [v] env) body
        | _ => M.junk).toList
  | .LogicOp kind args =>
    if kind = "field" then
      match args.toList, (args.attach.map fun ⟨a, _⟩ => meaning M env a).toList with
      | [_, .LogicName attr], [v, _] => M.field attr v
      | _, _ => M.junk
    -- Lean does not turn a `Prop` into a `Bool` inside a tuple, an array or `some`.
    else if kind ∈ ["tuple", "array", "some"] ∧ args.toList.any isProp then M.junk
    else leanOp M kind (args.attach.map fun ⟨a, _⟩ => meaning M env a).toList
  | .LogicBind kind params typed body =>
    if kind = "forall" then truth (∀ vs, Assigns M typed params vs → IsTrue (meaning M (bind params vs env) body))
    else if kind = "exists" then
      truth (∃ vs, Assigns M typed params vs ∧ IsTrue (meaning M (bind params vs env) body))
    else M.junk
  | .LogicMatch subject arms =>
    (firstArm (arms.attach.map fun ⟨a, _⟩ =>
      match _h : a with
      | .LogicArm pat body => (matchPat pat (meaning M env subject)).map fun bs => meaning M (install bs env) body
      | _ => none).toList).getD M.junk
  | .LogicArm _ _ => M.junk
termination_by sizeOf e
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := Array.sizeOf_lt_of_mem ‹_ ∈ _›; simp +arith at this ⊢; omega)

/-! ## The result does not depend on variables that do not occur -/

private theorem attach_map_toList {α β : Type} (xs : Array α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x).toList = xs.toList.map f := by
  simp

private theorem set_agree {x : String} {e e' : Env} (h : ∀ y, y ≠ x → e y = e' y) (z : String) (v : Val) :
    ∀ y, y ≠ x → e.set z v y = e'.set z v y := by
  intro y hy
  simp only [Env.set]
  split <;> simp_all

private theorem bindParams_agree {x : String} (ps : List String) (vs : List Val) :
    ∀ {e e' : Env}, (∀ y, y ≠ x → e y = e' y) → ∀ y, y ≠ x → bindParams ps vs e y = bindParams ps vs e' y := by
  induction ps generalizing vs with
  | nil => intro e e' h; simpa [bindParams] using h
  | cons p ps ih =>
    intro e e' h
    cases vs with
    | nil => simpa [bindParams] using h
    | cons v vs => simpa only [bindParams] using ih vs (set_agree h p v)

private theorem any_map_false {x : String} {items : List PyForm} (h : (items.map (mentions x)).any id = false)
    {i : PyForm} (hi : i ∈ items) : mentions x i = false := by
  simp only [List.any_map, List.any_eq_false] at h
  simpa using h i hi

theorem evalWith_congr (q : Bool → Array PyParam → (List Val → Option Val) → Option Val) (M : Model) {x : String} {e e' : Env} (h : ∀ y, y ≠ x → e y = e' y) (f : PyForm)
    (hf : mentions x f = false) : evalWith q M e f = evalWith q M e' f := by
  match f with
  | .FName y =>
    have : y ≠ x := by simp only [mentions, beq_eq_false_iff_ne] at hf; exact hf.symm
    simpa only [evalWith] using h y this
  | .FInt _ | .FBool _ | .FStr _ | .FNone => simp only [evalWith]
  | .FField b _ =>
    simp only [mentions] at hf
    simp only [evalWith, evalWith_congr q M h b hf]
  | .FList items | .FTuple items | .FAnd items | .FOr items | .FTotal _ items | .FCall _ items _ =>
    simp only [mentions, attach_map_toList] at hf
    have : items.toList.map (evalWith q M e) = items.toList.map (evalWith q M e') :=
      List.map_congr_left fun i hi => evalWith_congr q M h i (any_map_false hf hi)
    simp only [evalWith, attach_map_toList, this]
  | .FTupleGet b _ _ | .FNot b | .FSome b =>
    simp only [mentions] at hf
    simp only [evalWith, evalWith_congr q M h b hf]
  | .FCompare _ l r | .FImplies l r | .FIff l r =>
    simp only [mentions, Bool.or_eq_false_iff] at hf
    simp only [evalWith, evalWith_congr q M h l hf.1, evalWith_congr q M h r hf.2]
  | .FIf t y n =>
    simp only [mentions, Bool.or_eq_false_iff] at hf
    simp only [evalWith, evalWith_congr q M h t hf.1.1, evalWith_congr q M h y hf.1.2, evalWith_congr q M h n hf.2]
  | .FRange _ v lo hi guards body =>
    simp only [mentions, attach_map_toList, Bool.or_eq_false_iff] at hf
    obtain ⟨⟨⟨⟨_, hlo⟩, hhi⟩, hg⟩, hb⟩ := hf
    have hgs : ∀ w, guards.toList.map (evalWith q M (e.set v w)) = guards.toList.map (evalWith q M (e'.set v w)) :=
      fun w => List.map_congr_left fun i hi => evalWith_congr q M (set_agree h v w) i (any_map_false hg hi)
    have hbs : ∀ w, evalWith q M (e.set v w) body = evalWith q M (e'.set v w) body :=
      fun w => evalWith_congr q M (set_agree h v w) body hb
    simp only [evalWith, attach_map_toList, evalWith_congr q M h lo hlo, evalWith_congr q M h hi hhi, hgs, hbs]
  | .FEach _ v items guards body | .FComp ⟨v, _⟩ _ items guards body =>
    simp only [mentions, attach_map_toList, Bool.or_eq_false_iff] at hf
    obtain ⟨⟨⟨_, hi⟩, hg⟩, hb⟩ := hf
    have hgs : ∀ w, guards.toList.map (evalWith q M (e.set v w)) = guards.toList.map (evalWith q M (e'.set v w)) :=
      fun w => List.map_congr_left fun i hi => evalWith_congr q M (set_agree h v w) i (any_map_false hg hi)
    have hbs : ∀ w, evalWith q M (e.set v w) body = evalWith q M (e'.set v w) body :=
      fun w => evalWith_congr q M (set_agree h v w) body hb
    simp only [evalWith, attach_map_toList, evalWith_congr q M h items hi, hgs, hbs]
  | .FQuant _ params body =>
    simp only [mentions, Bool.or_eq_false_iff] at hf
    have hbs : ∀ vs, evalWith q M (bind params vs e) body = evalWith q M (bind params vs e') body :=
      fun vs => evalWith_congr q M (bindParams_agree _ vs h) body hf.2
    simp only [evalWith, hbs]
  | .FSpan _ items lo hi ⟨v, _⟩ _ body =>
    simp only [mentions, Bool.or_eq_false_iff] at hf
    obtain ⟨⟨⟨⟨_, hi'⟩, hlo⟩, hhi⟩, hb⟩ := hf
    have hbs : ∀ w, evalWith q M (e.set v w) body = evalWith q M (e'.set v w) body :=
      fun w => evalWith_congr q M (set_agree h v w) body hb
    simp only [evalWith, evalWith_congr q M h items hi', evalWith_congr q M h lo hlo, evalWith_congr q M h hi hhi, hbs]
  | .FMatch _ _ | .FArm _ _ => simp [mentions] at hf
termination_by sizeOf f
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

/-! ## Built-in operations agree -/

private theorem meaning_op {M : Model} {env : Env} {kind : String} {args : Array LogicExpr}
    (h : kind ∉ ["field", "tuple", "array", "some"]) :
    meaning M env (.LogicOp kind args) = leanOp M kind (args.toList.map (meaning M env)) := by
  rw [List.mem_cons, not_or] at h
  simp only [meaning, attach_map_toList, h.1, h.2, ite_false, false_and]

/-- A lambda as the function that it stands for. -/
private noncomputable def asFun (M : Model) (env : Env) (e : LogicExpr) (v : Val) : Val :=
  match e with
  | .LogicBind _ params _ body => meaning M (bind params [v] env) body
  | _ => M.junk

private theorem meaning_apply {M : Model} {env : Env} {name : String} {args : Array LogicExpr} :
    meaning M env (.LogicCall name args) =
      leanCall M name (args.toList.map (meaning M env)) (args.toList.map (asFun M env)) := by
  rw [meaning, attach_map_toList]
  congr 1
  rw [← attach_map_toList]
  congr 2
  funext ⟨a, _⟩ v
  cases a <;> simp only [asFun]

private theorem meaning_call {M : Model} {env : Env} {name : String} {args : Array LogicExpr} (h : name ∉ higherOrder) :
    meaning M env (.LogicCall name args) = leanCall M name (args.toList.map (meaning M env)) [] := by
  simp only [higherOrder, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [meaning_apply]
  unfold leanCall
  split <;> simp_all

private theorem compare_sound {M : Model} {op : String} {a b v : Val} (h : pyCompare op a b = some v) :
    op ∉ ["field", "tuple", "array", "some"] ∧ leanOp M op [a, b] = v := by
  unfold pyCompare at h
  simp only [vBool_decide] at h
  split at h
  · subst op
    simp only [Option.some.injEq] at h
    exact ⟨by simp, by simp only [leanOp, onProps, h]⟩
  split at h
  · subst op
    simp only [Option.some.injEq] at h
    exact ⟨by simp, by simp only [leanOp, onProps, ← h]⟩
  split at h
  · repeat' split at h
    all_goals simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals subst op; subst h; exact ⟨by simp, by simp [leanOp, order]⟩
  · repeat' split at h
    all_goals simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals subst op; subst h; exact ⟨by simp, by simp [leanOp, order]⟩
  · repeat' split at h
    all_goals simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals subst op; subst h; exact ⟨by simp, by simp [leanOp, member]⟩
  · simp at h

private theorem extract_eq {xs : Array Val} {lo hi : Int} :
    xs.extract lo.toNat hi.toNat = ((xs.toList.take (max 0 hi).toNat).drop (max 0 lo).toNat).toArray := by
  have h : ∀ i : Int, (max 0 i).toNat = i.toNat := by omega
  apply Array.ext'
  simp [h, List.drop_take]

private theorem getOpt_sound {M : Model} {xs : Array Val} {i : Int} {v : Val} (h : pyGetOpt xs i = some v) :
    flatten M (evalPrimitive .PrimGetOpt #[.vArray xs, .vInt i]) = v := by
  simp only [pyGetOpt] at h
  simp only [evalPrimitive]
  by_cases hi : i < 0
  · have : ¬ 0 ≤ i := by omega
    simp only [this, ite_false, Option.some.injEq] at h
    simp [hi, ← h, flatten]
  · have : 0 ≤ i := by omega
    simp only [this, ite_true] at h
    simp only [hi, ite_false]
    cases hx : xs[i.toNat]? with
    | none => simp_all [flatten]
    | some w =>
      simp only [hx] at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h
      cases w <;> simp_all [flatten]

private theorem range_eq {lo hi : Int} : Array.ofFn (n := (hi - lo).toNat) (fun k => Val.vInt (lo + (k.val : Int))) =
    ((pyRange lo hi).map Val.vInt).toArray := by
  apply Array.ext <;> simp [pyRange]

private theorem range_sound {M : Model} {env : Env} {args : Array LogicExpr} {vs : List Val} {v : Val}
    (ha : args.toList.map (meaning M env) = vs) (h : pyTotal "range" vs = some v) :
    meaning M env (.LogicOp "range" args) = v := by
  rw [meaning_op (by simp), ha]
  unfold pyTotal at h
  split at h
  case h_5 a b =>
    simp only [String.reduceEq, ite_false, ite_true, Option.some.injEq] at h
    simp only [leanOp, onInts, ← h, range_eq]
  all_goals simp at h
  split at h <;> simp at h

private theorem total_sound {M : Model} {env : Env} {name : String} {args : Array LogicExpr} {vs : List Val} {v : Val}
    (ha : args.toList.map (meaning M env) = vs) (h : pyTotal name vs = some v) :
    meaning M env (lower_total_spec name args) = v := by
  by_cases hr : name = "range"
  · subst name
    simpa [lower_total_spec, Id.run, id_pure_eq] using range_sound ha h
  unfold pyTotal at h
  repeat' split at h
  all_goals try simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst name
  all_goals simp only [lower_total_spec, Id.run, id_pure_eq]
  all_goals simp [meaning_op, meaning_call, higherOrder, ha, leanOp, leanCall, onInts, single, onInt, arrayIndex]
  all_goals
    first
    | exact h
    | exact getOpt_sound h
    | (subst h; simp [evalPrimitive]; done)
    | (subst h; congr 1; omega)
    | (subst h; simp only [evalPrimitive]; split <;> simp_all [flatten]; done)
    | (simp_all [Int.fdiv_zero, Int.fmod_zero]; done)
    | (subst h; simp only [evalPrimitive]; exact congrArg _ extract_eq)
    | (subst h; simp only [evalPrimitive]; grind)

private theorem call_sound {M : Model} {env : Env} {name result : String} {prop : Bool} {args : Array LogicExpr}
    {vs : List Val} {v : Val} (ha : args.toList.map (meaning M env) = vs) (h : pyCall M name result vs = some v) :
    meaning M env (lower_call_spec name args result prop) = v := by
  unfold pyCall at h
  simp only at h
  split at h
  · simp at h
  rename_i hn
  split at h
  · simp at h
  rename_i hb
  simp only [Option.some.injEq] at h
  have hc : meaning M env (.LogicCall name args) = v := by
    simp only [leanBuiltins, List.mem_append, not_or] at hn
    rw [meaning_call hn.2, ha, ← h]
    simp only [higherOrder, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    unfold leanCall
    split <;> simp_all
  unfold lower_call_spec
  simp only [Id.run, id_pure_eq]
  split
  · rename_i hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    rw [meaning_op (by simp)]
    simp only [List.map_cons, List.map_nil, hc, leanOp]
    cases v <;> simp_all [isBool, meaning, truth, onProps]
  · split
    · rw [meaning_call (by simp [higherOrder])]
      simp only [List.map_cons, List.map_nil, hc, leanCall, single, id]
    · exact hc

/-! ## Sequences and loops agree -/

private theorem strict_map {α : Type} {xs : List α} {E : α → Option Val} {D : α → Val}
    (hx : ∀ x ∈ xs, ∀ v, E x = some v → D x = v) {vs : List Val} (h : strict (xs.map E) = some vs) :
    xs.map D = vs := by
  induction xs generalizing vs with
  | nil => simp [strict] at h; simp [h]
  | cons a xs ih =>
    cases ha : E a with
    | none => simp [strict, ha] at h
    | some v =>
      simp only [List.map_cons, ha, strict, Option.map_eq_some_iff] at h
      obtain ⟨ws, hw, rfl⟩ := h
      rw [List.map_cons, hx a (by simp) v ha, ih (fun x hm => hx x (by simp [hm])) hw]

private theorem and_sound {α : Type} {xs : List α} {E : α → Option Val} {D : α → Val}
    (hx : ∀ x ∈ xs, ∀ v, E x = some v → D x = v) {v : Val} (h : pyAnd (xs.map E) = some v) :
    v = truth (∀ x ∈ xs, IsTrue (D x)) := by
  induction xs with
  | nil => simp [pyAnd] at h; simp [← h, truth]
  | cons a xs ih =>
    cases ha : E a with
    | none => simp [pyAnd, ha] at h
    | some w =>
      have hd := hx a (by simp) w ha
      simp only [List.map_cons, ha] at h
      unfold pyAnd at h
      split at h <;> simp_all
      subst h; simp [truth]

private theorem or_sound {α : Type} {xs : List α} {E : α → Option Val} {D : α → Val}
    (hx : ∀ x ∈ xs, ∀ v, E x = some v → D x = v) {v : Val} (h : pyOr (xs.map E) = some v) :
    v = truth (∃ x ∈ xs, IsTrue (D x)) := by
  induction xs with
  | nil => simp [pyOr] at h; simp [← h, truth]
  | cons a xs ih =>
    cases ha : E a with
    | none => simp [pyOr, ha] at h
    | some w =>
      have hd := hx a (by simp) w ha
      simp only [List.map_cons, ha] at h
      unfold pyOr at h
      split at h <;> simp_all
      subst h; simp [truth]

/-- A loop that stops early still says whether the formula holds for all (or some) elements. -/
private theorem loop_sound {α : Type} {xs : List α} {G B : α → Option Val} {g b : α → Prop}
    (hg : ∀ x ∈ xs, ∀ v, G x = some v → (IsTrue v ↔ g x)) (hb : ∀ x ∈ xs, ∀ v, B x = some v → (IsTrue v ↔ b x))
    {every : Bool} {v : Val} (h : pyLoop every (xs.map fun x => (G x, B x)) = some v) :
    v = truth (if every then ∀ x ∈ xs, g x → b x else ∃ x ∈ xs, g x ∧ b x) := by
  induction xs with
  | nil => cases every <;> simp [pyLoop] at h <;> simp [← h, truth]
  | cons a xs ih =>
    have hga := hg a (by simp)
    have hba := hb a (by simp)
    have ih := ih (fun x hx => hg x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
    simp only [List.map_cons] at h
    unfold pyLoop at h
    split at h
    · simp at *
    · simp_all
    · rename_i c rest h1
      simp only [List.cons.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨h1, h2⟩, hr⟩ := h1
      subst hr
      have ga := (hga _ h1).1 rfl
      have ba := hba _ h2
      split at h
      · rw [ih h]; apply truth_congr; subst every; cases c <;> simp_all
      · simp only [Option.some.injEq] at h; subst h
        cases c <;> cases every <;> simp_all [truth]
    · simp at h

private theorem comp_sound {xs vs : List Val} {G B : Val → Option Val} {g : Val → Bool} {b : Val → Val}
    (hg : ∀ x v, G x = some v → (IsTrue v ↔ g x = true)) (hb : ∀ x v, B x = some v → b x = v)
    (h : pyComp (xs.map fun x => (G x, B x)) = some vs) : (xs.filter g).map b = vs := by
  induction xs generalizing vs with
  | nil => simpa [pyComp] using h
  | cons a xs ih =>
    have hga := hg a
    simp only [List.map_cons] at h
    unfold pyComp at h
    split at h
    · simp at *
    · rename_i h1
      simp only [List.cons.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨h1, _⟩, rfl⟩ := h1
      have : g a = false := by have := hga _ h1; simpa using this
      simp [this, ih h]
    · rename_i h1
      simp only [List.cons.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h1
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ws, hw, rfl⟩ := h
      have : g a = true := (hga _ h1).1 rfl
      simp [this, ih hw, hb a _ h2]
    · simp at h

private theorem mem_range {lo hi n : Int} : n ∈ pyRange lo hi ↔ lo ≤ n ∧ n < hi := by
  simp only [pyRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(n - lo).toNat, by omega, by omega⟩

private theorem mem_span {xs : Array Val} {lo hi : Nat} {v : Val} :
    v ∈ (xs.toList.take hi).drop lo ↔ ∃ (i : Nat) (h : i < xs.size), lo ≤ i ∧ i < hi ∧ xs[i] = v := by
  simp only [List.mem_iff_getElem, List.getElem_drop, List.getElem_take, List.length_drop, List.length_take,
    Array.length_toList, Array.getElem_toList]
  constructor
  · rintro ⟨n, h, rfl⟩
    exact ⟨lo + n, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, h, h1, h2, rfl⟩
    exact ⟨i - lo, by omega, by simp only [Nat.add_sub_cancel' h1]⟩

private theorem count_append {as : List (Option Val)} {b : Option Val} {n : Int} (h : pyCount (as ++ [b]) = some n) :
    ∃ m c, pyCount as = some m ∧ b = some (.vBool c) ∧ n = m + if c then 1 else 0 := by
  induction as generalizing n with
  | nil =>
    simp only [List.nil_append] at h
    unfold pyCount at h
    split at h <;> simp_all [pyCount]
  | cons a as ih =>
    match a with
    | some (.vBool c) =>
      simp only [List.cons_append, pyCount, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      obtain ⟨m, d, hm, hd, rfl⟩ := ih hk
      exact ⟨(if c then 1 else 0) + m, d, by simp [pyCount, hm], hd, by omega⟩
    | none => simp [pyCount] at h
    | some (.vInt _) | some (.vStr _) | some .vNone | some (.vArray _) | some (.vTuple _) | some (.vRecord _ _)
    | some (.vSome _) | some .vUnit => simp [pyCount] at h

private theorem count_sound {xs : Array Val} {lo hi : Nat} {E : Val → Option Val} {p : Val → Bool}
    (hp : ∀ v b, E v = some (.vBool b) → p v = b) {n : Int}
    (h : pyCount (((xs.toList.take hi).drop lo).map E) = some n) : (SpecCore.CountP p xs lo hi : Int) = n := by
  induction hi generalizing n with
  | zero => simp [pyCount] at h; simp [SpecCore.CountP, ← h]
  | succ hi ih =>
    unfold SpecCore.CountP
    split
    · rename_i hle
      by_cases hs : hi < xs.size
      · have : (xs.toList.take (hi + 1)).drop lo = (xs.toList.take hi).drop lo ++ [xs[hi]] := by
          rw [List.take_add_one, List.drop_append_of_le_length (by simp; omega)]
          simp [hs]
        rw [this, List.map_append, List.map_cons, List.map_nil] at h
        obtain ⟨m, c, hm, hc, rfl⟩ := count_append h
        simp only [hs, dite_true, hp _ _ hc, Int.natCast_add, ih hm]
        cases c <;> simp
      · have : xs.toList.take (hi + 1) = xs.toList.take hi := by
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        simp only [hs, dite_false, Nat.add_zero]
        exact ih (this ▸ h)
    · rename_i hle
      rw [List.drop_eq_nil_of_le (by simp; omega)] at h
      simp [pyCount] at h
      simp [← h]

private theorem prop_call {M : Model} {env : Env} {name : String} {args : Array LogicExpr} {prop : Bool} {v : Val}
    (h : meaning M env (.LogicCall name args) = v) : meaning M env (lower_call_spec name args "prop" prop) = v := by
  unfold lower_call_spec
  cases prop <;> simp [Id.run, id_pure_eq, meaning_call, higherOrder, leanCall, single, h]

/-- `count_p`, `forall_in_range` and `exists_in_range` agree with the `SpecCore` definitions. -/
private theorem span_sound {M : Model} {env : Env} {name x : String} {ty : PyType} {items lo hi body : LogicExpr}
    {typed prop : Bool}
    {xs : Array Val} {l h : Int} {E : Val → Option Val} {v : Val} (hx : meaning M env items = .vArray xs)
    (hl : meaning M env lo = .vInt l) (hh : meaning M env hi = .vInt h)
    (hb : ∀ w r, E w = some r → meaning M (env.set x w) body = r) (hv : pySpan name xs l h E = some v) :
    meaning M env (lower_span_spec name items lo hi (.LogicBind "lambda" #[.mk x ty] typed body) prop) = v := by
  have nat : ∀ (e : LogicExpr) (k : Int), meaning M env e = .vInt k →
      meaning M env (.LogicCall "Int.toNat" #[e]) = .vInt k.toNat := fun e k he => by
    rw [meaning_call (by simp [higherOrder])]
    simp only [List.map_cons, List.map_nil, he, leanCall, single, onInt]
  have fn : asFun M env (.LogicBind "lambda" #[.mk x ty] typed body) = fun w => meaning M (env.set x w) body := by
    funext w; simp only [asFun]; rfl
  have loop : ∀ every : Bool, pyLoop every (((xs.toList.take h.toNat).drop l.toNat).map fun w => (some (.vBool true), E w)) = some v →
      v = truth (if every then ∀ w ∈ (xs.toList.take h.toNat).drop l.toNat, True → IsTrue (meaning M (env.set x w) body)
        else ∃ w ∈ (xs.toList.take h.toNat).drop l.toNat, True ∧ IsTrue (meaning M (env.set x w) body)) := fun every hv =>
    loop_sound (G := fun _ => some (.vBool true)) (g := fun _ => True) (fun _ _ _ hg => by simp [← Option.some.inj hg])
      (fun w _ r hr => by rw [hb w r hr]) hv
  have call : ∀ f a b c d, meaning M env (.LogicCall f #[a, b, c, d]) =
      leanCall M f [meaning M env a, meaning M env b, meaning M env c, meaning M env d]
        [asFun M env a, asFun M env b, asFun M env c, asFun M env d] := fun _ _ _ _ _ => meaning_apply
  unfold pySpan at hv
  simp only at hv
  unfold lower_span_spec
  simp only [Id.run, id_pure_eq]
  split at hv
  · subst name
    simp only [Option.map_eq_some_iff] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    simp only [beq_self_eq_true, ite_true]
    rw [meaning_op (by simp)]
    simp only [List.map_cons, List.map_nil, leanOp, single, id]
    rw [call, nat _ _ hl, nat _ _ hh, hx, fn]
    simp only [leanCall, leanCount, Int.toNat_natCast]
    congr 1
    exact count_sound (fun w b hw => by simp [hb w _ hw]) hn
  split at hv
  · subst name
    rw [loop true hv]
    have : meaning M env (.LogicCall "SpecCore.ForallInRange" #[items, .LogicCall "Int.toNat" #[lo],
        .LogicCall "Int.toNat" #[hi], .LogicBind "lambda" #[.mk x ty] typed body]) =
        truth (SpecCore.ForallInRange xs l.toNat h.toNat fun w => IsTrue (meaning M (env.set x w) body)) := by
      rw [call, nat _ _ hl, nat _ _ hh, hx, fn]
      simp only [leanCall, onSpan, Int.toNat_natCast]
    simp only [beq_iff_eq, String.reduceEq, ite_false, ite_true]
    rw [prop_call this]
    apply truth_congr
    simp only [SpecCore.ForallInRange, mem_span]
    exact ⟨fun H w ⟨i, hi, h1, h2, hw⟩ _ => hw ▸ H i hi h1 h2, fun H i hi h1 h2 => H _ ⟨i, hi, h1, h2, rfl⟩ trivial⟩
  split at hv
  · subst name
    rw [loop false hv]
    have : meaning M env (.LogicCall "SpecCore.ExistsInRange" #[items, .LogicCall "Int.toNat" #[lo],
        .LogicCall "Int.toNat" #[hi], .LogicBind "lambda" #[.mk x ty] typed body]) =
        truth (SpecCore.ExistsInRange xs l.toNat h.toNat fun w => IsTrue (meaning M (env.set x w) body)) := by
      rw [call, nat _ _ hl, nat _ _ hh, hx, fn]
      simp only [leanCall, onSpan, Int.toNat_natCast]
    simp only [beq_iff_eq, String.reduceEq, ite_false, ite_true]
    rw [prop_call this]
    apply truth_congr
    simp only [SpecCore.ExistsInRange, mem_span, Bool.false_eq_true, ite_false, true_and]
    exact ⟨fun ⟨i, hi, h1, h2, hw⟩ => ⟨_, ⟨i, hi, h1, h2, rfl⟩, hw⟩, fun ⟨w, ⟨i, hi, h1, h2, h3⟩, hw⟩ => ⟨i, hi, h1, h2, h3 ▸ hw⟩⟩
  · simp at hv

private theorem firstArm_sound {α : Type} {arms : List α} {E : α → Option (Option Val)} {D : α → Option Val}
    (h : ∀ a ∈ arms, (E a = none → D a = none) ∧ ∀ v, E a = some (some v) → D a = some v) {v : Val}
    (hv : (firstArm (arms.map E)).join = some v) : firstArm (arms.map D) = some v := by
  induction arms with
  | nil => simp [firstArm] at hv
  | cons a arms ih =>
    have ha := h a (by simp)
    simp only [List.map_cons] at hv ⊢
    cases hE : E a with
    | none =>
      simp only [hE, firstArm] at hv
      simp only [ha.1 hE, firstArm]
      exact ih (fun b hb => h b (by simp [hb])) hv
    | some r =>
      simp only [hE, firstArm, Option.join_some] at hv
      subst hv
      simp only [ha.2 v hE, firstArm]

private theorem arrows_append {ps : List Val} {q : Val} :
    arrows (ps ++ [q]) ↔ ((∀ p ∈ ps, IsTrue p) → IsTrue q) := by
  induction ps with
  | nil => simp [arrows]
  | cons p ps ih =>
    have : arrows (p :: (ps ++ [q])) ↔ (IsTrue p → arrows (ps ++ [q])) := by
      cases ps <;> simp [arrows]
    rw [List.cons_append, this, ih]
    simp

private theorem region_meaning {M : Model} {env : Env} {every : Bool} {bounds guards : Array LogicExpr}
    {body : LogicExpr} :
    IsTrue (meaning M env (lower_region_spec every bounds guards body)) ↔
      if every then
        (∀ e ∈ bounds.toList, IsTrue (meaning M env e)) → (∀ e ∈ guards.toList, IsTrue (meaning M env e)) →
          IsTrue (meaning M env body)
      else
        (∀ e ∈ bounds.toList, IsTrue (meaning M env e)) ∧ (∀ e ∈ guards.toList, IsTrue (meaning M env e)) ∧
          IsTrue (meaning M env body) := by
  unfold lower_region_spec
  cases every
  · simp only [Id.run, id_pure_eq, Bool.false_eq_true, ite_false]
    rw [meaning_op (by simp)]
    simp only [leanOp, isTrue_truth, Array.toList_append, List.map_append, List.mem_append, List.map_cons,
      List.map_nil, List.mem_singleton, List.mem_map]
    rw [meaning_op (by simp)]
    simp only [leanOp]
    simp [or_imp, forall_and, truth]
  · simp only [Id.run, id_pure_eq, ite_true]
    rw [meaning_op (by simp)]
    simp only [leanOp, isTrue_truth, Array.toList_append, List.map_append, List.map_cons, List.map_nil]
    rw [arrows_append, meaning_op (by simp)]
    simp only [leanOp, isTrue_truth, Array.toList_append, List.map_append, List.map_cons, List.map_nil]
    rw [arrows_append]
    simp

private theorem assigns_int {M : Model} {x : String} {vs : List Val} :
    Assigns M true #[PyParam.mk x .PTInt] vs ↔ ∃ n, vs = [.vInt n] := by
  unfold Assigns
  match vs with
  | [] => simp
  | [v] => simp [M.hasType_int]
  | _ :: _ :: _ => simp

private theorem assigns_any {M : Model} {p : PyParam} {vs : List Val} : Assigns M false #[p] vs ↔ ∃ v, vs = [v] := by
  unfold Assigns
  match vs with
  | [] => simp
  | [v] => simp
  | _ :: _ :: _ => simp

private theorem list_comp_sound {M : Model} {env : Env} {x : String} {ty : PyType} {typed : Bool}
    {items body : LogicExpr} {guards : Array LogicExpr} {xs : Array Val} {vs : List Val} {G B : Val → Option Val} (hi : meaning M env items = .vArray xs)
    (hg : ∀ w v, G w = some v → v = truth (∀ g ∈ guards.toList, IsTrue (meaning M (env.set x w) g)))
    (hb : ∀ w v, B w = some v → meaning M (env.set x w) body = v)
    (h : pyComp (xs.toList.map fun w => (G w, B w)) = some vs) :
    meaning M env (lower_comp_spec ⟨x, ty⟩ typed items guards body) = .vArray vs.toArray := by
  classical
  have fn : ∀ e, asFun M env (.LogicBind "lambda" #[⟨x, ty⟩] typed e) = fun w => meaning M (env.set x w) e := by
    intro e; funext w; simp only [asFun]; rfl
  have keep : ∀ w, meaning M (env.set x w) (.LogicCall "decide" #[.LogicOp "and" guards]) =
      truth (∀ g ∈ guards.toList, IsTrue (meaning M (env.set x w) g)) := by
    intro w
    rw [meaning_call (by simp [higherOrder])]
    simp only [List.map_cons, List.map_nil, leanCall, single, id]
    rw [meaning_op (by simp)]
    simp only [leanOp]
    apply truth_congr
    simp
  have key := comp_sound (g := fun w => decide (∀ g ∈ guards.toList, IsTrue (meaning M (env.set x w) g)))
    (fun w v hv => by rw [hg w v hv, isTrue_truth, decide_eq_true_iff]) hb h
  unfold lower_comp_spec
  simp only [Id.run, id_pure_eq]
  split
  · rw [meaning_apply]
    simp only [List.map_cons, List.map_nil]
    rw [meaning_apply (name := "Array.filter")]
    simp only [List.map_cons, List.map_nil, hi, fn, keep, leanCall, onArray, isTrue_truth]
    congr 1
    apply Array.ext'
    simp [← key]
  · rename_i hn
    have : guards = #[] := by simpa using hn
    subst this
    rw [meaning_apply]
    simp only [List.map_cons, List.map_nil, hi, fn, leanCall, onArray]
    congr 1
    apply Array.ext'
    rw [← key, List.filter_eq_self.2 (by simp)]
    simp

/-! ## The translation preserves the meaning of every contract -/

/-- What `is_prop_form_spec` calls a value is not a `Prop` in Lean. -/
private theorem isProp_lower (f : PyForm) (h : is_prop_form_spec f = false) : isProp (lower_form_spec f false) = false := by
  match f with
  | .FIf t y n =>
    have hy := isProp_lower y
    have hn := isProp_lower n
    unfold is_prop_form_spec at h
    simp only [Id.run, id_pure_eq, Bool.or_eq_false_iff] at h
    unfold lower_form_spec
    simp [Id.run, id_pure_eq, isProp, hy h.1, hn h.2]
  | .FName _ | .FInt _ | .FBool _ | .FStr _ | .FNone | .FField _ _ | .FList _ | .FTuple _ | .FTupleGet _ _ _
  | .FNot _ | .FSome _ =>
    unfold lower_form_spec
    simp [Id.run, id_pure_eq, isProp]
  | .FSpan _ _ _ _ _ _ _ =>
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq, lower_span_spec, lower_call_spec]
    repeat' split
    all_goals simp_all [isProp]
  | .FComp _ _ _ _ _ =>
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq, lower_comp_spec]
    split <;> simp [isProp]
  | .FTotal _ args =>
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq, lower_total_spec]
    -- Without a short name for the arguments, `split` exceeds its step limit.
    generalize args.attach.map (fun x => lower_form_spec x.val false) = lowered
    repeat' split
    all_goals
      first
      | (simp [isProp]; done)
      | (rename_i hn
         simp only [beq_iff_eq] at hn
         simp [isProp, hn]
         done)
      | (rename_i hn
         simp only [Bool.or_eq_true, beq_iff_eq] at hn
         rcases hn with (((h | h) | h) | h) | h <;> simp [isProp, h])
      | (rename_i hn
         simp only [Bool.or_eq_true, beq_iff_eq] at hn
         rcases hn with ((h | h) | h) | h <;> simp [isProp, h])
  | .FCall _ _ _ =>
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq, lower_call_spec]
    repeat' split
    all_goals simp_all [isProp]
  | .FCompare _ _ _ | .FAnd _ | .FOr _ | .FImplies _ _ | .FIff _ _ | .FRange _ _ _ _ _ _ | .FEach _ _ _ _ _
  | .FQuant _ _ _ | .FMatch _ _ | .FArm _ _ =>
    unfold is_prop_form_spec at h
    simp [Id.run, id_pure_eq] at h
termination_by sizeOf f

/-- A tuple or list element as `lower_form_spec` translates it. -/
private def lowerItem (f : PyForm) : LogicExpr :=
  if is_prop_form_spec f then .LogicCall "decide" #[lower_form_spec f false] else lower_form_spec f false

private theorem isProp_lowerItem (f : PyForm) : isProp (lowerItem f) = false := by
  unfold lowerItem
  split
  · simp [isProp]
  · rename_i h
    exact isProp_lower f (by simpa using h)

private theorem meaning_lowerItem {M : Model} {env : Env} {f : PyForm} :
    meaning M env (lowerItem f) = meaning M env (lower_form_spec f false) := by
  unfold lowerItem
  split
  · simp [meaning_call, higherOrder, leanCall, single]
  · rfl

private theorem meaning_items {M : Model} {env : Env} {kind : String} (hk : kind ∈ ["tuple", "array", "some"])
    {items : Array PyForm} :
    meaning M env (.LogicOp kind (items.map lowerItem)) =
      leanOp M kind (items.toList.map fun f => meaning M env (lower_form_spec f false)) := by
  have h : (items.toList.map lowerItem).any isProp = false := by simp [isProp_lowerItem]
  have hf : kind ≠ "field" := by rintro rfl; simp at hk
  simp only [meaning, array_attach_map_eq, Array.toList_map, hf, h, ite_false, Bool.false_eq_true, and_false,
    List.map_map]
  congr 1
  exact List.map_congr_left fun f _ => meaning_lowerItem

private theorem bind_one {p : PyParam} {v : Val} {env : Env} : bind #[p] [v] env = env.set p.name v := rfl

private theorem bind_meaning {M : Model} {env : Env} {every typed : Bool} {params : Array PyParam} {body : LogicExpr} :
    meaning M env (.LogicBind (if every then "forall" else "exists") params typed body) =
      truth (if every then ∀ vs, Assigns M typed params vs → IsTrue (meaning M (bind params vs env) body)
        else ∃ vs, Assigns M typed params vs ∧ IsTrue (meaning M (bind params vs env) body)) := by
  cases every <;> simp [meaning]

/-- One `case` of a `match` on `w` in Python, and in Lean. -/
private noncomputable def evalArm (M : Model) (env : Env) (w : Val) (a : PyForm) : Option (Option Val) :=
  match a with
  | .FArm pat body => (matchPat pat w).map fun bs => evalForm M (install bs env) body
  | _ => some none

private noncomputable def meaningArm (M : Model) (env : Env) (w : Val) (a : LogicExpr) : Option Val :=
  match a with
  | .LogicArm pat body => (matchPat pat w).map fun bs => meaning M (install bs env) body
  | _ => none

private theorem eval_match {M : Model} {env : Env} {subject : PyForm} {arms : Array PyForm} :
    evalForm M env (.FMatch subject arms) =
      (evalForm M env subject).bind fun w => (firstArm (arms.toList.map (evalArm M env w))).join := by
  rw [evalForm, evalWith]
  cases evalWith (pyQuant M) M env subject with
  | none => rfl
  | some w =>
    simp only [Option.bind_some]
    rw [← attach_map_toList]
    congr 4
    funext ⟨a, _⟩
    cases a <;> simp only [evalArm]

private theorem meaning_match {M : Model} {env : Env} {subject : LogicExpr} {arms : Array LogicExpr} :
    meaning M env (.LogicMatch subject arms) =
      (firstArm (arms.toList.map (meaningArm M env (meaning M env subject)))).getD M.junk := by
  rw [meaning, ← attach_map_toList]
  congr 4
  funext ⟨a, _⟩
  cases a <;> simp only [meaningArm]

/-- **If Python evaluates a contract formula to `v`, the generated Lean formula also means `v`.** -/
theorem lower_form_sound (M : Model) (env : Env) (f : PyForm) (prop : Bool) {v : Val}
    (h : evalForm M env f = some v) : meaning M env (lower_form_spec f prop) = v := by
  match f with
  | .FName x =>
    unfold lower_form_spec
    simp only [evalForm, evalWith] at h
    simp [Id.run, id_pure_eq, meaning, h]
  | .FInt _ | .FBool _ | .FStr _ =>
    unfold lower_form_spec
    simpa [Id.run, id_pure_eq, evalForm, evalWith, meaning] using h
  | .FNone =>
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [meaning_op (by simp)]
    simpa [evalForm, evalWith, leanOp, onProps, order, member, tupleGet, single, leanIf] using h
  | .FSome item =>
    simp only [evalForm, evalWith] at h
    split at h
    · simp at h
    rename_i hn
    have ih := lower_form_sound M env item false h
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    change meaning M env (.LogicOp "some" #[lowerItem item]) = v
    rw [show #[lowerItem item] = #[item].map lowerItem by simp, meaning_items (by simp)]
    simp only [List.map_cons, List.map_nil, ih, leanOp, evalPrimitive]
    unfold flatten
    split <;> simp_all
  | .FField base attr =>
    simp only [evalForm, evalWith, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    have ih := lower_form_sound M env base false hw
    unfold lower_form_spec
    simp [Id.run, id_pure_eq, meaning, ih]
  | .FList items =>
    simp only [evalForm, evalWith, attach_map_toList, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    have ih := strict_map (fun i hi v hv => lower_form_sound M env i false hv) hvs
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    change meaning M env (.LogicOp "array" (items.attach.map fun i => lowerItem i.val)) = _
    rw [show (items.attach.map fun i => lowerItem i.val) = items.map lowerItem by simp]
    rw [meaning_items (by simp), ih]
    simp only [leanOp]
  | .FTuple items =>
    simp only [evalForm, evalWith, attach_map_toList, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    have ih := strict_map (fun i hi v hv => lower_form_sound M env i false hv) hvs
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    change meaning M env (.LogicOp "tuple" (items.attach.map fun i => lowerItem i.val)) = _
    rw [show (items.attach.map fun i => lowerItem i.val) = items.map lowerItem by simp]
    rw [meaning_items (by simp), ih]
    simp only [leanOp]
  | .FTupleGet base i arity =>
    simp only [evalForm, evalWith] at h
    split at h <;> try simp at h
    rename_i vs hb
    have ih := lower_form_sound M env base false hb
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [meaning_op (by simp)]
    simp only [List.map_cons, List.map_nil, ih, leanOp, tupleGet, meaning]
    simp [h.2]
  | .FCompare op l r =>
    simp only [evalForm, evalWith] at h
    split at h <;> try simp at h
    rename_i a b ha hb
    obtain ⟨hop, hv⟩ := compare_sound (M := M) h
    have hl : meaning M env (.LogicCall "decide" #[lower_form_spec l false]) = a := by
      simp [meaning_call, higherOrder, leanCall, single, lower_form_sound M env l false ha]
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    split <;> rw [meaning_op hop] <;>
      simp only [List.map_cons, List.map_nil, hl, lower_form_sound M env l false ha, lower_form_sound M env r false hb, hv]
  | .FAnd items =>
    simp only [evalForm, evalWith, attach_map_toList] at h
    have hv := and_sound (fun i hi v hv => lower_form_sound M env i true hv) h
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [meaning_op (by simp), hv]
    simp only [leanOp]
    apply truth_congr
    simp
  | .FOr items =>
    simp only [evalForm, evalWith, attach_map_toList] at h
    have hv := or_sound (fun i hi v hv => lower_form_sound M env i true hv) h
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [meaning_op (by simp), hv]
    simp only [leanOp]
    apply truth_congr
    simp
  | .FNot item =>
    simp only [evalForm, evalWith] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i b hb
    have ih := lower_form_sound M env item prop hb
    subst h
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    cases prop <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
      rw [meaning_op (by simp)] <;>
      simp only [List.map_cons, List.map_nil, ih, leanOp, single]
    cases b <;> simp [truth]
  | .FImplies l r =>
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [meaning_op (by simp)]
    simp only [List.map_cons, List.map_nil, leanOp, arrows]
    simp only [evalForm, evalWith] at h
    split at h <;> try simp at h
    · rename_i hl
      simp only [lower_form_sound M env l true hl, ← h]
      simp [truth]
    · rename_i hl
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      rename_i b hr
      simp only [lower_form_sound M env l true hl, lower_form_sound M env r true hr, ← h]
      cases b <;> simp [truth]
  | .FIff l r =>
    simp only [evalForm, evalWith] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i a b ha hb
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [meaning_op (by simp)]
    simp only [List.map_cons, List.map_nil, leanOp, onProps, lower_form_sound M env l true ha,
      lower_form_sound M env r true hb, ← h]
    cases a <;> cases b <;> simp [truth]
  | .FIf t y n =>
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [meaning_op (by simp)]
    simp only [evalForm, evalWith] at h
    split at h <;> try simp at h
    · rename_i ht
      simp [leanOp, leanIf, lower_form_sound M env t true ht, lower_form_sound M env y prop h]
    · rename_i ht
      simp [leanOp, leanIf, lower_form_sound M env t true ht, lower_form_sound M env n prop h]
  | .FTotal name args =>
    simp only [evalForm, evalWith, attach_map_toList, Option.bind_eq_some_iff] at h
    obtain ⟨vs, hvs, hv⟩ := h
    have ih := strict_map (fun i hi v hv => lower_form_sound M env i false hv) hvs
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    exact total_sound (by simpa [Function.comp_def] using ih) hv
  | .FCall name args result =>
    simp only [evalForm, evalWith, attach_map_toList, Option.bind_eq_some_iff] at h
    obtain ⟨vs, hvs, hv⟩ := h
    have ih := strict_map (fun i hi v hv => lower_form_sound M env i false hv) hvs
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    exact call_sound (by simpa [Function.comp_def] using ih) hv
  | .FRange every x lo hi guards body =>
    simp only [evalForm, evalWith, attach_map_toList] at h
    split at h <;> try simp at h
    rename_i hm
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hm
    split at h <;> try simp at h
    rename_i l u hl hu
    have hset : ∀ w, ∀ y, y ≠ x → env.set x w y = env y := fun w y hy => by simp [Env.set, hy]
    have hlo : ∀ w, meaning M (env.set x w) (lower_form_spec lo false) = .vInt l := fun w =>
      lower_form_sound M _ lo false ((evalWith_congr _ M (hset w) lo hm.1).trans hl)
    have hhi : ∀ w, meaning M (env.set x w) (lower_form_spec hi false) = .vInt u := fun w =>
      lower_form_sound M _ hi false ((evalWith_congr _ M (hset w) hi hm.2).trans hu)
    have hv := loop_sound (g := fun n => ∀ g ∈ guards.toList, IsTrue (meaning M (env.set x (.vInt n)) (lower_form_spec g true)))
      (b := fun n => IsTrue (meaning M (env.set x (.vInt n)) (lower_form_spec body true)))
      (fun n _ v hv => by
        rw [and_sound (fun g hg v hv => lower_form_sound M _ g true hv) hv, isTrue_truth])
      (fun n _ v hv => by rw [lower_form_sound M _ body true hv]) h
    have bounds : ∀ n : Int, (∀ e ∈ [LogicExpr.LogicOp "le" #[lower_form_spec lo false, .LogicName x],
        LogicExpr.LogicOp "lt" #[.LogicName x, lower_form_spec hi false]],
        IsTrue (meaning M (env.set x (.vInt n)) e)) ↔ n ∈ pyRange l u := by
      intro n
      have hx : meaning M (env.set x (.vInt n)) (.LogicName x) = .vInt n := by simp [meaning, Env.set]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [meaning_op (by simp), meaning_op (by simp)]
      simp only [List.map_cons, List.map_nil, hx, hlo, hhi, leanOp, order, isTrue_truth, mem_range]
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [bind_meaning, hv]
    apply truth_congr
    simp only [region_meaning, assigns_int]
    cases every
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, h1, h2, h3⟩
        exact ⟨n, (bounds n).1 h1, by simpa [bind_one] using h2, h3⟩
      · rintro ⟨n, h1, h2, h3⟩
        exact ⟨_, ⟨n, rfl⟩, (bounds n).2 h1, by simpa [bind_one] using h2, h3⟩
    · simp only [ite_true]
      constructor
      · intro H n h1 h2
        exact H _ ⟨n, rfl⟩ ((bounds n).2 h1) (by simpa [bind_one] using h2)
      · rintro H _ ⟨n, rfl⟩ h1 h2
        exact H n ((bounds n).1 h1) (by simpa [bind_one] using h2)
  | .FEach every x items guards body =>
    simp only [evalForm, evalWith, attach_map_toList] at h
    split at h <;> try simp at h
    rename_i hm
    simp only [Bool.not_eq_true] at hm
    split at h <;> try simp at h
    rename_i xs hxs
    have hset : ∀ w, ∀ y, y ≠ x → env.set x w y = env y := fun w y hy => by simp [Env.set, hy]
    have hi : ∀ w, meaning M (env.set x w) (lower_form_spec items false) = .vArray xs := fun w =>
      lower_form_sound M _ items false ((evalWith_congr _ M (hset w) items hm).trans hxs)
    have hv := loop_sound (g := fun w => ∀ g ∈ guards.toList, IsTrue (meaning M (env.set x w) (lower_form_spec g true)))
      (b := fun w => IsTrue (meaning M (env.set x w) (lower_form_spec body true)))
      (fun n _ v hv => by
        rw [and_sound (fun g hg v hv => lower_form_sound M _ g true hv) hv, isTrue_truth])
      (fun n _ v hv => by rw [lower_form_sound M _ body true hv]) h
    have bounds : ∀ w, (∀ e ∈ [LogicExpr.LogicOp "mem" #[.LogicName x, lower_form_spec items false]],
        IsTrue (meaning M (env.set x w) e)) ↔ w ∈ xs.toList := by
      intro w
      have hx : meaning M (env.set x w) (.LogicName x) = w := by simp [meaning, Env.set]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      rw [meaning_op (by simp)]
      simp only [List.map_cons, List.map_nil, hx, hi, leanOp, member, isTrue_truth, Array.mem_toList_iff]
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [bind_meaning, hv]
    apply truth_congr
    simp only [region_meaning, assigns_any]
    cases every
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, h1, h2, h3⟩
        exact ⟨w, (bounds w).1 h1, by simpa [bind_one] using h2, h3⟩
      · rintro ⟨w, h1, h2, h3⟩
        exact ⟨_, ⟨w, rfl⟩, (bounds w).2 h1, by simpa [bind_one] using h2, h3⟩
    · simp only [ite_true]
      constructor
      · intro H w h1 h2
        exact H _ ⟨w, rfl⟩ ((bounds w).2 h1) (by simpa [bind_one] using h2)
      · rintro H _ ⟨w, rfl⟩ h1 h2
        exact H w ((bounds w).1 h1) (by simpa [bind_one] using h2)
  | .FComp ⟨x, _⟩ _ items guards body =>
    simp only [evalForm, evalWith, attach_map_toList] at h
    split at h <;> try simp at h
    rename_i xs hxs
    obtain ⟨vs, hvs, rfl⟩ := h
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    change meaning M env (lower_comp_spec _ _ _ _ (lowerItem body)) = _
    refine list_comp_sound (lower_form_sound M env items false hxs) (fun w v hv => ?_) (fun w v hv => ?_) hvs
    · rw [and_sound (fun g hg v hv => lower_form_sound M _ g true hv) hv]
      apply truth_congr
      simp
    · rw [meaning_lowerItem, lower_form_sound M _ body false hv]
  | .FQuant every params body =>
    simp only [evalForm, evalWith, pyQuant] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i hb
    have key : ∀ vs, Assigns M true params vs →
        (IsTrue (meaning M (bind params vs env) (lower_form_spec body true)) ↔
          evalWith (pyQuant M) M (bind params vs env) body = some (.vBool true)) := by
      intro vs hvs
      obtain ⟨b, hb⟩ := hb vs hvs
      rw [lower_form_sound M _ body true hb, hb]
      simp
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [bind_meaning, ← h]
    apply truth_congr
    cases every
    · simp only [Bool.false_eq_true, ite_false]
      exact exists_congr fun vs => and_congr_right (key vs)
    · simp only [ite_true]
      exact forall_congr' fun vs => imp_congr_right (key vs)
  | .FSpan name items lo hi ⟨x, ty⟩ typed body =>
    simp only [evalForm, evalWith] at h
    split at h <;> try simp at h
    rename_i xs l u hi' hl hu
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    exact span_sound (lower_form_sound M env items false hi') (lower_form_sound M env lo false hl)
      (lower_form_sound M env hi false hu) (fun w r hr => lower_form_sound M _ body _ hr) h
  | .FMatch subject arms =>
    rw [eval_match, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, h⟩ := h
    have arm : (arms.attach.map fun x => lower_form_spec x.val prop).toList = arms.toList.map (lower_form_spec · prop) := by
      simp
    unfold lower_form_spec
    simp only [Id.run, id_pure_eq]
    rw [meaning_match, lower_form_sound M env subject false hw, arm, List.map_map]
    rw [firstArm_sound (fun a ha => ?_) h, Option.getD_some]
    match a with
    | .FArm pat body =>
      have ih := fun e r => lower_form_sound M e body prop (v := r)
      unfold lower_form_spec
      simp only [evalArm, Function.comp_apply, Id.run, id_pure_eq, meaningArm, Option.map_eq_none_iff, imp_self,
        Option.map_eq_some_iff, true_and]
      rintro r ⟨bs, hbs, hr⟩
      exact ⟨bs, hbs, ih _ _ hr⟩
    | .FName _ | .FInt _ | .FBool _ | .FStr _ | .FNone | .FSome _ | .FField _ _ | .FList _ | .FTuple _ | .FTupleGet _ _ _
    | .FCompare _ _ _ | .FAnd _ | .FOr _ | .FNot _ | .FImplies _ _ | .FIff _ _ | .FIf _ _ _ | .FTotal _ _
    | .FCall _ _ _ | .FRange _ _ _ _ _ _ | .FEach _ _ _ _ _ | .FComp _ _ _ _ _ | .FSpan _ _ _ _ _ _ _ | .FQuant _ _ _
    | .FMatch _ _ => simp [evalArm]
  | .FArm _ _ => simp [evalForm, evalWith] at h
termination_by sizeOf f
decreasing_by
  all_goals
    first
    | (simp +arith; done)
    | (have := sizeOf_mem_array ‹_›; simp +arith at this ⊢; omega)

/-- **A `Prop` generated for a Python contract holds exactly when the contract is `True`.** -/
theorem contract_sound (M : Model) (env : Env) (f : PyForm) {b : Bool} (h : evalForm M env f = some (.vBool b)) :
    IsTrue (meaning M env (lower_form_spec f true)) ↔ b = true := by
  rw [lower_form_sound M env f true h]
  simp

/-- `contract_sound` for the declarations `<f>_pre` and `<f>_post` themselves. -/
theorem lower_logic_decl_sound (M : Model) (env : Env) (d : PyLogicDecl) {v : Val}
    (h : evalForm M env d.body = some v) : meaning M env (lower_logic_decl_spec d).body = v :=
  lower_form_sound M env d.body _ h

/-! ## The definitions are not empty

`demo` is a `Model`, and Python's meaning of a few contracts is what one expects.
An unguarded index outside the list has no value, so the theorems say nothing about it. -/

private def demo : Model where
  call _ _ := .vNone
  field _ v := v
  hasType ty v := match ty, v with | .PTInt, .vInt _ => True | _, _ => False
  hasType_int v := by cases v <;> simp
  junk := .vNone

private def withList (ns : List Int) : Env := fun x => if x = "xs" then some (.vArray (ns.map Val.vInt).toArray) else none

/-- `all(0 <= x for x in xs)` -/
private def allNonneg : PyForm := .FEach true "x" (.FName "xs") #[] (.FCompare "le" (.FInt 0) (.FName "x"))

/-- `xs[2]` -/
private def third : PyForm := .FTotal "index" #[.FName "xs", .FInt 2]

/-- `len(xs) > 2 and xs[2] == 7` -/
private def guarded : PyForm :=
  .FAnd #[.FCompare "gt" (.FTotal "len" #[.FName "xs"]) (.FInt 2), .FCompare "eq" third (.FInt 7)]

/-- `count_p(lambda x: 0 <= x, xs, 0, 2)` -/
private def nonnegs : PyForm :=
  .FSpan "count_p" (.FName "xs") (.FInt 0) (.FInt 2) ⟨"x", .PTInt⟩ true (.FCompare "le" (.FInt 0) (.FName "x"))

/-- `match get_opt(xs, 2): case None: return False; case v: return v > 6` -/
private def matched : PyForm :=
  .FMatch (.FTotal "get_opt" #[.FName "xs", .FInt 2])
    #[.FArm .PatNone (.FBool false), .FArm (.PatCtor "some" #[.PatCapture "v"]) (.FCompare "gt" (.FName "v") (.FInt 6))]

example : evalForm demo (withList [1, 2]) allNonneg = some (.vBool true) := by
  simp [allNonneg, evalForm, evalWith, withList, mentions, pyLoop, pyAnd, pyCompare, Env.set]

example : evalForm demo (withList [1, -1]) allNonneg = some (.vBool false) := by
  simp [allNonneg, evalForm, evalWith, withList, mentions, pyLoop, pyAnd, pyCompare, Env.set]

/-- `[x + 1 for x in xs if x > 0]` -/
private def successors : PyForm :=
  .FComp ⟨"x", .PTInt⟩ true (.FName "xs") #[.FCompare "gt" (.FName "x") (.FInt 0)] (.FTotal "add" #[.FName "x", .FInt 1])

example : evalForm demo (withList [3, -1, 4]) successors = some (.vArray #[.vInt 4, .vInt 5]) := by
  simp [successors, evalForm, evalWith, withList, strict, pyComp, pyAnd, pyTotal, pyCompare, Env.set]

/-- `[len("né"), None]`, where the list holds optionals -/
private def lengths : PyForm := .FList #[.FSome (.FTotal "str_len" #[.FStr "né"]), .FNone]

example : evalForm demo (withList []) lengths = some (.vArray #[.vInt 2, .vNone]) := by
  simp [lengths, evalForm, evalWith, strict, pyTotal]
  decide

example : evalForm demo (withList []) (.FSome .FNone) = none := by simp [evalForm, evalWith]

example : evalForm demo (withList [1, 2]) third = none := by
  simp [third, evalForm, evalWith, withList, strict, pyTotal]

example : evalForm demo (withList [1, 2]) guarded = some (.vBool false) := by
  simp [guarded, evalForm, evalWith, withList, strict, pyTotal, pyCompare, pyAnd]

example : evalForm demo (withList [5, 6, 7]) guarded = some (.vBool true) := by
  simp [guarded, third, evalForm, evalWith, withList, strict, pyTotal, pyCompare, pyAnd]

example : evalForm demo (withList [-1, 2, 3]) nonnegs = some (.vInt 1) := by
  simp [nonnegs, evalForm, evalWith, withList, pySpan, pyCount, pyCompare, Env.set]

example : evalForm demo (withList [5, 6, 7]) matched = some (.vBool true) := by
  rw [matched, eval_match]
  simp [evalForm, evalWith, withList, strict, pyTotal, pyGetOpt, firstArm, evalArm, matchPat, matchAll, install,
    pyCompare, Env.set]

example : evalForm demo (withList [5]) matched = some (.vBool false) := by
  rw [matched, eval_match]
  simp [evalForm, evalWith, withList, strict, pyTotal, pyGetOpt, firstArm, evalArm, matchPat]

end ContractProof
