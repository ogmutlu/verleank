import SpecCore

/-!
Self-hosted verified transpiler core (`PyIR -> LeanIR`) written inside the pure, total, immutable `pyspec` subset.

This module is simultaneously:
1. Executable Python used by the `py2lean` pipeline (`ast_lower -> transpiler_core -> lean_printer`),
2. Accepted by `pyspec.checker` (Stage 1 `ty` + Stage 2 pure/total/immutable AST checker), and
3. Self-transpiled by `py2lean` into `core/lean/TranspilerCore.lean`, where Lean 4
   mechanically proves big-step semantic preservation directly on the generated Lean definitions.
-/

set_option autoImplicit false

namespace TranspilerCore

open SpecCore

inductive PyType where
  | PTInt
  | PTBool
  | PTStr
  | PTUnit
  | PTList (elem : PyType)
  | PTOption (elem : PyType)
  | PTNamed (name : String)
  | PTPair (left : PyType) (right : PyType)
  | PTProp
  deriving Repr, BEq

inductive PyBinOp where
  | OpAdd
  | OpSub
  | OpMul
  | OpAnd
  | OpOr
  deriving Repr, BEq

inductive PyUnOp where
  | UnNeg
  | UnNot
  deriving Repr, BEq

inductive PyCmpOp where
  | CmpEq
  | CmpNe
  | CmpLt
  | CmpLe
  | CmpGt
  | CmpGe
  deriving Repr, BEq

inductive PurePrimitive where
  | PrimTuple
  | PrimTupleGet (index : Int) (arity : Int)
  | PrimCtor (name : String) (field_order : Array (Int))
  | PrimField (name : String) (index : Int)
  | PrimConcat
  | PrimStrInt
  | PrimStrBool
  | PrimSome
  | PrimUnit
  | PrimLiteralIndex (index : Int)
  | PrimToNat
  | PrimOptionToInt
  | PrimDecide
  | PrimProvenIndex
  | PrimSafeDiv
  | PrimSafeMod
  | PrimFDiv
  | PrimFMod
  | PrimGetOpt
  | PrimGetOr
  | PrimSlice
  | PrimAll
  | PrimAny
  deriving Repr, BEq

inductive PyExpr where
  | PEInt (value : Int)
  | PEBool (value : Bool)
  | PEStr (value : String)
  | PENone
  | PEVar (name : String)
  | PEBinOp (op : PyBinOp) (left : PyExpr) (right : PyExpr)
  | PEUnOp (op : PyUnOp) (operand : PyExpr)
  | PECmp (op : PyCmpOp) (left : PyExpr) (right : PyExpr)
  | PEIf (cond : PyExpr) (then_expr : PyExpr) (else_expr : PyExpr)
  | PELen (arr : PyExpr)
  | PEList (elems : Array (PyExpr))
  | PECompElem (var : String) (items : PyExpr) (body : PyExpr) (has_cond : Bool) (cond : PyExpr)
  | PECompRange (var : String) (lo : PyExpr) (hi : PyExpr) (body : PyExpr) (has_cond : Bool) (cond : PyExpr)
  | PECall (fn : String) (args : Array (PyExpr))
  | PEApply (op : PurePrimitive) (args : Array (PyExpr))
  | PEAscribe (value : PyExpr) (ty : PyType)
  deriving Repr, BEq

inductive PyPattern where
  | PatWildcard
  | PatCapture (name : String)
  | PatAs (pattern : PyPattern) (name : String)
  | PatInt (value : Int)
  | PatBool (value : Bool)
  | PatStr (value : String)
  | PatNone
  | PatCtor (name : String) (patterns : Array (PyPattern))
  | PatOr (patterns : Array (PyPattern))
  deriving Repr, BEq

inductive PyStmt where
  | PSLet (name : String) (val : PyExpr)
  | PSIf (cond : PyExpr) (then_body : Array (PyStmt)) (else_body : Array (PyStmt))
  | PSForRange (var : String) (lo : PyExpr) (hi : PyExpr) (body : Array (PyStmt))
  | PSForElem (var : String) (items : PyExpr) (body : Array (PyStmt))
  | PSMatch (subject : PyExpr) (arms : Array ((PyPattern × Array (PyStmt))))
  | PSWhile (cond : PyExpr) (variants : Array (PyExpr)) (body : Array (PyStmt))
  | PSReturn (val : PyExpr)
  deriving Repr, BEq

/-- Typed function parameter. -/
structure PyParam where
  name : String
  ty : PyType
  deriving Repr, BEq

inductive LogicExpr where
  | LogicName (name : String)
  | LogicInt (value : Int)
  | LogicBool (value : Bool) (proposition : Bool)
  | LogicStr (value : String)
  | LogicCall (name : String) (args : Array (LogicExpr))
  | LogicOp (kind : String) (args : Array (LogicExpr))
  | LogicBind (kind : String) (params : Array (PyParam)) (typed : Bool) (body : LogicExpr)
  | LogicMatch (subject : LogicExpr) (arms : Array (LogicExpr))
  | LogicArm (pattern : PyPattern) (body : LogicExpr)
  deriving Repr, BEq

inductive PyForm where
  | FName (name : String)
  | FInt (value : Int)
  | FBool (value : Bool)
  | FStr (value : String)
  | FNone
  | FSome (item : PyForm)
  | FField (base : PyForm) (attr : String)
  | FList (items : Array (PyForm))
  | FTuple (items : Array (PyForm))
  | FTupleGet (base : PyForm) (index : Int) (arity : Int)
  | FCompare (op : String) (left : PyForm) (right : PyForm)
  | FAnd (items : Array (PyForm))
  | FOr (items : Array (PyForm))
  | FNot (item : PyForm)
  | FImplies (left : PyForm) (right : PyForm)
  | FIff (left : PyForm) (right : PyForm)
  | FIf (test : PyForm) (yes : PyForm) (no : PyForm)
  | FTotal (name : String) (args : Array (PyForm))
  | FCall (name : String) (args : Array (PyForm)) (result : String)
  | FRange (every : Bool) (var : String) (lo : PyForm) (hi : PyForm) (guards : Array (PyForm)) (body : PyForm)
  | FEach (every : Bool) (var : String) (items : PyForm) (guards : Array (PyForm)) (body : PyForm)
  | FComp (var : PyParam) (typed : Bool) (items : PyForm) (guards : Array (PyForm)) (body : PyForm)
  | FSpan (name : String) (items : PyForm) (lo : PyForm) (hi : PyForm) (var : PyParam) (typed : Bool) (body : PyForm)
  | FQuant (every : Bool) (params : Array (PyParam)) (body : PyForm)
  | FMatch (subject : PyForm) (arms : Array (PyForm))
  | FArm (pattern : PyPattern) (body : PyForm)
  deriving Repr, BEq

/-- Single pure total function in `PyIR`. -/
structure PyFunc where
  name : String
  params : Array (PyParam)
  ret_ty : PyType
  body : Array (PyStmt)
  variants : Array (PyExpr)
  emitted_name : String
  doc : String
  deriving Repr, BEq

structure PyCtorDecl where
  name : String
  fields : Array (PyParam)
  deriving Repr, BEq

structure PyDataDecl where
  name : String
  is_sum : Bool
  derives_decidable_eq : Bool
  constructors : Array (PyCtorDecl)
  doc : String
  deriving Repr, BEq

structure PyLogicRule where
  name : String
  params : Array (PyParam)
  premises : Array (PyForm)
  conclusion : PyForm
  deriving Repr, BEq

structure PyLogicDecl where
  name : String
  before_func : Int
  kind : String
  params : Array (PyParam)
  ret_ty : PyType
  body : PyForm
  rules : Array (PyLogicRule)
  doc : String
  deriving Repr, BEq

/-- Top-level `PyIR` module. -/
structure PyModule where
  name : String
  funcs : Array (PyFunc)
  data : Array (PyDataDecl)
  logic : Array (PyLogicDecl)
  doc : String
  deriving Repr, BEq

inductive LeanType where
  | LTInt
  | LTBool
  | LTStr
  | LTUnit
  | LTArray (elem : LeanType)
  | LTOption (elem : LeanType)
  | LTNamed (name : String)
  | LTPair (left : LeanType) (right : LeanType)
  | LTProp
  deriving Repr, BEq

inductive LeanExpr where
  | LEInt (value : Int)
  | LEBool (value : Bool)
  | LEStr (value : String)
  | LENone
  | LEVar (name : String)
  | LEBinOp (op : PyBinOp) (left : LeanExpr) (right : LeanExpr)
  | LEUnOp (op : PyUnOp) (operand : LeanExpr)
  | LECmp (op : PyCmpOp) (left : LeanExpr) (right : LeanExpr)
  | LEIf (cond : LeanExpr) (then_expr : LeanExpr) (else_expr : LeanExpr)
  | LESizeInt (arr : LeanExpr)
  | LEArray (elems : Array (LeanExpr))
  | LECompElem (var : String) (items : LeanExpr) (body : LeanExpr) (has_cond : Bool) (cond : LeanExpr)
  | LECompRange (var : String) (lo : LeanExpr) (hi : LeanExpr) (body : LeanExpr) (has_cond : Bool) (cond : LeanExpr)
  | LECall (fn : String) (args : Array (LeanExpr))
  | LEApply (op : PurePrimitive) (args : Array (LeanExpr))
  | LEAscribe (value : LeanExpr) (ty : LeanType)
  deriving Repr, BEq

inductive LeanStmt where
  | LSAssign (name : String) (val : LeanExpr)
  | LSIf (cond : LeanExpr) (then_body : Array (LeanStmt)) (else_body : Array (LeanStmt))
  | LSForRange (var : String) (lo : LeanExpr) (hi : LeanExpr) (body : Array (LeanStmt))
  | LSForElem (var : String) (items : LeanExpr) (body : Array (LeanStmt))
  | LSMatch (subject : LeanExpr) (arms : Array ((PyPattern × Array (LeanStmt))))
  | LSWhile (cond : LeanExpr) (variants : Array (LeanExpr)) (body : Array (LeanStmt))
  | LSReturn (val : LeanExpr)
  deriving Repr, BEq

/-- Typed Lean function parameter. -/
structure LeanParam where
  name : String
  ty : LeanType
  deriving Repr, BEq

/-- Lowered pure total Lean function definition. -/
structure LeanFunc where
  name : String
  params : Array (LeanParam)
  ret_ty : LeanType
  body : Array (LeanStmt)
  variants : Array (LeanExpr)
  emitted_name : String
  doc : String
  deriving Repr, BEq

structure LeanCtorDecl where
  name : String
  fields : Array (LeanParam)
  deriving Repr, BEq

structure LeanDataDecl where
  name : String
  is_sum : Bool
  derives_decidable_eq : Bool
  constructors : Array (LeanCtorDecl)
  doc : String
  deriving Repr, BEq

structure LeanLogicRule where
  name : String
  params : Array (LeanParam)
  premises : Array (LogicExpr)
  conclusion : LogicExpr
  deriving Repr, BEq

structure LeanLogicDecl where
  name : String
  before_func : Int
  kind : String
  params : Array (LeanParam)
  ret_ty : LeanType
  body : LogicExpr
  rules : Array (LeanLogicRule)
  doc : String
  deriving Repr, BEq

/-- Lowered pure total Lean 4 module. -/
structure LeanModule where
  name : String
  funcs : Array (LeanFunc)
  data : Array (LeanDataDecl)
  logic : Array (LeanLogicDecl)
  doc : String
  deriving Repr, BEq

/-- Translate a `PyType` into its `LeanType` representation. -/
def lower_type_spec (t : PyType) : LeanType := Id.run do
  match t with
  | PyType.PTProp =>
    return LeanType.LTProp
  | PyType.PTInt =>
    return LeanType.LTInt
  | PyType.PTBool =>
    return LeanType.LTBool
  | PyType.PTStr =>
    return LeanType.LTStr
  | PyType.PTUnit =>
    return LeanType.LTUnit
  | (PyType.PTList (elem)) =>
    return (LeanType.LTArray ((lower_type_spec (elem))))
  | (PyType.PTOption (elem)) =>
    return (LeanType.LTOption ((lower_type_spec (elem))))
  | (PyType.PTNamed (name)) =>
    return (LeanType.LTNamed (name))
  | (PyType.PTPair (left) (right)) =>
    return (LeanType.LTPair ((lower_type_spec (left))) ((lower_type_spec (right))))

/-- Lower a pure total `PyExpr` directly into a `LeanExpr`. -/
def lower_expr_spec (e : PyExpr) : LeanExpr := Id.run do
  match e with
  | (PyExpr.PEInt (v)) =>
    return (LeanExpr.LEInt (v))
  | (PyExpr.PEBool (b)) =>
    return (LeanExpr.LEBool (b))
  | (PyExpr.PEStr (s)) =>
    return (LeanExpr.LEStr (s))
  | PyExpr.PENone =>
    return LeanExpr.LENone
  | (PyExpr.PEVar (name)) =>
    return (LeanExpr.LEVar (name))
  | (PyExpr.PEBinOp (op) (left) (right)) =>
    return (LeanExpr.LEBinOp (op) ((lower_expr_spec (left))) ((lower_expr_spec (right))))
  | (PyExpr.PEUnOp (op) (operand)) =>
    return (LeanExpr.LEUnOp (op) ((lower_expr_spec (operand))))
  | (PyExpr.PECmp (op) (left) (right)) =>
    return (LeanExpr.LECmp (op) ((lower_expr_spec (left))) ((lower_expr_spec (right))))
  | (PyExpr.PEIf (cond) (then_expr) (else_expr)) =>
    return (LeanExpr.LEIf ((lower_expr_spec (cond))) ((lower_expr_spec (then_expr))) ((lower_expr_spec (else_expr))))
  | (PyExpr.PELen (arr)) =>
    return (LeanExpr.LESizeInt ((lower_expr_spec (arr))))
  | (PyExpr.PEList (elems)) =>
    return (LeanExpr.LEArray (((elems).attach.map (fun ⟨elem, _⟩ => (lower_expr_spec (elem))))))
  | (PyExpr.PECompElem (var) (items) (body) (has_cond) (cond)) =>
    return (LeanExpr.LECompElem (var) ((lower_expr_spec (items))) ((lower_expr_spec (body))) (has_cond) ((lower_expr_spec (cond))))
  | (PyExpr.PECompRange (var) (lo) (hi) (body) (has_cond) (cond)) =>
    return (LeanExpr.LECompRange (var) ((lower_expr_spec (lo))) ((lower_expr_spec (hi))) ((lower_expr_spec (body))) (has_cond) ((lower_expr_spec (cond))))
  | (PyExpr.PECall (fn) (args)) =>
    return (LeanExpr.LECall (fn) (((args).attach.map (fun ⟨arg, _⟩ => (lower_expr_spec (arg))))))
  | (PyExpr.PEAscribe (value) (ty)) =>
    return (LeanExpr.LEAscribe ((lower_expr_spec (value))) ((lower_type_spec (ty))))
  | (PyExpr.PEApply (op) (args)) =>
    return (LeanExpr.LEApply (op) (((args).attach.map (fun ⟨arg, _⟩ => (lower_expr_spec (arg))))))

/-- Lower a single pure total `PyStmt` into a `LeanStmt`. -/
def lower_stmt_spec (s : PyStmt) : LeanStmt := Id.run do
  match s with
  | (PyStmt.PSLet (name) (val)) =>
    return (LeanStmt.LSAssign (name) ((lower_expr_spec (val))))
  | (PyStmt.PSIf (cond) (then_body) (else_body)) =>
    return (LeanStmt.LSIf ((lower_expr_spec (cond))) (((then_body).attach.map (fun ⟨ts, _⟩ => (lower_stmt_spec (ts))))) (((else_body).attach.map (fun ⟨es, _⟩ => (lower_stmt_spec (es))))))
  | (PyStmt.PSForRange (var) (lo) (hi) (body)) =>
    return (LeanStmt.LSForRange (var) ((lower_expr_spec (lo))) ((lower_expr_spec (hi))) (((body).attach.map (fun ⟨bs, _⟩ => (lower_stmt_spec (bs))))))
  | (PyStmt.PSForElem (var) (items) (body)) =>
    return (LeanStmt.LSForElem (var) ((lower_expr_spec (items))) (((body).attach.map (fun ⟨bs, _⟩ => (lower_stmt_spec (bs))))))
  | (PyStmt.PSMatch (subject) (arms)) =>
    return (LeanStmt.LSMatch ((lower_expr_spec (subject))) (((arms).attach.map (fun ⟨arm, _⟩ => ((arm).1, (((arm).2).attach.map (fun ⟨bs, _⟩ => (lower_stmt_spec (bs)))))))))
  | (PyStmt.PSWhile (cond) (variants) (body)) =>
    return (LeanStmt.LSWhile ((lower_expr_spec (cond))) (((variants).attach.map (fun ⟨measure, _⟩ => (lower_expr_spec (measure))))) (((body).attach.map (fun ⟨bs, _⟩ => (lower_stmt_spec (bs))))))
  | (PyStmt.PSReturn (val)) =>
    return (LeanStmt.LSReturn ((lower_expr_spec (val))))
termination_by sizeOf (s)
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf
       have h1 : sizeOf arm < sizeOf arms := Array.sizeOf_lt_of_mem ‹_›
       have h2 : sizeOf bs < sizeOf arm.2 := Array.sizeOf_lt_of_mem ‹_›
       cases arm
       simp +arith at *
       omega)

/-- Lower a statement block element-wise. -/
def lower_stmts_spec (stmts : Array (PyStmt)) : Array (LeanStmt) :=
  ((stmts).attach.map (fun ⟨s, _⟩ => (lower_stmt_spec (s))))

/-- Lower a pure total `PyFunc` into a `LeanFunc`. -/
def transpile_func_spec (f : PyFunc) : LeanFunc :=
  (LeanFunc.mk ((f).name) ((((f).params).attach.map (fun ⟨p, _⟩ => (LeanParam.mk ((p).name) ((lower_type_spec ((p).ty))))))) ((lower_type_spec ((f).ret_ty))) ((lower_stmts_spec ((f).body))) ((((f).variants).attach.map (fun ⟨measure, _⟩ => (lower_expr_spec (measure))))) ((f).emitted_name) ((f).doc))

def lower_data_decl_spec (data : PyDataDecl) : LeanDataDecl :=
  (LeanDataDecl.mk ((data).name) ((data).is_sum) ((data).derives_decidable_eq) ((((data).constructors).attach.map (fun ⟨c, _⟩ => (LeanCtorDecl.mk ((c).name) ((((c).fields).attach.map (fun ⟨p, _⟩ => (LeanParam.mk ((p).name) ((lower_type_spec ((p).ty))))))))))) ((data).doc))

def is_prop_type_spec (t : PyType) : Bool := Id.run do
  match t with
  | PyType.PTProp =>
    return true
  | _ =>
    return false

/-- Whether `f` becomes a Lean `Prop` although Python sees a `bool`. -/
def is_prop_form_spec (f : PyForm) : Bool := Id.run do
  match f with
  | (PyForm.FCompare (_) (_) (_)) | (PyForm.FAnd (_)) | (PyForm.FOr (_)) | (PyForm.FImplies (_) (_)) | (PyForm.FIff (_) (_)) | (PyForm.FRange (_) (_) (_) (_) (_) (_)) | (PyForm.FEach (_) (_) (_) (_) (_)) | (PyForm.FQuant (_) (_) (_)) | (PyForm.FMatch (_) (_)) | (PyForm.FArm (_) (_)) =>
    return true
  | (PyForm.FIf (_) (yes) (no)) =>
    return ((is_prop_form_spec (yes)) || (is_prop_form_spec (no)))
  | _ =>
    return false

/-- Lower a call to a built-in total function. -/
def lower_total_spec (name : String) (args : Array (LogicExpr)) : LogicExpr := Id.run do
  if ((name) == ("abs")) then
    return (LogicExpr.LogicOp ("int_cast") (#[(LogicExpr.LogicCall ("Int.natAbs") (args))]))
  if ((name) == ("fdiv")) then
    return (LogicExpr.LogicCall ("Int.fdiv") (args))
  if ((name) == ("fmod")) then
    return (LogicExpr.LogicCall ("Int.fmod") (args))
  if ((name) == ("to_nat")) then
    return (LogicExpr.LogicCall ("Int.toNat") (args))
  if ((name) == ("str_len")) then
    return (LogicExpr.LogicOp ("int_cast") (#[(LogicExpr.LogicCall ("String.length") (args))]))
  if ((name) == ("str")) then
    return (LogicExpr.LogicCall ("toString") (args))
  if (((name) == ("min")) || ((name) == ("max"))) then
    return (LogicExpr.LogicCall (name) (args))
  if ((((((name) == ("add")) || ((name) == ("sub"))) || ((name) == ("mul"))) || ((name) == ("neg"))) || ((name) == ("concat"))) then
    return (LogicExpr.LogicOp (name) (args))
  if ((((((name) == ("len")) || ((name) == ("index"))) || ((name) == ("get_opt"))) || ((name) == ("get_or"))) || ((name) == ("slice_list"))) then
    return (LogicExpr.LogicOp (name) (args))
  if (((((name) == ("safe_div")) || ((name) == ("safe_mod"))) || ((name) == ("int_cast"))) || ((name) == ("option_int"))) then
    return (LogicExpr.LogicOp (name) (args))
  if ((name) == ("range")) then
    return (LogicExpr.LogicOp (name) (args))
  return (LogicExpr.LogicCall (name) (args))

def lower_call_spec (name : String) (args : Array (LogicExpr)) (result : String) (prop : Bool) : LogicExpr := Id.run do
  if (((result) == ("bool")) && prop) then
    return (LogicExpr.LogicOp ("eq") (#[(LogicExpr.LogicCall (name) (args)), (LogicExpr.LogicBool (true) (false))]))
  if (((result) == ("prop")) && (!(prop))) then
    return (LogicExpr.LogicCall ("decide") (#[(LogicExpr.LogicCall (name) (args))]))
  return (LogicExpr.LogicCall (name) (args))

def lower_span_spec (name : String) (items : LogicExpr) (lo : LogicExpr) (hi : LogicExpr) (fn : LogicExpr) (prop : Bool) : LogicExpr := Id.run do
  let mut start := (LogicExpr.LogicCall ("Int.toNat") (#[lo]))
  let mut stop := (LogicExpr.LogicCall ("Int.toNat") (#[hi]))
  if ((name) == ("count_p")) then
    return (LogicExpr.LogicOp ("int_cast") (#[(LogicExpr.LogicCall ("SpecCore.CountP") (#[fn, items, start, stop]))]))
  if ((name) == ("exists_in_range")) then
    return (lower_call_spec ("SpecCore.ExistsInRange") (#[items, start, stop, fn]) ("prop") (prop))
  return (lower_call_spec ("SpecCore.ForallInRange") (#[items, start, stop, fn]) ("prop") (prop))

/-- `bounds -> guards -> body` below a universal quantifier, a conjunction below an existential one. -/
def lower_region_spec (every : Bool) (bounds : Array (LogicExpr)) (guards : Array (LogicExpr)) (body : LogicExpr) : LogicExpr := Id.run do
  let mut connect := (if every then "implies" else "and")
  return (LogicExpr.LogicOp (connect) (((bounds) ++ (#[(LogicExpr.LogicOp (connect) (((guards) ++ (#[body]))))]))))

/-- `body` for every `var` in `items` that satisfies all `guards`. -/
def lower_comp_spec (var : PyParam) (typed : Bool) (items : LogicExpr) (guards : Array (LogicExpr)) (body : LogicExpr) : LogicExpr := Id.run do
  let mut element := (LogicExpr.LogicBind ("lambda") (#[var]) (typed) (body))
  if (decide ((((guards).size : Int)) > ((0 : Int)))) then
    let mut keep := (LogicExpr.LogicBind ("lambda") (#[var]) (typed) ((LogicExpr.LogicCall ("decide") (#[(LogicExpr.LogicOp ("and") (guards))]))))
    return (LogicExpr.LogicCall ("Array.map") (#[element, (LogicExpr.LogicCall ("Array.filter") (#[keep, items]))]))
  return (LogicExpr.LogicCall ("Array.map") (#[element, items]))

/-- Lower a contract formula; `prop` tells whether Lean expects a `Prop` here. -/
def lower_form_spec (f : PyForm) (prop : Bool) : LogicExpr := Id.run do
  match f with
  | (PyForm.FName (name)) =>
    return (LogicExpr.LogicName (name))
  | (PyForm.FInt (v)) =>
    return (LogicExpr.LogicInt (v))
  | (PyForm.FBool (b)) =>
    return (LogicExpr.LogicBool (b) (prop))
  | (PyForm.FStr (s)) =>
    return (LogicExpr.LogicStr (s))
  | PyForm.FNone =>
    return (LogicExpr.LogicOp ("none") (#[]))
  | (PyForm.FSome (item)) =>
    return (LogicExpr.LogicOp ("some") (#[(if (is_prop_form_spec (item)) then (LogicExpr.LogicCall ("decide") (#[(lower_form_spec (item) (false))])) else (lower_form_spec (item) (false)))]))
  | (PyForm.FField (base) (attr)) =>
    return (LogicExpr.LogicOp ("field") (#[(lower_form_spec (base) (false)), (LogicExpr.LogicName (attr))]))
  | (PyForm.FList (items)) =>
    return (LogicExpr.LogicOp ("array") (((items).attach.map (fun ⟨item, _⟩ => (if (is_prop_form_spec (item)) then (LogicExpr.LogicCall ("decide") (#[(lower_form_spec (item) (false))])) else (lower_form_spec (item) (false)))))))
  | (PyForm.FTuple (items)) =>
    return (LogicExpr.LogicOp ("tuple") (((items).attach.map (fun ⟨item, _⟩ => (if (is_prop_form_spec (item)) then (LogicExpr.LogicCall ("decide") (#[(lower_form_spec (item) (false))])) else (lower_form_spec (item) (false)))))))
  | (PyForm.FTupleGet (base) (index) (arity)) =>
    return (LogicExpr.LogicOp ("tuple_get") (#[(lower_form_spec (base) (false)), (LogicExpr.LogicInt (index)), (LogicExpr.LogicInt (arity))]))
  | (PyForm.FCompare (op) (left) (right)) =>
    if ((((op) == ("mem")) || ((op) == ("not_mem"))) && (is_prop_form_spec (left))) then
      return (LogicExpr.LogicOp (op) (#[(LogicExpr.LogicCall ("decide") (#[(lower_form_spec (left) (false))])), (lower_form_spec (right) (false))]))
    return (LogicExpr.LogicOp (op) (#[(lower_form_spec (left) (false)), (lower_form_spec (right) (false))]))
  | (PyForm.FAnd (items)) =>
    return (LogicExpr.LogicOp ("and") (((items).attach.map (fun ⟨item, _⟩ => (lower_form_spec (item) (true))))))
  | (PyForm.FOr (items)) =>
    return (LogicExpr.LogicOp ("or") (((items).attach.map (fun ⟨item, _⟩ => (lower_form_spec (item) (true))))))
  | (PyForm.FNot (item)) =>
    return (LogicExpr.LogicOp ((if prop then "not" else "bool_not")) (#[(lower_form_spec (item) (prop))]))
  | (PyForm.FImplies (left) (right)) =>
    return (LogicExpr.LogicOp ("implies") (#[(lower_form_spec (left) (true)), (lower_form_spec (right) (true))]))
  | (PyForm.FIff (left) (right)) =>
    return (LogicExpr.LogicOp ("iff") (#[(lower_form_spec (left) (true)), (lower_form_spec (right) (true))]))
  | (PyForm.FIf (test) (yes) (no)) =>
    return (LogicExpr.LogicOp ("if") (#[(lower_form_spec (test) (true)), (lower_form_spec (yes) (prop)), (lower_form_spec (no) (prop))]))
  | (PyForm.FTotal (name) (args)) =>
    return (lower_total_spec (name) (((args).attach.map (fun ⟨arg, _⟩ => (lower_form_spec (arg) (false))))))
  | (PyForm.FCall (name) (args) (result)) =>
    return (lower_call_spec (name) (((args).attach.map (fun ⟨arg, _⟩ => (lower_form_spec (arg) (false))))) (result) (prop))
  | (PyForm.FRange (every) (var) (lo) (hi) (guards) (body)) =>
    return (LogicExpr.LogicBind ((if every then "forall" else "exists")) (#[(PyParam.mk (var) (PyType.PTInt))]) (true) ((lower_region_spec (every) (#[(LogicExpr.LogicOp ("le") (#[(lower_form_spec (lo) (false)), (LogicExpr.LogicName (var))])), (LogicExpr.LogicOp ("lt") (#[(LogicExpr.LogicName (var)), (lower_form_spec (hi) (false))]))]) (((guards).attach.map (fun ⟨guard, _⟩ => (lower_form_spec (guard) (true))))) ((lower_form_spec (body) (true))))))
  | (PyForm.FEach (every) (var) (items) (guards) (body)) =>
    return (LogicExpr.LogicBind ((if every then "forall" else "exists")) (#[(PyParam.mk (var) (PyType.PTInt))]) (false) ((lower_region_spec (every) (#[(LogicExpr.LogicOp ("mem") (#[(LogicExpr.LogicName (var)), (lower_form_spec (items) (false))]))]) (((guards).attach.map (fun ⟨guard, _⟩ => (lower_form_spec (guard) (true))))) ((lower_form_spec (body) (true))))))
  | (PyForm.FComp (var) (typed) (items) (guards) (body)) =>
    return (lower_comp_spec (var) (typed) ((lower_form_spec (items) (false))) (((guards).attach.map (fun ⟨guard, _⟩ => (lower_form_spec (guard) (true))))) ((if (is_prop_form_spec (body)) then (LogicExpr.LogicCall ("decide") (#[(lower_form_spec (body) (false))])) else (lower_form_spec (body) (false)))))
  | (PyForm.FSpan (name) (items) (lo) (hi) (var) (typed) (body)) =>
    return (lower_span_spec (name) ((lower_form_spec (items) (false))) ((lower_form_spec (lo) (false))) ((lower_form_spec (hi) (false))) ((LogicExpr.LogicBind ("lambda") (#[var]) (typed) ((lower_form_spec (body) (((name) != ("count_p"))))))) (prop))
  | (PyForm.FQuant (every) (params) (body)) =>
    return (LogicExpr.LogicBind ((if every then "forall" else "exists")) (params) (true) ((lower_form_spec (body) (true))))
  | (PyForm.FMatch (subject) (arms)) =>
    return (LogicExpr.LogicMatch ((lower_form_spec (subject) (false))) (((arms).attach.map (fun ⟨arm, _⟩ => (lower_form_spec (arm) (prop))))))
  | (PyForm.FArm (pattern) (body)) =>
    return (LogicExpr.LogicArm (pattern) ((lower_form_spec (body) (prop))))

def lower_logic_rule_spec (rule : PyLogicRule) : LeanLogicRule :=
  (LeanLogicRule.mk ((rule).name) ((((rule).params).attach.map (fun ⟨p, _⟩ => (LeanParam.mk ((p).name) ((lower_type_spec ((p).ty))))))) ((((rule).premises).attach.map (fun ⟨premise, _⟩ => (lower_form_spec (premise) (true))))) ((lower_form_spec ((rule).conclusion) (true))))

def lower_logic_decl_spec (decl : PyLogicDecl) : LeanLogicDecl :=
  (LeanLogicDecl.mk ((decl).name) ((decl).before_func) ((decl).kind) ((((decl).params).attach.map (fun ⟨p, _⟩ => (LeanParam.mk ((p).name) ((lower_type_spec ((p).ty))))))) ((lower_type_spec ((decl).ret_ty))) ((lower_form_spec ((decl).body) ((is_prop_type_spec ((decl).ret_ty))))) ((((decl).rules).attach.map (fun ⟨rule, _⟩ => (lower_logic_rule_spec (rule))))) ((decl).doc))

/-- Lower an entire pure total `PyModule` into a `LeanModule`. -/
def transpile_module_spec (m : PyModule) : LeanModule :=
  (LeanModule.mk ((m).name) ((((m).funcs).attach.map (fun ⟨f, _⟩ => (transpile_func_spec (f))))) ((((m).data).attach.map (fun ⟨decl, _⟩ => (lower_data_decl_spec (decl))))) ((((m).logic).attach.map (fun ⟨ld, _⟩ => (lower_logic_decl_spec (ld))))) ((m).doc))

end TranspilerCore
