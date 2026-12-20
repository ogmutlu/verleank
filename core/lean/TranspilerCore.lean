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
  premises : Array (LogicExpr)
  conclusion : LogicExpr
  deriving Repr, BEq

structure PyLogicDecl where
  name : String
  before_func : Int
  kind : String
  params : Array (PyParam)
  ret_ty : PyType
  body : LogicExpr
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

def lower_logic_rule_spec (rule : PyLogicRule) : LeanLogicRule :=
  (LeanLogicRule.mk ((rule).name) ((((rule).params).attach.map (fun ⟨p, _⟩ => (LeanParam.mk ((p).name) ((lower_type_spec ((p).ty))))))) ((rule).premises) ((rule).conclusion))

def lower_logic_decl_spec (decl : PyLogicDecl) : LeanLogicDecl :=
  (LeanLogicDecl.mk ((decl).name) ((decl).before_func) ((decl).kind) ((((decl).params).attach.map (fun ⟨p, _⟩ => (LeanParam.mk ((p).name) ((lower_type_spec ((p).ty))))))) ((lower_type_spec ((decl).ret_ty))) ((decl).body) ((((decl).rules).attach.map (fun ⟨rule, _⟩ => (lower_logic_rule_spec (rule))))) ((decl).doc))

/-- Lower an entire pure total `PyModule` into a `LeanModule`. -/
def transpile_module_spec (m : PyModule) : LeanModule :=
  (LeanModule.mk ((m).name) ((((m).funcs).attach.map (fun ⟨f, _⟩ => (transpile_func_spec (f))))) ((((m).data).attach.map (fun ⟨decl, _⟩ => (lower_data_decl_spec (decl))))) ((((m).logic).attach.map (fun ⟨ld, _⟩ => (lower_logic_decl_spec (ld))))) ((m).doc))

end TranspilerCore
