import SpecCore

/-!
Self-hosted verified transpiler core (`PyIR -> LeanIR`) written inside the strict `pyspec` subset.

This module is simultaneously:
1. Executable Python used by the `py2lean` pipeline (`ast_lower -> transpiler_core -> lean_printer`),
2. Accepted by `pyspec.checker` (Stage 1 `ty` + Stage 2 AST single-ownership/soundness checker), and
3. Self-transpiled by `py2lean` into `lean/GeneratedSpecs/TranspilerCore.lean`, where Lean 4
   mechanically proves import-boundary soundness, floored-division soundness, and big-step
   semantic preservation directly on the generated Lean definitions.
-/

namespace GeneratedSpecs.TranspilerCore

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
  | OpFloorDiv
  | OpMod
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

inductive PyErrKind where
  | ErrIndex
  | ErrZeroDiv
  | ErrValue
  | ErrKey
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
  | PEGet (arr : PyExpr) (index : PyExpr)
  | PESlice (arr : PyExpr) (has_lo : Bool) (lo : PyExpr) (has_hi : Bool) (hi : PyExpr)
  | PELen (arr : PyExpr)
  | PEList (elems : Array (PyExpr))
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
  | PSSet (arr : String) (index : PyExpr) (val : PyExpr)
  | PSAppend (arr : String) (val : PyExpr)
  | PSIf (cond : PyExpr) (then_body : Array (PyStmt)) (else_body : Array (PyStmt))
  | PSForRange (var : String) (lo : PyExpr) (hi : PyExpr) (body : Array (PyStmt))
  | PSForElem (var : String) (items : PyExpr) (body : Array (PyStmt))
  | PSMatch (subject : PyExpr) (arms : Array ((PyPattern × Array (PyStmt))))
  | PSWhile (cond : PyExpr) (measure : PyExpr) (body : Array (PyStmt))
  | PSReturn (val : PyExpr)
  | PSRaise (err : PyErrKind)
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

/-- Single function in `PyIR`. -/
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
  | LTExcept (elem : LeanType)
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
  | LEPySlice (arr : LeanExpr) (has_lo : Bool) (lo : LeanExpr) (has_hi : Bool) (hi : LeanExpr)
  | LESizeInt (arr : LeanExpr)
  | LEArray (elems : Array (LeanExpr))
  | LECall (fn : String) (args : Array (LeanExpr))
  | LEApply (op : PurePrimitive) (args : Array (LeanExpr))
  | LEAscribe (value : LeanExpr) (ty : LeanType)
  deriving Repr, BEq

inductive LeanMonadicOp where
  | MOPyDiv (left : LeanExpr) (right : LeanExpr)
  | MOPyMod (left : LeanExpr) (right : LeanExpr)
  | MOPyGet (arr : LeanExpr) (index : LeanExpr)
  | MOPySet (arr : String) (index : LeanExpr) (val : LeanExpr)
  deriving Repr, BEq

inductive LeanStmt where
  | LSBind (target : String) (op : LeanMonadicOp)
  | LSAssign (name : String) (val : LeanExpr)
  | LSPush (arr : String) (val : LeanExpr)
  | LSIf (cond : LeanExpr) (then_body : Array (LeanStmt)) (else_body : Array (LeanStmt))
  | LSBool (target : String) (skip_value : Bool) (left : LeanExpr) (right_stmts : Array (LeanStmt)) (right : LeanExpr)
  | LSForRange (var : String) (lo : LeanExpr) (hi : LeanExpr) (body : Array (LeanStmt))
  | LSForElem (var : String) (items : LeanExpr) (body : Array (LeanStmt))
  | LSMatch (subject : LeanExpr) (arms : Array ((PyPattern × Array (LeanStmt))))
  | LSWhile (check_stmts : Array (LeanStmt)) (cond : LeanExpr) (measure_stmts : Array (LeanStmt)) (measure : LeanExpr) (body : Array (LeanStmt))
  | LSReturn (val : LeanExpr)
  | LSThrow (err : PyErrKind)
  deriving Repr, BEq

/-- Typed Lean function parameter. -/
structure LeanParam where
  name : String
  ty : LeanType
  deriving Repr, BEq

/-- Lowered Lean function definition. -/
structure LeanFunc where
  name : String
  params : Array (LeanParam)
  ret_ty : LeanType
  is_fallible : Bool
  body : Array (LeanStmt)
  variants : Array ((Array (LeanStmt) × LeanExpr))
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

/-- Lowered Lean 4 module. -/
structure LeanModule where
  name : String
  imports_pycompat : Bool
  funcs : Array (LeanFunc)
  data : Array (LeanDataDecl)
  logic : Array (LeanLogicDecl)
  doc : String
  deriving Repr, BEq

/-- True iff `op` can raise a Python exception (`//` or `%`). -/
def binop_is_fallible_spec (op : PyBinOp) : Bool := Id.run do
  match op with
  | PyBinOp.OpFloorDiv | PyBinOp.OpMod =>
    return true
  | _ =>
    return false

/-- True iff evaluating `e` can raise `PyError` (requires `Except PyError`). -/
def expr_is_fallible_spec (e : PyExpr) : Bool := Id.run do
  match e with
  | (PyExpr.PEInt (_)) | (PyExpr.PEBool (_)) | (PyExpr.PEStr (_)) | PyExpr.PENone | (PyExpr.PEVar (_)) =>
    return false
  | (PyExpr.PEBinOp (op) (left) (right)) =>
    return (((binop_is_fallible_spec (op)) || (expr_is_fallible_spec (left))) || (expr_is_fallible_spec (right)))
  | (PyExpr.PEUnOp (_) (operand)) =>
    return (expr_is_fallible_spec (operand))
  | (PyExpr.PECmp (_) (left) (right)) =>
    return ((expr_is_fallible_spec (left)) || (expr_is_fallible_spec (right)))
  | (PyExpr.PEGet (_) (_)) =>
    return true
  | (PyExpr.PESlice (arr) (has_lo) (lo) (has_hi) (hi)) =>
    let mut res := ((expr_is_fallible_spec (arr)) : Bool)
    if has_lo then
      res := (res || (expr_is_fallible_spec (lo)))
    if has_hi then
      res := (res || (expr_is_fallible_spec (hi)))
    return res
  | (PyExpr.PELen (arr)) =>
    return (expr_is_fallible_spec (arr))
  | (PyExpr.PEAscribe (value) (_)) =>
    return (expr_is_fallible_spec (value))
  | (PyExpr.PEList (elems)) | (PyExpr.PECall (_) (elems)) | (PyExpr.PEApply (_) (elems)) =>
    let mut found := (false : Bool)
    for elem in elems do
      if (expr_is_fallible_spec (elem)) then
        found := true
    return found

/-- True iff lowering `e` references any `PyCompat` helper (`pyDiv`/`pyMod`/`pyGet`/`pySlice`). -/
def expr_uses_pycompat_spec (e : PyExpr) : Bool := Id.run do
  match e with
  | (PyExpr.PEInt (_)) | (PyExpr.PEBool (_)) | (PyExpr.PEStr (_)) | PyExpr.PENone | (PyExpr.PEVar (_)) =>
    return false
  | (PyExpr.PEBinOp (op) (left) (right)) =>
    return (((binop_is_fallible_spec (op)) || (expr_uses_pycompat_spec (left))) || (expr_uses_pycompat_spec (right)))
  | (PyExpr.PEUnOp (_) (operand)) =>
    return (expr_uses_pycompat_spec (operand))
  | (PyExpr.PECmp (_) (left) (right)) =>
    return ((expr_uses_pycompat_spec (left)) || (expr_uses_pycompat_spec (right)))
  | (PyExpr.PEGet (_) (_)) =>
    return true
  | (PyExpr.PESlice (_) (_) (_) (_) (_)) =>
    return true
  | (PyExpr.PELen (arr)) =>
    return (expr_uses_pycompat_spec (arr))
  | (PyExpr.PEAscribe (value) (_)) =>
    return (expr_uses_pycompat_spec (value))
  | (PyExpr.PEList (elems)) | (PyExpr.PECall (_) (elems)) | (PyExpr.PEApply (_) (elems)) =>
    let mut found := (false : Bool)
    for elem in elems do
      if (expr_uses_pycompat_spec (elem)) then
        found := true
    return found

/-- True iff executing `s` can raise `PyError`. -/
def stmt_is_fallible_spec (s : PyStmt) : Bool := Id.run do
  match s with
  | (PyStmt.PSLet (_) (val)) =>
    return (expr_is_fallible_spec (val))
  | (PyStmt.PSSet (_) (_) (_)) =>
    return true
  | (PyStmt.PSAppend (_) (val)) =>
    return (expr_is_fallible_spec (val))
  | (PyStmt.PSIf (cond) (then_body) (else_body)) =>
    let mut res := ((expr_is_fallible_spec (cond)) : Bool)
    for ts in then_body do
      if (stmt_is_fallible_spec (ts)) then
        res := true
    for es in else_body do
      if (stmt_is_fallible_spec (es)) then
        res := true
    return res
  | (PyStmt.PSForRange (_) (lo) (hi) (body)) =>
    let mut res_loop := (((expr_is_fallible_spec (lo)) || (expr_is_fallible_spec (hi))) : Bool)
    for bs in body do
      if (stmt_is_fallible_spec (bs)) then
        res_loop := true
    return res_loop
  | (PyStmt.PSForElem (_) (items) (body)) =>
    let mut res_elems := ((expr_is_fallible_spec (items)) : Bool)
    for child in body do
      if (stmt_is_fallible_spec (child)) then
        res_elems := true
    return res_elems
  | (PyStmt.PSMatch (subject) (arms)) =>
    let mut res_match := ((expr_is_fallible_spec (subject)) : Bool)
    for arm in arms do
      let mut __pyspec_unpack_0 := arm
      let mut «_» := (__pyspec_unpack_0).1
      let mut body := (__pyspec_unpack_0).2
      for child in body do
        if (stmt_is_fallible_spec (child)) then
          res_match := true
    return res_match
  | (PyStmt.PSWhile (cond) (measure) (body)) =>
    let mut res_while := (((expr_is_fallible_spec (cond)) || (expr_is_fallible_spec (measure))) : Bool)
    for child in body do
      if (stmt_is_fallible_spec (child)) then
        res_while := true
    return res_while
  | (PyStmt.PSReturn (val)) =>
    return (expr_is_fallible_spec (val))
  | (PyStmt.PSRaise (_)) =>
    return true
termination_by sizeOf (s)
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf
       have pairSize : sizeOf arm.2 < sizeOf arms := by
         have h := Array.sizeOf_lt_of_mem (show arm ∈ arms from by assumption)
         cases arm
         simp +arith at *
         omega
       simp +zetaDelta at *
       grind only [→ Array.sizeOf_lt_of_mem])

/-- True iff lowering `s` requires `import PyCompat`. -/
def stmt_uses_pycompat_spec (s : PyStmt) : Bool := Id.run do
  match s with
  | (PyStmt.PSLet (_) (val)) =>
    return (expr_uses_pycompat_spec (val))
  | (PyStmt.PSSet (_) (_) (_)) =>
    return true
  | (PyStmt.PSAppend (_) (val)) =>
    return (expr_uses_pycompat_spec (val))
  | (PyStmt.PSIf (cond) (then_body) (else_body)) =>
    let mut res := ((expr_uses_pycompat_spec (cond)) : Bool)
    for ts in then_body do
      if (stmt_uses_pycompat_spec (ts)) then
        res := true
    for es in else_body do
      if (stmt_uses_pycompat_spec (es)) then
        res := true
    return res
  | (PyStmt.PSForRange (_) (lo) (hi) (body)) =>
    let mut res_loop := (((expr_uses_pycompat_spec (lo)) || (expr_uses_pycompat_spec (hi))) : Bool)
    for bs in body do
      if (stmt_uses_pycompat_spec (bs)) then
        res_loop := true
    return res_loop
  | (PyStmt.PSForElem (_) (items) (body)) =>
    let mut res_elems := ((expr_uses_pycompat_spec (items)) : Bool)
    for child in body do
      if (stmt_uses_pycompat_spec (child)) then
        res_elems := true
    return res_elems
  | (PyStmt.PSMatch (subject) (arms)) =>
    let mut res_match := ((expr_uses_pycompat_spec (subject)) : Bool)
    for arm in arms do
      let mut __pyspec_unpack_0 := arm
      let mut «_» := (__pyspec_unpack_0).1
      let mut body := (__pyspec_unpack_0).2
      for child in body do
        if (stmt_uses_pycompat_spec (child)) then
          res_match := true
    return res_match
  | (PyStmt.PSWhile (cond) (measure) (body)) =>
    let mut res_while := (((expr_uses_pycompat_spec (cond)) || (expr_uses_pycompat_spec (measure))) : Bool)
    for child in body do
      if (stmt_uses_pycompat_spec (child)) then
        res_while := true
    return res_while
  | (PyStmt.PSReturn (val)) =>
    return (expr_uses_pycompat_spec (val))
  | (PyStmt.PSRaise (_)) =>
    return true
termination_by sizeOf (s)
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf
       have pairSize : sizeOf arm.2 < sizeOf arms := by
         have h := Array.sizeOf_lt_of_mem (show arm ∈ arms from by assumption)
         cases arm
         simp +arith at *
         omega
       simp +zetaDelta at *
       grind only [→ Array.sizeOf_lt_of_mem])

/-- True iff any statement in `f` can raise `PyError`. -/
def func_is_fallible_spec (f : PyFunc) : Bool := Id.run do
  let mut res := (false : Bool)
  for measure in (f).variants do
    if (expr_is_fallible_spec (measure)) then
      res := true
  for s in (f).body do
    if (stmt_is_fallible_spec (s)) then
      res := true
  return res

/-- True iff lowering `f` requires `PyCompat`. -/
def func_uses_pycompat_spec (f : PyFunc) : Bool := Id.run do
  let mut res := (false : Bool)
  for measure in (f).variants do
    if (expr_uses_pycompat_spec (measure)) then
      res := true
  for s in (f).body do
    if (stmt_uses_pycompat_spec (s)) then
      res := true
  return res

def logic_uses_pycompat_spec (expr : LogicExpr) : Bool := Id.run do
  match expr with
  | (LogicExpr.LogicName (_)) | (LogicExpr.LogicInt (_)) | (LogicExpr.LogicBool (_) (_)) | (LogicExpr.LogicStr (_)) =>
    return false
  | (LogicExpr.LogicBind (_) (_) (_) (body)) | (LogicExpr.LogicArm (_) (body)) =>
    return (logic_uses_pycompat_spec (body))
  | (LogicExpr.LogicCall (_) (args)) =>
    for arg in args do
      if (logic_uses_pycompat_spec (arg)) then
        return true
    return false
  | (LogicExpr.LogicOp (kind) (args)) =>
    if ((kind) == ("slice")) then
      return true
    for arg in args do
      if (logic_uses_pycompat_spec (arg)) then
        return true
    return false
  | (LogicExpr.LogicMatch (subj) (arms)) =>
    if (logic_uses_pycompat_spec (subj)) then
      return true
    for arm in arms do
      if (logic_uses_pycompat_spec (arm)) then
        return true
    return false

def logic_decl_uses_pycompat_spec (decl : PyLogicDecl) : Bool := Id.run do
  let mut res := ((logic_uses_pycompat_spec ((decl).body)) : Bool)
  for rule in (decl).rules do
    res := (res || (logic_uses_pycompat_spec ((rule).conclusion)))
    for premise in (rule).premises do
      if (logic_uses_pycompat_spec (premise)) then
        res := true
  return res

/-- True iff any function in `m` requires `PyCompat`. -/
def module_uses_pycompat_spec (m : PyModule) : Bool := Id.run do
  let mut res := (false : Bool)
  for decl in (m).logic do
    if (logic_decl_uses_pycompat_spec (decl)) then
      res := true
  for f in (m).funcs do
    if (func_uses_pycompat_spec (f)) then
      res := true
  return res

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

/-- Deterministic temporary variable name `_t<idx>` for lifted monadic binds. -/
def tmp_name_spec (idx : Int) : String :=
  (("_t") ++ ((toString (idx))))

/-- Evaluate the right operand's binds only if the left operand requires it. -/
def lower_bool_binop_spec (op : PyBinOp) (skip_value : Bool) (next_tmp : Int) (left_stmts : Array (LeanStmt)) (left : LeanExpr) (right_stmts : Array (LeanStmt)) (right : LeanExpr) : (Int × (Array (LeanStmt) × LeanExpr)) := Id.run do
  if ((((right_stmts).size : Int)) == (0)) then
    return (next_tmp, left_stmts, (LeanExpr.LEBinOp (op) (left) (right)))
  let mut target := ((tmp_name_spec (next_tmp)) : String)
  let mut out := (#[] : Array (LeanStmt))
  out := ((out) ++ (left_stmts))
  out := out.push ((LeanStmt.LSBool (target) (skip_value) (left) (right_stmts) (right)))
  return ((next_tmp + 1), out, (LeanExpr.LEVar (target)))

/--
Lower `PyExpr` left-to-right into `(next_tmp', lifted_stmts, pure_lean_expr)`.

Every `OpFloorDiv`, `OpMod`, and `PEGet` is lifted into an `LSBind` executing
`pyDiv`, `pyMod`, or `pyGet` in strict left-to-right Python evaluation order.
-/
def lower_expr_spec (e : PyExpr) (next_tmp : Int) : (Int × (Array (LeanStmt) × LeanExpr)) := Id.run do
  match e with
  | (PyExpr.PEInt (v)) =>
    let mut empty0 := (#[] : Array (LeanStmt))
    return (next_tmp, empty0, (LeanExpr.LEInt (v)))
  | (PyExpr.PEBool (b)) =>
    let mut empty1 := (#[] : Array (LeanStmt))
    return (next_tmp, empty1, (LeanExpr.LEBool (b)))
  | (PyExpr.PEStr (s)) =>
    let mut empty2 := (#[] : Array (LeanStmt))
    return (next_tmp, empty2, (LeanExpr.LEStr (s)))
  | PyExpr.PENone =>
    let mut empty3 := (#[] : Array (LeanStmt))
    return (next_tmp, empty3, LeanExpr.LENone)
  | (PyExpr.PEVar (name)) =>
    let mut empty4 := (#[] : Array (LeanStmt))
    return (next_tmp, empty4, (LeanExpr.LEVar (name)))
  | (PyExpr.PEBinOp (op) (left) (right)) =>
    let mut __pyspec_unpack_0 := (lower_expr_spec (left) (next_tmp))
    let mut nt1 := (__pyspec_unpack_0).1
    let mut stmts1 := (__pyspec_unpack_0).2.1
    let mut l_expr := (__pyspec_unpack_0).2.2
    let mut __pyspec_unpack_1 := (lower_expr_spec (right) (nt1))
    let mut nt2 := (__pyspec_unpack_1).1
    let mut stmts2 := (__pyspec_unpack_1).2.1
    let mut r_expr := (__pyspec_unpack_1).2.2
    let mut stmts := (#[] : Array (LeanStmt))
    stmts := ((stmts) ++ (stmts1))
    match op with
    | PyBinOp.OpAnd =>
      return (lower_bool_binop_spec (op) (false) (nt2) (stmts1) (l_expr) (stmts2) (r_expr))
    | PyBinOp.OpOr =>
      return (lower_bool_binop_spec (op) (true) (nt2) (stmts1) (l_expr) (stmts2) (r_expr))
    | PyBinOp.OpFloorDiv =>
      stmts := ((stmts) ++ (stmts2))
      let mut tname := ((tmp_name_spec (nt2)) : String)
      stmts := stmts.push ((LeanStmt.LSBind (tname) ((LeanMonadicOp.MOPyDiv (l_expr) (r_expr)))))
      return ((nt2 + 1), stmts, (LeanExpr.LEVar (tname)))
    | PyBinOp.OpMod =>
      stmts := ((stmts) ++ (stmts2))
      let mut tname_m := ((tmp_name_spec (nt2)) : String)
      stmts := stmts.push ((LeanStmt.LSBind (tname_m) ((LeanMonadicOp.MOPyMod (l_expr) (r_expr)))))
      return ((nt2 + 1), stmts, (LeanExpr.LEVar (tname_m)))
    | _ =>
      stmts := ((stmts) ++ (stmts2))
      return (nt2, stmts, (LeanExpr.LEBinOp (op) (l_expr) (r_expr)))
  | (PyExpr.PEUnOp (op) (operand)) =>
    let mut __pyspec_unpack_2 := (lower_expr_spec (operand) (next_tmp))
    let mut nt1 := (__pyspec_unpack_2).1
    let mut stmts1 := (__pyspec_unpack_2).2.1
    let mut o_expr := (__pyspec_unpack_2).2.2
    return (nt1, stmts1, (LeanExpr.LEUnOp (op) (o_expr)))
  | (PyExpr.PECmp (op) (left) (right)) =>
    let mut __pyspec_unpack_3 := (lower_expr_spec (left) (next_tmp))
    let mut nt1 := (__pyspec_unpack_3).1
    let mut stmts1 := (__pyspec_unpack_3).2.1
    let mut l_expr := (__pyspec_unpack_3).2.2
    let mut __pyspec_unpack_4 := (lower_expr_spec (right) (nt1))
    let mut nt2 := (__pyspec_unpack_4).1
    let mut stmts2 := (__pyspec_unpack_4).2.1
    let mut r_expr := (__pyspec_unpack_4).2.2
    let mut stmts_c := (#[] : Array (LeanStmt))
    stmts_c := ((stmts_c) ++ (stmts1))
    stmts_c := ((stmts_c) ++ (stmts2))
    return (nt2, stmts_c, (LeanExpr.LECmp (op) (l_expr) (r_expr)))
  | (PyExpr.PEGet (arr) (index)) =>
    let mut __pyspec_unpack_5 := (lower_expr_spec (arr) (next_tmp))
    let mut nt1 := (__pyspec_unpack_5).1
    let mut stmts1 := (__pyspec_unpack_5).2.1
    let mut a_expr := (__pyspec_unpack_5).2.2
    let mut __pyspec_unpack_6 := (lower_expr_spec (index) (nt1))
    let mut nt2 := (__pyspec_unpack_6).1
    let mut stmts2 := (__pyspec_unpack_6).2.1
    let mut i_expr := (__pyspec_unpack_6).2.2
    let mut stmts_g := (#[] : Array (LeanStmt))
    stmts_g := ((stmts_g) ++ (stmts1))
    stmts_g := ((stmts_g) ++ (stmts2))
    let mut tname_g := ((tmp_name_spec (nt2)) : String)
    stmts_g := stmts_g.push ((LeanStmt.LSBind (tname_g) ((LeanMonadicOp.MOPyGet (a_expr) (i_expr)))))
    return ((nt2 + 1), stmts_g, (LeanExpr.LEVar (tname_g)))
  | (PyExpr.PESlice (arr) (has_lo) (lo) (has_hi) (hi)) =>
    let mut __pyspec_unpack_7 := (lower_expr_spec (arr) (next_tmp))
    let mut nt1 := (__pyspec_unpack_7).1
    let mut stmts1 := (__pyspec_unpack_7).2.1
    let mut a_expr := (__pyspec_unpack_7).2.2
    let mut cur_nt := (nt1 : Int)
    let mut stmts_s := (#[] : Array (LeanStmt))
    stmts_s := ((stmts_s) ++ (stmts1))
    let mut lo_expr := ((LeanExpr.LEInt (0)) : LeanExpr)
    if has_lo then
      let mut __pyspec_unpack_8 := (lower_expr_spec (lo) (cur_nt))
      let mut nt2 := (__pyspec_unpack_8).1
      let mut stmts2 := (__pyspec_unpack_8).2.1
      let mut lo_l := (__pyspec_unpack_8).2.2
      cur_nt := nt2
      stmts_s := ((stmts_s) ++ (stmts2))
      lo_expr := lo_l
    let mut hi_expr := ((LeanExpr.LEInt (0)) : LeanExpr)
    if has_hi then
      let mut __pyspec_unpack_9 := (lower_expr_spec (hi) (cur_nt))
      let mut nt3 := (__pyspec_unpack_9).1
      let mut stmts3 := (__pyspec_unpack_9).2.1
      let mut hi_l := (__pyspec_unpack_9).2.2
      cur_nt := nt3
      stmts_s := ((stmts_s) ++ (stmts3))
      hi_expr := hi_l
    return (cur_nt, stmts_s, (LeanExpr.LEPySlice (a_expr) (has_lo) (lo_expr) (has_hi) (hi_expr)))
  | (PyExpr.PELen (arr)) =>
    let mut __pyspec_unpack_10 := (lower_expr_spec (arr) (next_tmp))
    let mut nt1 := (__pyspec_unpack_10).1
    let mut stmts1 := (__pyspec_unpack_10).2.1
    let mut a_expr := (__pyspec_unpack_10).2.2
    return (nt1, stmts1, (LeanExpr.LESizeInt (a_expr)))
  | (PyExpr.PEList (elems)) =>
    let mut cur_nt_l := (next_tmp : Int)
    let mut stmts_l := (#[] : Array (LeanStmt))
    let mut out_elems := (#[] : Array (LeanExpr))
    for elem in elems do
      let mut __pyspec_unpack_11 := (lower_expr_spec (elem) (cur_nt_l))
      let mut nt_e := (__pyspec_unpack_11).1
      let mut st_e := (__pyspec_unpack_11).2.1
      let mut e_l := (__pyspec_unpack_11).2.2
      cur_nt_l := nt_e
      stmts_l := ((stmts_l) ++ (st_e))
      out_elems := out_elems.push (e_l)
    return (cur_nt_l, stmts_l, (LeanExpr.LEArray (out_elems)))
  | (PyExpr.PECall (fn) (args)) =>
    let mut cur_nt_k := (next_tmp : Int)
    let mut stmts_k := (#[] : Array (LeanStmt))
    let mut out_args := (#[] : Array (LeanExpr))
    for arg in args do
      let mut __pyspec_unpack_12 := (lower_expr_spec (arg) (cur_nt_k))
      let mut nt_a := (__pyspec_unpack_12).1
      let mut st_a := (__pyspec_unpack_12).2.1
      let mut a_l := (__pyspec_unpack_12).2.2
      cur_nt_k := nt_a
      stmts_k := ((stmts_k) ++ (st_a))
      out_args := out_args.push (a_l)
    return (cur_nt_k, stmts_k, (LeanExpr.LECall (fn) (out_args)))
  | (PyExpr.PEAscribe (value) (ty)) =>
    let mut __pyspec_unpack_13 := (lower_expr_spec (value) (next_tmp))
    let mut nt_t := (__pyspec_unpack_13).1
    let mut st_t := (__pyspec_unpack_13).2.1
    let mut v_l := (__pyspec_unpack_13).2.2
    return (nt_t, st_t, (LeanExpr.LEAscribe (v_l) ((lower_type_spec (ty)))))
  | (PyExpr.PEApply (op) (args)) =>
    let mut cur_nt_p := (next_tmp : Int)
    let mut stmts_p := (#[] : Array (LeanStmt))
    let mut out_args_p := (#[] : Array (LeanExpr))
    for arg in args do
      let mut __pyspec_unpack_14 := (lower_expr_spec (arg) (cur_nt_p))
      let mut nt_a := (__pyspec_unpack_14).1
      let mut st_a := (__pyspec_unpack_14).2.1
      let mut a_l := (__pyspec_unpack_14).2.2
      cur_nt_p := nt_a
      stmts_p := ((stmts_p) ++ (st_a))
      out_args_p := out_args_p.push (a_l)
    return (cur_nt_p, stmts_p, (LeanExpr.LEApply (op) (out_args_p)))

/-- Lower a single `PyStmt` into a sequence of `LeanStmt`s. -/
def lower_stmt_spec (s : PyStmt) (next_tmp : Int) : (Int × Array (LeanStmt)) := Id.run do
  match s with
  | (PyStmt.PSLet (name) (val)) =>
    let mut __pyspec_unpack_0 := (lower_expr_spec (val) (next_tmp))
    let mut nt1 := (__pyspec_unpack_0).1
    let mut stmts1 := (__pyspec_unpack_0).2.1
    let mut v_expr := (__pyspec_unpack_0).2.2
    let mut out := (#[] : Array (LeanStmt))
    out := ((out) ++ (stmts1))
    out := out.push ((LeanStmt.LSAssign (name) (v_expr)))
    return (nt1, out)
  | (PyStmt.PSSet (arr) (index) (val)) =>
    let mut __pyspec_unpack_1 := (lower_expr_spec (val) (next_tmp))
    let mut nt1 := (__pyspec_unpack_1).1
    let mut stmts1 := (__pyspec_unpack_1).2.1
    let mut v_expr := (__pyspec_unpack_1).2.2
    let mut __pyspec_unpack_2 := (lower_expr_spec (index) (nt1))
    let mut nt2 := (__pyspec_unpack_2).1
    let mut stmts2 := (__pyspec_unpack_2).2.1
    let mut i_expr := (__pyspec_unpack_2).2.2
    let mut out_s := (#[] : Array (LeanStmt))
    out_s := ((out_s) ++ (stmts1))
    out_s := ((out_s) ++ (stmts2))
    out_s := out_s.push ((LeanStmt.LSBind (arr) ((LeanMonadicOp.MOPySet (arr) (i_expr) (v_expr)))))
    return (nt2, out_s)
  | (PyStmt.PSAppend (arr) (val)) =>
    let mut __pyspec_unpack_3 := (lower_expr_spec (val) (next_tmp))
    let mut nt1 := (__pyspec_unpack_3).1
    let mut stmts1 := (__pyspec_unpack_3).2.1
    let mut v_expr := (__pyspec_unpack_3).2.2
    let mut out_a := (#[] : Array (LeanStmt))
    out_a := ((out_a) ++ (stmts1))
    out_a := out_a.push ((LeanStmt.LSPush (arr) (v_expr)))
    return (nt1, out_a)
  | (PyStmt.PSIf (cond) (then_body) (else_body)) =>
    let mut __pyspec_unpack_4 := (lower_expr_spec (cond) (next_tmp))
    let mut nt1 := (__pyspec_unpack_4).1
    let mut stmts1 := (__pyspec_unpack_4).2.1
    let mut c_expr := (__pyspec_unpack_4).2.2
    let mut cur_nt_t := (nt1 : Int)
    let mut then_l := (#[] : Array (LeanStmt))
    for ts in then_body do
      let mut __pyspec_unpack_5 := (lower_stmt_spec (ts) (cur_nt_t))
      let mut nt_t := (__pyspec_unpack_5).1
      let mut st_t := (__pyspec_unpack_5).2
      cur_nt_t := nt_t
      then_l := ((then_l) ++ (st_t))
    let mut cur_nt_e := (cur_nt_t : Int)
    let mut else_l := (#[] : Array (LeanStmt))
    for es in else_body do
      let mut __pyspec_unpack_6 := (lower_stmt_spec (es) (cur_nt_e))
      let mut nt_e := (__pyspec_unpack_6).1
      let mut st_e := (__pyspec_unpack_6).2
      cur_nt_e := nt_e
      else_l := ((else_l) ++ (st_e))
    let mut out_i := (#[] : Array (LeanStmt))
    out_i := ((out_i) ++ (stmts1))
    out_i := out_i.push ((LeanStmt.LSIf (c_expr) (then_l) (else_l)))
    return (cur_nt_e, out_i)
  | (PyStmt.PSForRange (var) (lo) (hi) (body)) =>
    let mut __pyspec_unpack_7 := (lower_expr_spec (lo) (next_tmp))
    let mut nt1 := (__pyspec_unpack_7).1
    let mut stmts1 := (__pyspec_unpack_7).2.1
    let mut lo_expr := (__pyspec_unpack_7).2.2
    let mut __pyspec_unpack_8 := (lower_expr_spec (hi) (nt1))
    let mut nt2 := (__pyspec_unpack_8).1
    let mut stmts2 := (__pyspec_unpack_8).2.1
    let mut hi_expr := (__pyspec_unpack_8).2.2
    let mut cur_nt_b := (nt2 : Int)
    let mut body_l := (#[] : Array (LeanStmt))
    for bs in body do
      let mut __pyspec_unpack_9 := (lower_stmt_spec (bs) (cur_nt_b))
      let mut nt_b := (__pyspec_unpack_9).1
      let mut st_b := (__pyspec_unpack_9).2
      cur_nt_b := nt_b
      body_l := ((body_l) ++ (st_b))
    let mut out_f := (#[] : Array (LeanStmt))
    out_f := ((out_f) ++ (stmts1))
    out_f := ((out_f) ++ (stmts2))
    out_f := out_f.push ((LeanStmt.LSForRange (var) (lo_expr) (hi_expr) (body_l)))
    return (cur_nt_b, out_f)
  | (PyStmt.PSForElem (var) (items) (body)) =>
    let mut __pyspec_unpack_10 := (lower_expr_spec (items) (next_tmp))
    let mut cur_nt_elems := (__pyspec_unpack_10).1
    let mut st_elems := (__pyspec_unpack_10).2.1
    let mut items_l := (__pyspec_unpack_10).2.2
    let mut body_elems := (#[] : Array (LeanStmt))
    for bs in body do
      let mut __pyspec_unpack_11 := (lower_stmt_spec (bs) (cur_nt_elems))
      let mut nt_b := (__pyspec_unpack_11).1
      let mut st_b := (__pyspec_unpack_11).2
      cur_nt_elems := nt_b
      body_elems := ((body_elems) ++ (st_b))
    let mut out_elems := (#[] : Array (LeanStmt))
    out_elems := ((out_elems) ++ (st_elems))
    out_elems := out_elems.push ((LeanStmt.LSForElem (var) (items_l) (body_elems)))
    return (cur_nt_elems, out_elems)
  | (PyStmt.PSMatch (subject) (arms)) =>
    let mut __pyspec_unpack_12 := (lower_expr_spec (subject) (next_tmp))
    let mut cur_nt_match := (__pyspec_unpack_12).1
    let mut st_match := (__pyspec_unpack_12).2.1
    let mut subject_l := (__pyspec_unpack_12).2.2
    let mut arms_l := (#[] : Array ((PyPattern × Array (LeanStmt))))
    for arm in arms do
      let mut __pyspec_unpack_13 := arm
      let mut pat := (__pyspec_unpack_13).1
      let mut body := (__pyspec_unpack_13).2
      let mut body_arm := (#[] : Array (LeanStmt))
      for bs in body do
        let mut __pyspec_unpack_14 := (lower_stmt_spec (bs) (cur_nt_match))
        let mut nt_b := (__pyspec_unpack_14).1
        let mut st_b := (__pyspec_unpack_14).2
        cur_nt_match := nt_b
        body_arm := ((body_arm) ++ (st_b))
      arms_l := arms_l.push ((pat, body_arm))
    let mut out_match := (#[] : Array (LeanStmt))
    out_match := ((out_match) ++ (st_match))
    out_match := out_match.push ((LeanStmt.LSMatch (subject_l) (arms_l)))
    return (cur_nt_match, out_match)
  | (PyStmt.PSWhile (cond) (measure) (body)) =>
    let mut __pyspec_unpack_15 := (lower_expr_spec (cond) (next_tmp))
    let mut nt_cond := (__pyspec_unpack_15).1
    let mut check_stmts := (__pyspec_unpack_15).2.1
    let mut cond_l := (__pyspec_unpack_15).2.2
    let mut __pyspec_unpack_16 := (lower_expr_spec (measure) (nt_cond))
    let mut cur_nt_while := (__pyspec_unpack_16).1
    let mut measure_stmts := (__pyspec_unpack_16).2.1
    let mut measure_l := (__pyspec_unpack_16).2.2
    let mut body_while := (#[] : Array (LeanStmt))
    for bs in body do
      let mut __pyspec_unpack_17 := (lower_stmt_spec (bs) (cur_nt_while))
      let mut nt_b := (__pyspec_unpack_17).1
      let mut st_b := (__pyspec_unpack_17).2
      cur_nt_while := nt_b
      body_while := ((body_while) ++ (st_b))
    let mut out_while := (#[(LeanStmt.LSWhile (check_stmts) (cond_l) (measure_stmts) (measure_l) (body_while))] : Array (LeanStmt))
    return (cur_nt_while, out_while)
  | (PyStmt.PSReturn (val)) =>
    let mut __pyspec_unpack_18 := (lower_expr_spec (val) (next_tmp))
    let mut nt1 := (__pyspec_unpack_18).1
    let mut stmts1 := (__pyspec_unpack_18).2.1
    let mut v_expr := (__pyspec_unpack_18).2.2
    let mut out_r := (#[] : Array (LeanStmt))
    out_r := ((out_r) ++ (stmts1))
    out_r := out_r.push ((LeanStmt.LSReturn (v_expr)))
    return (nt1, out_r)
  | (PyStmt.PSRaise (err)) =>
    let mut out_e := (#[(LeanStmt.LSThrow (err))] : Array (LeanStmt))
    return (next_tmp, out_e)
termination_by sizeOf (s)
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf
       have pairSize : sizeOf arm.2 < sizeOf arms := by
         have h := Array.sizeOf_lt_of_mem (show arm ∈ arms from by assumption)
         cases arm
         simp +arith at *
         omega
       simp +zetaDelta at *
       grind only [→ Array.sizeOf_lt_of_mem])

/-- Lower a statement block sequentially. -/
def lower_stmts_spec (stmts : Array (PyStmt)) (next_tmp : Int) : (Int × Array (LeanStmt)) := Id.run do
  let mut cur_nt := (next_tmp : Int)
  let mut out := (#[] : Array (LeanStmt))
  for s in stmts do
    let mut __pyspec_unpack_0 := (lower_stmt_spec (s) (cur_nt))
    let mut nt1 := (__pyspec_unpack_0).1
    let mut st1 := (__pyspec_unpack_0).2
    cur_nt := nt1
    out := ((out) ++ (st1))
  return (cur_nt, out)

/-- Lower a `PyFunc` into a `LeanFunc`, wrapping return type in `Except PyError` iff fallible. -/
def transpile_func_spec (f : PyFunc) : LeanFunc := Id.run do
  let mut fallible := ((func_is_fallible_spec (f)) : Bool)
  let mut l_params := (#[] : Array (LeanParam))
  for p in (f).params do
    l_params := l_params.push ((LeanParam.mk ((p).name) ((lower_type_spec ((p).ty)))))
  let mut base_ret := ((lower_type_spec ((f).ret_ty)) : LeanType)
  let mut ret_ty := (base_ret : LeanType)
  if fallible then
    ret_ty := (LeanType.LTExcept (base_ret))
  let mut __pyspec_unpack_0 := (lower_stmts_spec ((f).body) (0))
  let mut _body_tmp := (__pyspec_unpack_0).1
  let mut body_l := (__pyspec_unpack_0).2
  let mut variants_l := (#[] : Array ((Array (LeanStmt) × LeanExpr)))
  for measure in (f).variants do
    let mut __pyspec_unpack_1 := (lower_expr_spec (measure) (0))
    let mut _measure_tmp := (__pyspec_unpack_1).1
    let mut measure_stmts := (__pyspec_unpack_1).2.1
    let mut measure_l := (__pyspec_unpack_1).2.2
    variants_l := variants_l.push ((measure_stmts, measure_l))
  return (LeanFunc.mk ((f).name) (l_params) (ret_ty) (fallible) (body_l) (variants_l) ((f).emitted_name) ((f).doc))

def lower_data_decl_spec (data : PyDataDecl) : LeanDataDecl := Id.run do
  let mut constructors := (#[] : Array (LeanCtorDecl))
  for c in (data).constructors do
    let mut fields := (#[] : Array (LeanParam))
    for p in (c).fields do
      fields := fields.push ((LeanParam.mk ((p).name) ((lower_type_spec ((p).ty)))))
    constructors := constructors.push ((LeanCtorDecl.mk ((c).name) (fields)))
  return (LeanDataDecl.mk ((data).name) ((data).is_sum) ((data).derives_decidable_eq) (constructors) ((data).doc))

def lower_logic_rule_spec (rule : PyLogicRule) : LeanLogicRule := Id.run do
  let mut params := (#[] : Array (LeanParam))
  for p in (rule).params do
    params := params.push ((LeanParam.mk ((p).name) ((lower_type_spec ((p).ty)))))
  return (LeanLogicRule.mk ((rule).name) (params) ((rule).premises) ((rule).conclusion))

def lower_logic_decl_spec (decl : PyLogicDecl) : LeanLogicDecl := Id.run do
  let mut params := (#[] : Array (LeanParam))
  for p in (decl).params do
    params := params.push ((LeanParam.mk ((p).name) ((lower_type_spec ((p).ty)))))
  let mut rules := (#[] : Array (LeanLogicRule))
  for rule in (decl).rules do
    rules := rules.push ((lower_logic_rule_spec (rule)))
  return (LeanLogicDecl.mk ((decl).name) ((decl).before_func) ((decl).kind) (params) ((lower_type_spec ((decl).ret_ty))) ((decl).body) (rules) ((decl).doc))

/-- Lower an entire `PyModule` into a `LeanModule` with exact `PyCompat` import tracking. -/
def transpile_module_spec (m : PyModule) : LeanModule := Id.run do
  let mut uses_pc := ((module_uses_pycompat_spec (m)) : Bool)
  let mut l_funcs := (#[] : Array (LeanFunc))
  for f in (m).funcs do
    l_funcs := l_funcs.push ((transpile_func_spec (f)))
  let mut l_data := (#[] : Array (LeanDataDecl))
  for decl in (m).data do
    l_data := l_data.push ((lower_data_decl_spec (decl)))
  let mut l_logic := (#[] : Array (LeanLogicDecl))
  for ld in (m).logic do
    l_logic := l_logic.push ((lower_logic_decl_spec (ld)))
  return (LeanModule.mk ((m).name) (uses_pc) (l_funcs) (l_data) (l_logic) ((m).doc))

end GeneratedSpecs.TranspilerCore
