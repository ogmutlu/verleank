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
  deriving Repr, BEq

inductive PyStmt where
  | PSLet (name : String) (val : PyExpr)
  | PSSet (arr : String) (index : PyExpr) (val : PyExpr)
  | PSAppend (arr : String) (val : PyExpr)
  | PSIf (cond : PyExpr) (then_body : Array (PyStmt)) (else_body : Array (PyStmt))
  | PSForRange (var : String) (lo : PyExpr) (hi : PyExpr) (body : Array (PyStmt))
  | PSReturn (val : PyExpr)
  | PSRaise (err : PyErrKind)
  deriving Repr, BEq

/-- Typed function parameter. -/
structure PyParam where
  name : String
  ty : PyType
  deriving Repr, BEq

/-- Single function in `PyIR`. -/
structure PyFunc where
  name : String
  params : Array (PyParam)
  ret_ty : PyType
  body : Array (PyStmt)
  deriving Repr, BEq

/-- Top-level `PyIR` module. -/
structure PyModule where
  name : String
  funcs : Array (PyFunc)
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
  | LSForRange (var : String) (lo : LeanExpr) (hi : LeanExpr) (body : Array (LeanStmt))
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
  deriving Repr, BEq

/-- Lowered Lean 4 module. -/
structure LeanModule where
  name : String
  imports_pycompat : Bool
  funcs : Array (LeanFunc)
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
  | PyExpr.PEInt _ | PyExpr.PEBool _ | PyExpr.PEStr _ | PyExpr.PENone | PyExpr.PEVar _ =>
    return false
  | PyExpr.PEBinOp op left right =>
    return (((binop_is_fallible_spec (op))) || ((expr_is_fallible_spec (left))) || ((expr_is_fallible_spec (right))))
  | PyExpr.PEUnOp _ operand =>
    return (expr_is_fallible_spec (operand))
  | PyExpr.PECmp _ left right =>
    return (((expr_is_fallible_spec (left))) || ((expr_is_fallible_spec (right))))
  | PyExpr.PEGet _ _ =>
    return true
  | PyExpr.PESlice arr has_lo lo has_hi hi =>
    let mut res : Bool := (expr_is_fallible_spec (arr))
    if has_lo then
      res := ((res) || ((expr_is_fallible_spec (lo))))
    if has_hi then
      res := ((res) || ((expr_is_fallible_spec (hi))))
    return res
  | PyExpr.PELen arr =>
    return (expr_is_fallible_spec (arr))
  | PyExpr.PEList elems =>
    let mut found : Bool := false
    for elem in elems do
      if (expr_is_fallible_spec (elem)) then
        found := true
    return found
  | PyExpr.PECall _ args =>
    let mut found_arg : Bool := false
    for arg in args do
      if (expr_is_fallible_spec (arg)) then
        found_arg := true
    return found_arg

/-- True iff lowering `e` references any `PyCompat` helper (`pyDiv`/`pyMod`/`pyGet`/`pySlice`). -/
def expr_uses_pycompat_spec (e : PyExpr) : Bool := Id.run do
  match e with
  | PyExpr.PEInt _ | PyExpr.PEBool _ | PyExpr.PEStr _ | PyExpr.PENone | PyExpr.PEVar _ =>
    return false
  | PyExpr.PEBinOp op left right =>
    return (((binop_is_fallible_spec (op))) || ((expr_uses_pycompat_spec (left))) || ((expr_uses_pycompat_spec (right))))
  | PyExpr.PEUnOp _ operand =>
    return (expr_uses_pycompat_spec (operand))
  | PyExpr.PECmp _ left right =>
    return (((expr_uses_pycompat_spec (left))) || ((expr_uses_pycompat_spec (right))))
  | PyExpr.PEGet _ _ =>
    return true
  | PyExpr.PESlice _ _ _ _ _ =>
    return true
  | PyExpr.PELen arr =>
    return (expr_uses_pycompat_spec (arr))
  | PyExpr.PEList elems =>
    let mut found : Bool := false
    for elem in elems do
      if (expr_uses_pycompat_spec (elem)) then
        found := true
    return found
  | PyExpr.PECall _ args =>
    let mut found_arg : Bool := false
    for arg in args do
      if (expr_uses_pycompat_spec (arg)) then
        found_arg := true
    return found_arg

/-- True iff executing `s` can raise `PyError`. -/
def stmt_is_fallible_spec (s : PyStmt) : Bool := Id.run do
  match s with
  | PyStmt.PSLet _ val =>
    return (expr_is_fallible_spec (val))
  | PyStmt.PSSet _ _ _ =>
    return true
  | PyStmt.PSAppend _ val =>
    return (expr_is_fallible_spec (val))
  | PyStmt.PSIf cond then_body else_body =>
    let mut res : Bool := (expr_is_fallible_spec (cond))
    for ts in then_body do
      if (stmt_is_fallible_spec (ts)) then
        res := true
    for es in else_body do
      if (stmt_is_fallible_spec (es)) then
        res := true
    return res
  | PyStmt.PSForRange _ lo hi body =>
    let mut res_loop : Bool := (((expr_is_fallible_spec (lo))) || ((expr_is_fallible_spec (hi))))
    for bs in body do
      if (stmt_is_fallible_spec (bs)) then
        res_loop := true
    return res_loop
  | PyStmt.PSReturn val =>
    return (expr_is_fallible_spec (val))
  | PyStmt.PSRaise _ =>
    return true

/-- True iff lowering `s` requires `import PyCompat`. -/
def stmt_uses_pycompat_spec (s : PyStmt) : Bool := Id.run do
  match s with
  | PyStmt.PSLet _ val =>
    return (expr_uses_pycompat_spec (val))
  | PyStmt.PSSet _ _ _ =>
    return true
  | PyStmt.PSAppend _ val =>
    return (expr_uses_pycompat_spec (val))
  | PyStmt.PSIf cond then_body else_body =>
    let mut res : Bool := (expr_uses_pycompat_spec (cond))
    for ts in then_body do
      if (stmt_uses_pycompat_spec (ts)) then
        res := true
    for es in else_body do
      if (stmt_uses_pycompat_spec (es)) then
        res := true
    return res
  | PyStmt.PSForRange _ lo hi body =>
    let mut res_loop : Bool := (((expr_uses_pycompat_spec (lo))) || ((expr_uses_pycompat_spec (hi))))
    for bs in body do
      if (stmt_uses_pycompat_spec (bs)) then
        res_loop := true
    return res_loop
  | PyStmt.PSReturn val =>
    return (expr_uses_pycompat_spec (val))
  | PyStmt.PSRaise _ =>
    return true

/-- True iff any statement in `f` can raise `PyError`. -/
def func_is_fallible_spec (f : PyFunc) : Bool := Id.run do
  let mut res : Bool := false
  for s in f.body do
    if (stmt_is_fallible_spec (s)) then
      res := true
  return res

/-- True iff lowering `f` requires `PyCompat`. -/
def func_uses_pycompat_spec (f : PyFunc) : Bool := Id.run do
  let mut res : Bool := false
  for s in f.body do
    if (stmt_uses_pycompat_spec (s)) then
      res := true
  return res

/-- True iff any function in `m` requires `PyCompat`. -/
def module_uses_pycompat_spec (m : PyModule) : Bool := Id.run do
  let mut res : Bool := false
  for f in m.funcs do
    if (func_uses_pycompat_spec (f)) then
      res := true
  return res

/-- Translate a `PyType` into its `LeanType` representation. -/
def lower_type_spec (t : PyType) : LeanType := Id.run do
  match t with
  | PyType.PTInt =>
    return LeanType.LTInt
  | PyType.PTBool =>
    return LeanType.LTBool
  | PyType.PTStr =>
    return LeanType.LTStr
  | PyType.PTUnit =>
    return LeanType.LTUnit
  | PyType.PTList elem =>
    return (LeanType.LTArray ((lower_type_spec (elem))))
  | PyType.PTOption elem =>
    return (LeanType.LTOption ((lower_type_spec (elem))))
  | PyType.PTNamed name =>
    return (LeanType.LTNamed (name))

/-- Deterministic temporary variable name `_t<idx>` for lifted monadic binds. -/
def tmp_name_spec (idx : Int) : String :=
  ("_t" ++ (toString (idx)))

/--
Lower `PyExpr` left-to-right into `(next_tmp', lifted_stmts, pure_lean_expr)`.

Every `OpFloorDiv`, `OpMod`, and `PEGet` is lifted into an `LSBind` executing
`pyDiv`, `pyMod`, or `pyGet` in strict left-to-right Python evaluation order.
-/
def lower_expr_spec (e : PyExpr) (next_tmp : Int) : (Int × Array (LeanStmt) × LeanExpr) := Id.run do
  match e with
  | PyExpr.PEInt v =>
    let mut empty0 : Array (LeanStmt) := #[]
    return (next_tmp, empty0, (LeanExpr.LEInt (v)))
  | PyExpr.PEBool b =>
    let mut empty1 : Array (LeanStmt) := #[]
    return (next_tmp, empty1, (LeanExpr.LEBool (b)))
  | PyExpr.PEStr s =>
    let mut empty2 : Array (LeanStmt) := #[]
    return (next_tmp, empty2, (LeanExpr.LEStr (s)))
  | PyExpr.PENone =>
    let mut empty3 : Array (LeanStmt) := #[]
    return (next_tmp, empty3, LeanExpr.LENone)
  | PyExpr.PEVar name =>
    let mut empty4 : Array (LeanStmt) := #[]
    return (next_tmp, empty4, (LeanExpr.LEVar (name)))
  | PyExpr.PEBinOp op left right =>
    let _t0 := (lower_expr_spec (left) (next_tmp))
    let mut nt1 := _t0.1
    let mut stmts1 := _t0.2.1
    let mut l_expr := _t0.2.2
    let _t1 := (lower_expr_spec (right) (nt1))
    let mut nt2 := _t1.1
    let mut stmts2 := _t1.2.1
    let mut r_expr := _t1.2.2
    let mut stmts : Array (LeanStmt) := #[]
    stmts := stmts ++ (stmts1)
    stmts := stmts ++ (stmts2)
    match op with
    | PyBinOp.OpFloorDiv =>
      let mut tname : String := (tmp_name_spec (nt2))
      stmts := stmts.push ((LeanStmt.LSBind (tname) ((LeanMonadicOp.MOPyDiv (l_expr) (r_expr)))))
      return ((nt2 + 1), stmts, (LeanExpr.LEVar (tname)))
    | PyBinOp.OpMod =>
      let mut tname_m : String := (tmp_name_spec (nt2))
      stmts := stmts.push ((LeanStmt.LSBind (tname_m) ((LeanMonadicOp.MOPyMod (l_expr) (r_expr)))))
      return ((nt2 + 1), stmts, (LeanExpr.LEVar (tname_m)))
    | _ =>
      return (nt2, stmts, (LeanExpr.LEBinOp (op) (l_expr) (r_expr)))
  | PyExpr.PEUnOp op operand =>
    let _t2 := (lower_expr_spec (operand) (next_tmp))
    let mut nt1 := _t2.1
    let mut stmts1 := _t2.2.1
    let mut o_expr := _t2.2.2
    return (nt1, stmts1, (LeanExpr.LEUnOp (op) (o_expr)))
  | PyExpr.PECmp op left right =>
    let _t3 := (lower_expr_spec (left) (next_tmp))
    let mut nt1 := _t3.1
    let mut stmts1 := _t3.2.1
    let mut l_expr := _t3.2.2
    let _t4 := (lower_expr_spec (right) (nt1))
    let mut nt2 := _t4.1
    let mut stmts2 := _t4.2.1
    let mut r_expr := _t4.2.2
    let mut stmts_c : Array (LeanStmt) := #[]
    stmts_c := stmts_c ++ (stmts1)
    stmts_c := stmts_c ++ (stmts2)
    return (nt2, stmts_c, (LeanExpr.LECmp (op) (l_expr) (r_expr)))
  | PyExpr.PEGet arr index =>
    let _t5 := (lower_expr_spec (arr) (next_tmp))
    let mut nt1 := _t5.1
    let mut stmts1 := _t5.2.1
    let mut a_expr := _t5.2.2
    let _t6 := (lower_expr_spec (index) (nt1))
    let mut nt2 := _t6.1
    let mut stmts2 := _t6.2.1
    let mut i_expr := _t6.2.2
    let mut stmts_g : Array (LeanStmt) := #[]
    stmts_g := stmts_g ++ (stmts1)
    stmts_g := stmts_g ++ (stmts2)
    let mut tname_g : String := (tmp_name_spec (nt2))
    stmts_g := stmts_g.push ((LeanStmt.LSBind (tname_g) ((LeanMonadicOp.MOPyGet (a_expr) (i_expr)))))
    return ((nt2 + 1), stmts_g, (LeanExpr.LEVar (tname_g)))
  | PyExpr.PESlice arr has_lo lo has_hi hi =>
    let _t7 := (lower_expr_spec (arr) (next_tmp))
    let mut nt1 := _t7.1
    let mut stmts1 := _t7.2.1
    let mut a_expr := _t7.2.2
    let mut cur_nt : Int := nt1
    let mut stmts_s : Array (LeanStmt) := #[]
    stmts_s := stmts_s ++ (stmts1)
    let mut lo_expr : LeanExpr := (LeanExpr.LEInt (0))
    if has_lo then
      let _t8 := (lower_expr_spec (lo) (cur_nt))
      let mut nt2 := _t8.1
      let mut stmts2 := _t8.2.1
      let mut lo_l := _t8.2.2
      cur_nt := nt2
      stmts_s := stmts_s ++ (stmts2)
      lo_expr := lo_l
    let mut hi_expr : LeanExpr := (LeanExpr.LEInt (0))
    if has_hi then
      let _t9 := (lower_expr_spec (hi) (cur_nt))
      let mut nt3 := _t9.1
      let mut stmts3 := _t9.2.1
      let mut hi_l := _t9.2.2
      cur_nt := nt3
      stmts_s := stmts_s ++ (stmts3)
      hi_expr := hi_l
    return (cur_nt, stmts_s, (LeanExpr.LEPySlice (a_expr) (has_lo) (lo_expr) (has_hi) (hi_expr)))
  | PyExpr.PELen arr =>
    let _t10 := (lower_expr_spec (arr) (next_tmp))
    let mut nt1 := _t10.1
    let mut stmts1 := _t10.2.1
    let mut a_expr := _t10.2.2
    return (nt1, stmts1, (LeanExpr.LESizeInt (a_expr)))
  | PyExpr.PEList elems =>
    let mut cur_nt_l : Int := next_tmp
    let mut stmts_l : Array (LeanStmt) := #[]
    let mut out_elems : Array (LeanExpr) := #[]
    for elem in elems do
      let _t11 := (lower_expr_spec (elem) (cur_nt_l))
      let mut nt_e := _t11.1
      let mut st_e := _t11.2.1
      let mut e_l := _t11.2.2
      cur_nt_l := nt_e
      stmts_l := stmts_l ++ (st_e)
      out_elems := out_elems.push (e_l)
    return (cur_nt_l, stmts_l, (LeanExpr.LEArray (out_elems)))
  | PyExpr.PECall fn args =>
    let mut cur_nt_k : Int := next_tmp
    let mut stmts_k : Array (LeanStmt) := #[]
    let mut out_args : Array (LeanExpr) := #[]
    for arg in args do
      let _t12 := (lower_expr_spec (arg) (cur_nt_k))
      let mut nt_a := _t12.1
      let mut st_a := _t12.2.1
      let mut a_l := _t12.2.2
      cur_nt_k := nt_a
      stmts_k := stmts_k ++ (st_a)
      out_args := out_args.push (a_l)
    return (cur_nt_k, stmts_k, (LeanExpr.LECall (fn) (out_args)))

/-- Lower a single `PyStmt` into a sequence of `LeanStmt`s. -/
def lower_stmt_spec (s : PyStmt) (next_tmp : Int) : (Int × Array (LeanStmt)) := Id.run do
  match s with
  | PyStmt.PSLet name val =>
    let _t0 := (lower_expr_spec (val) (next_tmp))
    let mut nt1 := _t0.1
    let mut stmts1 := _t0.2.1
    let mut v_expr := _t0.2.2
    let mut out : Array (LeanStmt) := #[]
    out := out ++ (stmts1)
    out := out.push ((LeanStmt.LSAssign (name) (v_expr)))
    return (nt1, out)
  | PyStmt.PSSet arr index val =>
    let _t1 := (lower_expr_spec (index) (next_tmp))
    let mut nt1 := _t1.1
    let mut stmts1 := _t1.2.1
    let mut i_expr := _t1.2.2
    let _t2 := (lower_expr_spec (val) (nt1))
    let mut nt2 := _t2.1
    let mut stmts2 := _t2.2.1
    let mut v_expr := _t2.2.2
    let mut out_s : Array (LeanStmt) := #[]
    out_s := out_s ++ (stmts1)
    out_s := out_s ++ (stmts2)
    out_s := out_s.push ((LeanStmt.LSBind (arr) ((LeanMonadicOp.MOPySet (arr) (i_expr) (v_expr)))))
    return (nt2, out_s)
  | PyStmt.PSAppend arr val =>
    let _t3 := (lower_expr_spec (val) (next_tmp))
    let mut nt1 := _t3.1
    let mut stmts1 := _t3.2.1
    let mut v_expr := _t3.2.2
    let mut out_a : Array (LeanStmt) := #[]
    out_a := out_a ++ (stmts1)
    out_a := out_a.push ((LeanStmt.LSPush (arr) (v_expr)))
    return (nt1, out_a)
  | PyStmt.PSIf cond then_body else_body =>
    let _t4 := (lower_expr_spec (cond) (next_tmp))
    let mut nt1 := _t4.1
    let mut stmts1 := _t4.2.1
    let mut c_expr := _t4.2.2
    let mut cur_nt_t : Int := nt1
    let mut then_l : Array (LeanStmt) := #[]
    for ts in then_body do
      let _t5 := (lower_stmt_spec (ts) (cur_nt_t))
      let mut nt_t := _t5.1
      let mut st_t := _t5.2
      cur_nt_t := nt_t
      then_l := then_l ++ (st_t)
    let mut cur_nt_e : Int := cur_nt_t
    let mut else_l : Array (LeanStmt) := #[]
    for es in else_body do
      let _t6 := (lower_stmt_spec (es) (cur_nt_e))
      let mut nt_e := _t6.1
      let mut st_e := _t6.2
      cur_nt_e := nt_e
      else_l := else_l ++ (st_e)
    let mut out_i : Array (LeanStmt) := #[]
    out_i := out_i ++ (stmts1)
    out_i := out_i.push ((LeanStmt.LSIf (c_expr) (then_l) (else_l)))
    return (cur_nt_e, out_i)
  | PyStmt.PSForRange var lo hi body =>
    let _t7 := (lower_expr_spec (lo) (next_tmp))
    let mut nt1 := _t7.1
    let mut stmts1 := _t7.2.1
    let mut lo_expr := _t7.2.2
    let _t8 := (lower_expr_spec (hi) (nt1))
    let mut nt2 := _t8.1
    let mut stmts2 := _t8.2.1
    let mut hi_expr := _t8.2.2
    let mut cur_nt_b : Int := nt2
    let mut body_l : Array (LeanStmt) := #[]
    for bs in body do
      let _t9 := (lower_stmt_spec (bs) (cur_nt_b))
      let mut nt_b := _t9.1
      let mut st_b := _t9.2
      cur_nt_b := nt_b
      body_l := body_l ++ (st_b)
    let mut out_f : Array (LeanStmt) := #[]
    out_f := out_f ++ (stmts1)
    out_f := out_f ++ (stmts2)
    out_f := out_f.push ((LeanStmt.LSForRange (var) (lo_expr) (hi_expr) (body_l)))
    return (cur_nt_b, out_f)
  | PyStmt.PSReturn val =>
    let _t10 := (lower_expr_spec (val) (next_tmp))
    let mut nt1 := _t10.1
    let mut stmts1 := _t10.2.1
    let mut v_expr := _t10.2.2
    let mut out_r : Array (LeanStmt) := #[]
    out_r := out_r ++ (stmts1)
    out_r := out_r.push ((LeanStmt.LSReturn (v_expr)))
    return (nt1, out_r)
  | PyStmt.PSRaise err =>
    let mut out_e : Array (LeanStmt) := #[(LeanStmt.LSThrow (err))]
    return (next_tmp, out_e)

/-- Lower a statement block sequentially. -/
def lower_stmts_spec (stmts : Array (PyStmt)) (next_tmp : Int) : (Int × Array (LeanStmt)) := Id.run do
  let mut cur_nt : Int := next_tmp
  let mut out : Array (LeanStmt) := #[]
  for s in stmts do
    let _t0 := (lower_stmt_spec (s) (cur_nt))
    let mut nt1 := _t0.1
    let mut st1 := _t0.2
    cur_nt := nt1
    out := out ++ (st1)
  return (cur_nt, out)

/-- Lower a `PyFunc` into a `LeanFunc`, wrapping return type in `Except PyError` iff fallible. -/
def transpile_func_spec (f : PyFunc) : LeanFunc := Id.run do
  let mut fallible : Bool := (func_is_fallible_spec (f))
  let mut l_params : Array (LeanParam) := #[]
  for p in f.params do
    l_params := l_params.push ((LeanParam.mk (p.name) ((lower_type_spec (p.ty)))))
  let mut base_ret : LeanType := (lower_type_spec (f.ret_ty))
  let mut ret_ty : LeanType := (if fallible then (LeanType.LTExcept (base_ret)) else base_ret)
  let _t0 := (lower_stmts_spec (f.body) (0))
  let mut _ := _t0.1
  let mut body_l := _t0.2
  return (LeanFunc.mk (f.name) (l_params) (ret_ty) (fallible) (body_l))

/-- Lower an entire `PyModule` into a `LeanModule` with exact `PyCompat` import tracking. -/
def transpile_module_spec (m : PyModule) : LeanModule := Id.run do
  let mut uses_pc : Bool := (module_uses_pycompat_spec (m))
  let mut l_funcs : Array (LeanFunc) := #[]
  for f in m.funcs do
    l_funcs := l_funcs.push ((transpile_func_spec (f)))
  return (LeanModule.mk (m.name) (uses_pc) (l_funcs))

end GeneratedSpecs.TranspilerCore
