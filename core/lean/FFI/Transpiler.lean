import FFI.Codec
import TranspilerCore

namespace FFI.Transpiler

def dec_PyType_go : Nat → FFI.Codec.Cursor → Option (TranspilerCore.PyType × FFI.Codec.Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← FFI.Codec.decByte c
    if tag == 0 then
      pure (TranspilerCore.PyType.PTInt, c)
    else if tag == 1 then
      pure (TranspilerCore.PyType.PTBool, c)
    else if tag == 2 then
      pure (TranspilerCore.PyType.PTStr, c)
    else if tag == 3 then
      pure (TranspilerCore.PyType.PTUnit, c)
    else if tag == 4 then
      let (f0, c) ← (dec_PyType_go fuel) c
      pure (TranspilerCore.PyType.PTList f0, c)
    else if tag == 5 then
      let (f0, c) ← (dec_PyType_go fuel) c
      pure (TranspilerCore.PyType.PTOption f0, c)
    else if tag == 6 then
      let (f0, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyType.PTNamed f0, c)
    else if tag == 7 then
      let (f0, c) ← (dec_PyType_go fuel) c
      let (f1, c) ← (dec_PyType_go fuel) c
      pure (TranspilerCore.PyType.PTPair f0 f1, c)
    else if tag == 8 then
      pure (TranspilerCore.PyType.PTProp, c)
    else
      none

def dec_PyType (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyType × FFI.Codec.Cursor) :=
  dec_PyType_go (min (c.buf.size - c.pos + 1) 1000) c

def dec_PyParam (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyParam × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decString c
  let (f1, c) ← dec_PyType c
  pure (TranspilerCore.PyParam.mk f0 f1, c)

def dec_PyBinOp (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyBinOp × FFI.Codec.Cursor) := do
  let (tag, c) ← FFI.Codec.decByte c
  if tag == 0 then
    pure (TranspilerCore.PyBinOp.OpAdd, c)
  else if tag == 1 then
    pure (TranspilerCore.PyBinOp.OpSub, c)
  else if tag == 2 then
    pure (TranspilerCore.PyBinOp.OpMul, c)
  else if tag == 3 then
    pure (TranspilerCore.PyBinOp.OpAnd, c)
  else if tag == 4 then
    pure (TranspilerCore.PyBinOp.OpOr, c)
  else
    none

def dec_PyUnOp (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyUnOp × FFI.Codec.Cursor) := do
  let (tag, c) ← FFI.Codec.decByte c
  if tag == 0 then
    pure (TranspilerCore.PyUnOp.UnNeg, c)
  else if tag == 1 then
    pure (TranspilerCore.PyUnOp.UnNot, c)
  else
    none

def dec_PyCmpOp (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyCmpOp × FFI.Codec.Cursor) := do
  let (tag, c) ← FFI.Codec.decByte c
  if tag == 0 then
    pure (TranspilerCore.PyCmpOp.CmpEq, c)
  else if tag == 1 then
    pure (TranspilerCore.PyCmpOp.CmpNe, c)
  else if tag == 2 then
    pure (TranspilerCore.PyCmpOp.CmpLt, c)
  else if tag == 3 then
    pure (TranspilerCore.PyCmpOp.CmpLe, c)
  else if tag == 4 then
    pure (TranspilerCore.PyCmpOp.CmpGt, c)
  else if tag == 5 then
    pure (TranspilerCore.PyCmpOp.CmpGe, c)
  else
    none

def dec_PurePrimitive (c : FFI.Codec.Cursor) : Option (TranspilerCore.PurePrimitive × FFI.Codec.Cursor) := do
  let (tag, c) ← FFI.Codec.decByte c
  if tag == 0 then
    pure (TranspilerCore.PurePrimitive.PrimTuple, c)
  else if tag == 1 then
    let (f0, c) ← FFI.Codec.decInt c
    let (f1, c) ← FFI.Codec.decInt c
    pure (TranspilerCore.PurePrimitive.PrimTupleGet f0 f1, c)
  else if tag == 2 then
    let (f0, c) ← FFI.Codec.decString c
    let (f1, c) ← FFI.Codec.decArrayInt c
    pure (TranspilerCore.PurePrimitive.PrimCtor f0 f1, c)
  else if tag == 3 then
    let (f0, c) ← FFI.Codec.decString c
    let (f1, c) ← FFI.Codec.decInt c
    pure (TranspilerCore.PurePrimitive.PrimField f0 f1, c)
  else if tag == 4 then
    pure (TranspilerCore.PurePrimitive.PrimConcat, c)
  else if tag == 5 then
    pure (TranspilerCore.PurePrimitive.PrimStrInt, c)
  else if tag == 6 then
    pure (TranspilerCore.PurePrimitive.PrimStrBool, c)
  else if tag == 7 then
    pure (TranspilerCore.PurePrimitive.PrimSome, c)
  else if tag == 8 then
    pure (TranspilerCore.PurePrimitive.PrimUnit, c)
  else if tag == 9 then
    let (f0, c) ← FFI.Codec.decInt c
    pure (TranspilerCore.PurePrimitive.PrimLiteralIndex f0, c)
  else if tag == 10 then
    pure (TranspilerCore.PurePrimitive.PrimToNat, c)
  else if tag == 11 then
    pure (TranspilerCore.PurePrimitive.PrimOptionToInt, c)
  else if tag == 12 then
    pure (TranspilerCore.PurePrimitive.PrimDecide, c)
  else if tag == 13 then
    pure (TranspilerCore.PurePrimitive.PrimProvenIndex, c)
  else if tag == 14 then
    pure (TranspilerCore.PurePrimitive.PrimSafeDiv, c)
  else if tag == 15 then
    pure (TranspilerCore.PurePrimitive.PrimSafeMod, c)
  else if tag == 16 then
    pure (TranspilerCore.PurePrimitive.PrimFDiv, c)
  else if tag == 17 then
    pure (TranspilerCore.PurePrimitive.PrimFMod, c)
  else if tag == 18 then
    pure (TranspilerCore.PurePrimitive.PrimGetOpt, c)
  else if tag == 19 then
    pure (TranspilerCore.PurePrimitive.PrimGetOr, c)
  else if tag == 20 then
    pure (TranspilerCore.PurePrimitive.PrimSlice, c)
  else if tag == 21 then
    pure (TranspilerCore.PurePrimitive.PrimAll, c)
  else if tag == 22 then
    pure (TranspilerCore.PurePrimitive.PrimAny, c)
  else
    none

def dec_PyExpr_go : Nat → FFI.Codec.Cursor → Option (TranspilerCore.PyExpr × FFI.Codec.Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← FFI.Codec.decByte c
    if tag == 0 then
      let (f0, c) ← FFI.Codec.decInt c
      pure (TranspilerCore.PyExpr.PEInt f0, c)
    else if tag == 1 then
      let (f0, c) ← FFI.Codec.decBool c
      pure (TranspilerCore.PyExpr.PEBool f0, c)
    else if tag == 2 then
      let (f0, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyExpr.PEStr f0, c)
    else if tag == 3 then
      pure (TranspilerCore.PyExpr.PENone, c)
    else if tag == 4 then
      let (f0, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyExpr.PEVar f0, c)
    else if tag == 5 then
      let (f0, c) ← dec_PyBinOp c
      let (f1, c) ← (dec_PyExpr_go fuel) c
      let (f2, c) ← (dec_PyExpr_go fuel) c
      pure (TranspilerCore.PyExpr.PEBinOp f0 f1 f2, c)
    else if tag == 6 then
      let (f0, c) ← dec_PyUnOp c
      let (f1, c) ← (dec_PyExpr_go fuel) c
      pure (TranspilerCore.PyExpr.PEUnOp f0 f1, c)
    else if tag == 7 then
      let (f0, c) ← dec_PyCmpOp c
      let (f1, c) ← (dec_PyExpr_go fuel) c
      let (f2, c) ← (dec_PyExpr_go fuel) c
      pure (TranspilerCore.PyExpr.PECmp f0 f1 f2, c)
    else if tag == 8 then
      let (f0, c) ← (dec_PyExpr_go fuel) c
      let (f1, c) ← (dec_PyExpr_go fuel) c
      let (f2, c) ← (dec_PyExpr_go fuel) c
      pure (TranspilerCore.PyExpr.PEIf f0 f1 f2, c)
    else if tag == 9 then
      let (f0, c) ← (dec_PyExpr_go fuel) c
      pure (TranspilerCore.PyExpr.PELen f0, c)
    else if tag == 10 then
      let (f0, c) ← (FFI.Codec.decArray (dec_PyExpr_go fuel)) c
      pure (TranspilerCore.PyExpr.PEList f0, c)
    else if tag == 11 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← (dec_PyExpr_go fuel) c
      let (f2, c) ← (dec_PyExpr_go fuel) c
      let (f3, c) ← FFI.Codec.decBool c
      let (f4, c) ← (dec_PyExpr_go fuel) c
      pure (TranspilerCore.PyExpr.PECompElem f0 f1 f2 f3 f4, c)
    else if tag == 12 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← (dec_PyExpr_go fuel) c
      let (f2, c) ← (dec_PyExpr_go fuel) c
      let (f3, c) ← (dec_PyExpr_go fuel) c
      let (f4, c) ← FFI.Codec.decBool c
      let (f5, c) ← (dec_PyExpr_go fuel) c
      pure (TranspilerCore.PyExpr.PECompRange f0 f1 f2 f3 f4 f5, c)
    else if tag == 13 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← (FFI.Codec.decArray (dec_PyExpr_go fuel)) c
      pure (TranspilerCore.PyExpr.PECall f0 f1, c)
    else if tag == 14 then
      let (f0, c) ← dec_PurePrimitive c
      let (f1, c) ← (FFI.Codec.decArray (dec_PyExpr_go fuel)) c
      pure (TranspilerCore.PyExpr.PEApply f0 f1, c)
    else if tag == 15 then
      let (f0, c) ← (dec_PyExpr_go fuel) c
      let (f1, c) ← dec_PyType c
      pure (TranspilerCore.PyExpr.PEAscribe f0 f1, c)
    else
      none

def dec_PyExpr (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyExpr × FFI.Codec.Cursor) :=
  dec_PyExpr_go (min (c.buf.size - c.pos + 1) 1000) c

def dec_PyPattern_go : Nat → FFI.Codec.Cursor → Option (TranspilerCore.PyPattern × FFI.Codec.Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← FFI.Codec.decByte c
    if tag == 0 then
      pure (TranspilerCore.PyPattern.PatWildcard, c)
    else if tag == 1 then
      let (f0, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyPattern.PatCapture f0, c)
    else if tag == 2 then
      let (f0, c) ← (dec_PyPattern_go fuel) c
      let (f1, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyPattern.PatAs f0 f1, c)
    else if tag == 3 then
      let (f0, c) ← FFI.Codec.decInt c
      pure (TranspilerCore.PyPattern.PatInt f0, c)
    else if tag == 4 then
      let (f0, c) ← FFI.Codec.decBool c
      pure (TranspilerCore.PyPattern.PatBool f0, c)
    else if tag == 5 then
      let (f0, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyPattern.PatStr f0, c)
    else if tag == 6 then
      pure (TranspilerCore.PyPattern.PatNone, c)
    else if tag == 7 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← (FFI.Codec.decArray (dec_PyPattern_go fuel)) c
      pure (TranspilerCore.PyPattern.PatCtor f0 f1, c)
    else if tag == 8 then
      let (f0, c) ← (FFI.Codec.decArray (dec_PyPattern_go fuel)) c
      pure (TranspilerCore.PyPattern.PatOr f0, c)
    else
      none

def dec_PyPattern (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyPattern × FFI.Codec.Cursor) :=
  dec_PyPattern_go (min (c.buf.size - c.pos + 1) 1000) c

def dec_PyStmt_go : Nat → FFI.Codec.Cursor → Option (TranspilerCore.PyStmt × FFI.Codec.Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← FFI.Codec.decByte c
    if tag == 0 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← dec_PyExpr c
      pure (TranspilerCore.PyStmt.PSLet f0 f1, c)
    else if tag == 1 then
      let (f0, c) ← dec_PyExpr c
      let (f1, c) ← (FFI.Codec.decArray (dec_PyStmt_go fuel)) c
      let (f2, c) ← (FFI.Codec.decArray (dec_PyStmt_go fuel)) c
      pure (TranspilerCore.PyStmt.PSIf f0 f1 f2, c)
    else if tag == 2 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← dec_PyExpr c
      let (f2, c) ← dec_PyExpr c
      let (f3, c) ← (FFI.Codec.decArray (dec_PyStmt_go fuel)) c
      pure (TranspilerCore.PyStmt.PSForRange f0 f1 f2 f3, c)
    else if tag == 3 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← dec_PyExpr c
      let (f2, c) ← (FFI.Codec.decArray (dec_PyStmt_go fuel)) c
      pure (TranspilerCore.PyStmt.PSForElem f0 f1 f2, c)
    else if tag == 4 then
      let (f0, c) ← dec_PyExpr c
      let (f1, c) ← (FFI.Codec.decArray (FFI.Codec.decProd dec_PyPattern (FFI.Codec.decArray (dec_PyStmt_go fuel)))) c
      pure (TranspilerCore.PyStmt.PSMatch f0 f1, c)
    else if tag == 5 then
      let (f0, c) ← dec_PyExpr c
      let (f1, c) ← (FFI.Codec.decArray dec_PyExpr) c
      let (f2, c) ← (FFI.Codec.decArray (dec_PyStmt_go fuel)) c
      pure (TranspilerCore.PyStmt.PSWhile f0 f1 f2, c)
    else if tag == 6 then
      let (f0, c) ← dec_PyExpr c
      pure (TranspilerCore.PyStmt.PSReturn f0, c)
    else
      none

def dec_PyStmt (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyStmt × FFI.Codec.Cursor) :=
  dec_PyStmt_go (min (c.buf.size - c.pos + 1) 1000) c

def dec_PyFunc (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyFunc × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decString c
  let (f1, c) ← (FFI.Codec.decArray dec_PyParam) c
  let (f2, c) ← dec_PyType c
  let (f3, c) ← (FFI.Codec.decArray dec_PyStmt) c
  let (f4, c) ← (FFI.Codec.decArray dec_PyExpr) c
  let (f5, c) ← FFI.Codec.decString c
  let (f6, c) ← FFI.Codec.decString c
  pure (TranspilerCore.PyFunc.mk f0 f1 f2 f3 f4 f5 f6, c)

def dec_PyCtorDecl (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyCtorDecl × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decString c
  let (f1, c) ← (FFI.Codec.decArray dec_PyParam) c
  pure (TranspilerCore.PyCtorDecl.mk f0 f1, c)

def dec_PyDataDecl (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyDataDecl × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decString c
  let (f1, c) ← FFI.Codec.decBool c
  let (f2, c) ← FFI.Codec.decBool c
  let (f3, c) ← (FFI.Codec.decArray dec_PyCtorDecl) c
  let (f4, c) ← FFI.Codec.decString c
  pure (TranspilerCore.PyDataDecl.mk f0 f1 f2 f3 f4, c)

def dec_PyForm_go : Nat → FFI.Codec.Cursor → Option (TranspilerCore.PyForm × FFI.Codec.Cursor)
  | 0, _ => none
  | fuel + 1, c => do
    let (tag, c) ← FFI.Codec.decByte c
    if tag == 0 then
      let (f0, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyForm.FName f0, c)
    else if tag == 1 then
      let (f0, c) ← FFI.Codec.decInt c
      pure (TranspilerCore.PyForm.FInt f0, c)
    else if tag == 2 then
      let (f0, c) ← FFI.Codec.decBool c
      pure (TranspilerCore.PyForm.FBool f0, c)
    else if tag == 3 then
      let (f0, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyForm.FStr f0, c)
    else if tag == 4 then
      pure (TranspilerCore.PyForm.FNone, c)
    else if tag == 5 then
      let (f0, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FSome f0, c)
    else if tag == 6 then
      let (f0, c) ← (dec_PyForm_go fuel) c
      let (f1, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyForm.FField f0 f1, c)
    else if tag == 7 then
      let (f0, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      pure (TranspilerCore.PyForm.FList f0, c)
    else if tag == 8 then
      let (f0, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      pure (TranspilerCore.PyForm.FTuple f0, c)
    else if tag == 9 then
      let (f0, c) ← (dec_PyForm_go fuel) c
      let (f1, c) ← FFI.Codec.decInt c
      let (f2, c) ← FFI.Codec.decInt c
      pure (TranspilerCore.PyForm.FTupleGet f0 f1 f2, c)
    else if tag == 10 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← (dec_PyForm_go fuel) c
      let (f2, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FCompare f0 f1 f2, c)
    else if tag == 11 then
      let (f0, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      pure (TranspilerCore.PyForm.FAnd f0, c)
    else if tag == 12 then
      let (f0, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      pure (TranspilerCore.PyForm.FOr f0, c)
    else if tag == 13 then
      let (f0, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FNot f0, c)
    else if tag == 14 then
      let (f0, c) ← (dec_PyForm_go fuel) c
      let (f1, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FImplies f0 f1, c)
    else if tag == 15 then
      let (f0, c) ← (dec_PyForm_go fuel) c
      let (f1, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FIff f0 f1, c)
    else if tag == 16 then
      let (f0, c) ← (dec_PyForm_go fuel) c
      let (f1, c) ← (dec_PyForm_go fuel) c
      let (f2, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FIf f0 f1 f2, c)
    else if tag == 17 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      pure (TranspilerCore.PyForm.FTotal f0 f1, c)
    else if tag == 18 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      let (f2, c) ← FFI.Codec.decString c
      pure (TranspilerCore.PyForm.FCall f0 f1 f2, c)
    else if tag == 19 then
      let (f0, c) ← FFI.Codec.decBool c
      let (f1, c) ← FFI.Codec.decString c
      let (f2, c) ← (dec_PyForm_go fuel) c
      let (f3, c) ← (dec_PyForm_go fuel) c
      let (f4, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      let (f5, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FRange f0 f1 f2 f3 f4 f5, c)
    else if tag == 20 then
      let (f0, c) ← FFI.Codec.decBool c
      let (f1, c) ← FFI.Codec.decString c
      let (f2, c) ← (dec_PyForm_go fuel) c
      let (f3, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      let (f4, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FEach f0 f1 f2 f3 f4, c)
    else if tag == 21 then
      let (f0, c) ← dec_PyParam c
      let (f1, c) ← FFI.Codec.decBool c
      let (f2, c) ← (dec_PyForm_go fuel) c
      let (f3, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      let (f4, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FComp f0 f1 f2 f3 f4, c)
    else if tag == 22 then
      let (f0, c) ← FFI.Codec.decString c
      let (f1, c) ← (dec_PyForm_go fuel) c
      let (f2, c) ← (dec_PyForm_go fuel) c
      let (f3, c) ← (dec_PyForm_go fuel) c
      let (f4, c) ← dec_PyParam c
      let (f5, c) ← FFI.Codec.decBool c
      let (f6, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FSpan f0 f1 f2 f3 f4 f5 f6, c)
    else if tag == 23 then
      let (f0, c) ← FFI.Codec.decBool c
      let (f1, c) ← (FFI.Codec.decArray dec_PyParam) c
      let (f2, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FQuant f0 f1 f2, c)
    else if tag == 24 then
      let (f0, c) ← (dec_PyForm_go fuel) c
      let (f1, c) ← (FFI.Codec.decArray (dec_PyForm_go fuel)) c
      pure (TranspilerCore.PyForm.FMatch f0 f1, c)
    else if tag == 25 then
      let (f0, c) ← dec_PyPattern c
      let (f1, c) ← (dec_PyForm_go fuel) c
      pure (TranspilerCore.PyForm.FArm f0 f1, c)
    else
      none

def dec_PyForm (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyForm × FFI.Codec.Cursor) :=
  dec_PyForm_go (min (c.buf.size - c.pos + 1) 1000) c

def dec_PyLogicRule (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyLogicRule × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decString c
  let (f1, c) ← (FFI.Codec.decArray dec_PyParam) c
  let (f2, c) ← (FFI.Codec.decArray dec_PyForm) c
  let (f3, c) ← dec_PyForm c
  pure (TranspilerCore.PyLogicRule.mk f0 f1 f2 f3, c)

def dec_PyLogicDecl (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyLogicDecl × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decString c
  let (f1, c) ← FFI.Codec.decInt c
  let (f2, c) ← FFI.Codec.decString c
  let (f3, c) ← (FFI.Codec.decArray dec_PyParam) c
  let (f4, c) ← dec_PyType c
  let (f5, c) ← dec_PyForm c
  let (f6, c) ← (FFI.Codec.decArray dec_PyLogicRule) c
  let (f7, c) ← FFI.Codec.decString c
  pure (TranspilerCore.PyLogicDecl.mk f0 f1 f2 f3 f4 f5 f6 f7, c)

def dec_PyModule (c : FFI.Codec.Cursor) : Option (TranspilerCore.PyModule × FFI.Codec.Cursor) := do
  let (f0, c) ← FFI.Codec.decString c
  let (f1, c) ← (FFI.Codec.decArray dec_PyFunc) c
  let (f2, c) ← (FFI.Codec.decArray dec_PyDataDecl) c
  let (f3, c) ← (FFI.Codec.decArray dec_PyLogicDecl) c
  let (f4, c) ← FFI.Codec.decString c
  pure (TranspilerCore.PyModule.mk f0 f1 f2 f3 f4, c)

def enc_LeanType (acc : ByteArray) (v : TranspilerCore.LeanType) : ByteArray :=
  match v with
  | .LTInt => acc.push 0
  | .LTBool => acc.push 1
  | .LTStr => acc.push 2
  | .LTUnit => acc.push 3
  | .LTArray f0 =>
    let acc := acc.push 4
    enc_LeanType acc f0
  | .LTOption f0 =>
    let acc := acc.push 5
    enc_LeanType acc f0
  | .LTNamed f0 =>
    let acc := acc.push 6
    FFI.Codec.encString acc f0
  | .LTPair f0 f1 =>
    let acc := acc.push 7
    let acc := enc_LeanType acc f0
    enc_LeanType acc f1
  | .LTProp => acc.push 8
termination_by sizeOf v
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf; simp +arith at *; omega)

def enc_LeanParam (acc : ByteArray) (v : TranspilerCore.LeanParam) : ByteArray :=
  match v with
  | .mk f0 f1 =>
    let acc := FFI.Codec.encString acc f0
    enc_LeanType acc f1

def enc_PyBinOp (acc : ByteArray) (v : TranspilerCore.PyBinOp) : ByteArray :=
  match v with
  | .OpAdd => acc.push 0
  | .OpSub => acc.push 1
  | .OpMul => acc.push 2
  | .OpAnd => acc.push 3
  | .OpOr => acc.push 4

def enc_PyUnOp (acc : ByteArray) (v : TranspilerCore.PyUnOp) : ByteArray :=
  match v with
  | .UnNeg => acc.push 0
  | .UnNot => acc.push 1

def enc_PyCmpOp (acc : ByteArray) (v : TranspilerCore.PyCmpOp) : ByteArray :=
  match v with
  | .CmpEq => acc.push 0
  | .CmpNe => acc.push 1
  | .CmpLt => acc.push 2
  | .CmpLe => acc.push 3
  | .CmpGt => acc.push 4
  | .CmpGe => acc.push 5

def enc_PurePrimitive (acc : ByteArray) (v : TranspilerCore.PurePrimitive) : ByteArray :=
  match v with
  | .PrimTuple => acc.push 0
  | .PrimTupleGet f0 f1 =>
    let acc := acc.push 1
    let acc := FFI.Codec.encInt acc f0
    FFI.Codec.encInt acc f1
  | .PrimCtor f0 f1 =>
    let acc := acc.push 2
    let acc := FFI.Codec.encString acc f0
    FFI.Codec.encArrayInt acc f1
  | .PrimField f0 f1 =>
    let acc := acc.push 3
    let acc := FFI.Codec.encString acc f0
    FFI.Codec.encInt acc f1
  | .PrimConcat => acc.push 4
  | .PrimStrInt => acc.push 5
  | .PrimStrBool => acc.push 6
  | .PrimSome => acc.push 7
  | .PrimUnit => acc.push 8
  | .PrimLiteralIndex f0 =>
    let acc := acc.push 9
    FFI.Codec.encInt acc f0
  | .PrimToNat => acc.push 10
  | .PrimOptionToInt => acc.push 11
  | .PrimDecide => acc.push 12
  | .PrimProvenIndex => acc.push 13
  | .PrimSafeDiv => acc.push 14
  | .PrimSafeMod => acc.push 15
  | .PrimFDiv => acc.push 16
  | .PrimFMod => acc.push 17
  | .PrimGetOpt => acc.push 18
  | .PrimGetOr => acc.push 19
  | .PrimSlice => acc.push 20
  | .PrimAll => acc.push 21
  | .PrimAny => acc.push 22

def enc_LeanExpr (acc : ByteArray) (v : TranspilerCore.LeanExpr) : ByteArray :=
  match v with
  | .LEInt f0 =>
    let acc := acc.push 0
    FFI.Codec.encInt acc f0
  | .LEBool f0 =>
    let acc := acc.push 1
    FFI.Codec.encBool acc f0
  | .LEStr f0 =>
    let acc := acc.push 2
    FFI.Codec.encString acc f0
  | .LENone => acc.push 3
  | .LEVar f0 =>
    let acc := acc.push 4
    FFI.Codec.encString acc f0
  | .LEBinOp f0 f1 f2 =>
    let acc := acc.push 5
    let acc := enc_PyBinOp acc f0
    let acc := enc_LeanExpr acc f1
    enc_LeanExpr acc f2
  | .LEUnOp f0 f1 =>
    let acc := acc.push 6
    let acc := enc_PyUnOp acc f0
    enc_LeanExpr acc f1
  | .LECmp f0 f1 f2 =>
    let acc := acc.push 7
    let acc := enc_PyCmpOp acc f0
    let acc := enc_LeanExpr acc f1
    enc_LeanExpr acc f2
  | .LEIf f0 f1 f2 =>
    let acc := acc.push 8
    let acc := enc_LeanExpr acc f0
    let acc := enc_LeanExpr acc f1
    enc_LeanExpr acc f2
  | .LESizeInt f0 =>
    let acc := acc.push 9
    enc_LeanExpr acc f0
  | .LEArray f0 =>
    let acc := acc.push 10
    (f0).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f0) := Array.sizeOf_lt_of_mem _hx0
      enc_LeanExpr acc _x0) (FFI.Codec.encU32 acc (f0).size)
  | .LECompElem f0 f1 f2 f3 f4 =>
    let acc := acc.push 11
    let acc := FFI.Codec.encString acc f0
    let acc := enc_LeanExpr acc f1
    let acc := enc_LeanExpr acc f2
    let acc := FFI.Codec.encBool acc f3
    enc_LeanExpr acc f4
  | .LECompRange f0 f1 f2 f3 f4 f5 =>
    let acc := acc.push 12
    let acc := FFI.Codec.encString acc f0
    let acc := enc_LeanExpr acc f1
    let acc := enc_LeanExpr acc f2
    let acc := enc_LeanExpr acc f3
    let acc := FFI.Codec.encBool acc f4
    enc_LeanExpr acc f5
  | .LECall f0 f1 =>
    let acc := acc.push 13
    let acc := FFI.Codec.encString acc f0
    (f1).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f1) := Array.sizeOf_lt_of_mem _hx0
      enc_LeanExpr acc _x0) (FFI.Codec.encU32 acc (f1).size)
  | .LEApply f0 f1 =>
    let acc := acc.push 14
    let acc := enc_PurePrimitive acc f0
    (f1).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f1) := Array.sizeOf_lt_of_mem _hx0
      enc_LeanExpr acc _x0) (FFI.Codec.encU32 acc (f1).size)
  | .LEAscribe f0 f1 =>
    let acc := acc.push 15
    let acc := enc_LeanExpr acc f0
    enc_LeanType acc f1
termination_by sizeOf v
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf; simp +arith at *; omega)

def enc_PyPattern (acc : ByteArray) (v : TranspilerCore.PyPattern) : ByteArray :=
  match v with
  | .PatWildcard => acc.push 0
  | .PatCapture f0 =>
    let acc := acc.push 1
    FFI.Codec.encString acc f0
  | .PatAs f0 f1 =>
    let acc := acc.push 2
    let acc := enc_PyPattern acc f0
    FFI.Codec.encString acc f1
  | .PatInt f0 =>
    let acc := acc.push 3
    FFI.Codec.encInt acc f0
  | .PatBool f0 =>
    let acc := acc.push 4
    FFI.Codec.encBool acc f0
  | .PatStr f0 =>
    let acc := acc.push 5
    FFI.Codec.encString acc f0
  | .PatNone => acc.push 6
  | .PatCtor f0 f1 =>
    let acc := acc.push 7
    let acc := FFI.Codec.encString acc f0
    (f1).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f1) := Array.sizeOf_lt_of_mem _hx0
      enc_PyPattern acc _x0) (FFI.Codec.encU32 acc (f1).size)
  | .PatOr f0 =>
    let acc := acc.push 8
    (f0).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f0) := Array.sizeOf_lt_of_mem _hx0
      enc_PyPattern acc _x0) (FFI.Codec.encU32 acc (f0).size)
termination_by sizeOf v
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf; simp +arith at *; omega)

def enc_LeanStmt (acc : ByteArray) (v : TranspilerCore.LeanStmt) : ByteArray :=
  match v with
  | .LSAssign f0 f1 =>
    let acc := acc.push 0
    let acc := FFI.Codec.encString acc f0
    enc_LeanExpr acc f1
  | .LSIf f0 f1 f2 =>
    let acc := acc.push 1
    let acc := enc_LeanExpr acc f0
    let acc :=
      (f1).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
        have _ : sizeOf _x0 < sizeOf (f1) := Array.sizeOf_lt_of_mem _hx0
        enc_LeanStmt acc _x0) (FFI.Codec.encU32 acc (f1).size)
    (f2).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f2) := Array.sizeOf_lt_of_mem _hx0
      enc_LeanStmt acc _x0) (FFI.Codec.encU32 acc (f2).size)
  | .LSForRange f0 f1 f2 f3 =>
    let acc := acc.push 2
    let acc := FFI.Codec.encString acc f0
    let acc := enc_LeanExpr acc f1
    let acc := enc_LeanExpr acc f2
    (f3).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f3) := Array.sizeOf_lt_of_mem _hx0
      enc_LeanStmt acc _x0) (FFI.Codec.encU32 acc (f3).size)
  | .LSForElem f0 f1 f2 =>
    let acc := acc.push 3
    let acc := FFI.Codec.encString acc f0
    let acc := enc_LeanExpr acc f1
    (f2).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f2) := Array.sizeOf_lt_of_mem _hx0
      enc_LeanStmt acc _x0) (FFI.Codec.encU32 acc (f2).size)
  | .LSMatch f0 f1 =>
    let acc := acc.push 4
    let acc := enc_LeanExpr acc f0
    (f1).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f1) := Array.sizeOf_lt_of_mem _hx0
      match _x0 with
      | (_a1, _b1) =>
        let acc := enc_PyPattern acc _a1
        (_b1).attach.foldl (fun acc ⟨_x2, _hx2⟩ =>
          have _ : sizeOf _x2 < sizeOf (_b1) := Array.sizeOf_lt_of_mem _hx2
          enc_LeanStmt acc _x2) (FFI.Codec.encU32 acc (_b1).size)) (FFI.Codec.encU32 acc (f1).size)
  | .LSWhile f0 f1 f2 =>
    let acc := acc.push 5
    let acc := enc_LeanExpr acc f0
    let acc := (FFI.Codec.encArray enc_LeanExpr) acc f1
    (f2).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f2) := Array.sizeOf_lt_of_mem _hx0
      enc_LeanStmt acc _x0) (FFI.Codec.encU32 acc (f2).size)
  | .LSReturn f0 =>
    let acc := acc.push 6
    enc_LeanExpr acc f0
termination_by sizeOf v
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf; simp +arith at *; omega)

def enc_LeanFunc (acc : ByteArray) (v : TranspilerCore.LeanFunc) : ByteArray :=
  match v with
  | .mk f0 f1 f2 f3 f4 f5 f6 =>
    let acc := FFI.Codec.encString acc f0
    let acc := (FFI.Codec.encArray enc_LeanParam) acc f1
    let acc := enc_LeanType acc f2
    let acc := (FFI.Codec.encArray enc_LeanStmt) acc f3
    let acc := (FFI.Codec.encArray enc_LeanExpr) acc f4
    let acc := FFI.Codec.encString acc f5
    FFI.Codec.encString acc f6

def enc_LeanCtorDecl (acc : ByteArray) (v : TranspilerCore.LeanCtorDecl) : ByteArray :=
  match v with
  | .mk f0 f1 =>
    let acc := FFI.Codec.encString acc f0
    (FFI.Codec.encArray enc_LeanParam) acc f1

def enc_LeanDataDecl (acc : ByteArray) (v : TranspilerCore.LeanDataDecl) : ByteArray :=
  match v with
  | .mk f0 f1 f2 f3 f4 =>
    let acc := FFI.Codec.encString acc f0
    let acc := FFI.Codec.encBool acc f1
    let acc := FFI.Codec.encBool acc f2
    let acc := (FFI.Codec.encArray enc_LeanCtorDecl) acc f3
    FFI.Codec.encString acc f4

def enc_PyType (acc : ByteArray) (v : TranspilerCore.PyType) : ByteArray :=
  match v with
  | .PTInt => acc.push 0
  | .PTBool => acc.push 1
  | .PTStr => acc.push 2
  | .PTUnit => acc.push 3
  | .PTList f0 =>
    let acc := acc.push 4
    enc_PyType acc f0
  | .PTOption f0 =>
    let acc := acc.push 5
    enc_PyType acc f0
  | .PTNamed f0 =>
    let acc := acc.push 6
    FFI.Codec.encString acc f0
  | .PTPair f0 f1 =>
    let acc := acc.push 7
    let acc := enc_PyType acc f0
    enc_PyType acc f1
  | .PTProp => acc.push 8
termination_by sizeOf v
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf; simp +arith at *; omega)

def enc_PyParam (acc : ByteArray) (v : TranspilerCore.PyParam) : ByteArray :=
  match v with
  | .mk f0 f1 =>
    let acc := FFI.Codec.encString acc f0
    enc_PyType acc f1

def enc_LogicExpr (acc : ByteArray) (v : TranspilerCore.LogicExpr) : ByteArray :=
  match v with
  | .LogicName f0 =>
    let acc := acc.push 0
    FFI.Codec.encString acc f0
  | .LogicInt f0 =>
    let acc := acc.push 1
    FFI.Codec.encInt acc f0
  | .LogicBool f0 f1 =>
    let acc := acc.push 2
    let acc := FFI.Codec.encBool acc f0
    FFI.Codec.encBool acc f1
  | .LogicStr f0 =>
    let acc := acc.push 3
    FFI.Codec.encString acc f0
  | .LogicCall f0 f1 =>
    let acc := acc.push 4
    let acc := FFI.Codec.encString acc f0
    (f1).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f1) := Array.sizeOf_lt_of_mem _hx0
      enc_LogicExpr acc _x0) (FFI.Codec.encU32 acc (f1).size)
  | .LogicOp f0 f1 =>
    let acc := acc.push 5
    let acc := FFI.Codec.encString acc f0
    (f1).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f1) := Array.sizeOf_lt_of_mem _hx0
      enc_LogicExpr acc _x0) (FFI.Codec.encU32 acc (f1).size)
  | .LogicBind f0 f1 f2 f3 =>
    let acc := acc.push 6
    let acc := FFI.Codec.encString acc f0
    let acc := (FFI.Codec.encArray enc_PyParam) acc f1
    let acc := FFI.Codec.encBool acc f2
    enc_LogicExpr acc f3
  | .LogicMatch f0 f1 =>
    let acc := acc.push 7
    let acc := enc_LogicExpr acc f0
    (f1).attach.foldl (fun acc ⟨_x0, _hx0⟩ =>
      have _ : sizeOf _x0 < sizeOf (f1) := Array.sizeOf_lt_of_mem _hx0
      enc_LogicExpr acc _x0) (FFI.Codec.encU32 acc (f1).size)
  | .LogicArm f0 f1 =>
    let acc := acc.push 8
    let acc := enc_PyPattern acc f0
    enc_LogicExpr acc f1
termination_by sizeOf v
decreasing_by
  all_goals first
    | (decreasing_trivial; done)
    | (simp_wf; simp +arith at *; omega)

def enc_LeanLogicRule (acc : ByteArray) (v : TranspilerCore.LeanLogicRule) : ByteArray :=
  match v with
  | .mk f0 f1 f2 f3 =>
    let acc := FFI.Codec.encString acc f0
    let acc := (FFI.Codec.encArray enc_LeanParam) acc f1
    let acc := (FFI.Codec.encArray enc_LogicExpr) acc f2
    enc_LogicExpr acc f3

def enc_LeanLogicDecl (acc : ByteArray) (v : TranspilerCore.LeanLogicDecl) : ByteArray :=
  match v with
  | .mk f0 f1 f2 f3 f4 f5 f6 f7 =>
    let acc := FFI.Codec.encString acc f0
    let acc := FFI.Codec.encInt acc f1
    let acc := FFI.Codec.encString acc f2
    let acc := (FFI.Codec.encArray enc_LeanParam) acc f3
    let acc := enc_LeanType acc f4
    let acc := enc_LogicExpr acc f5
    let acc := (FFI.Codec.encArray enc_LeanLogicRule) acc f6
    FFI.Codec.encString acc f7

def enc_LeanModule (acc : ByteArray) (v : TranspilerCore.LeanModule) : ByteArray :=
  match v with
  | .mk f0 f1 f2 f3 f4 =>
    let acc := FFI.Codec.encString acc f0
    let acc := (FFI.Codec.encArray enc_LeanFunc) acc f1
    let acc := (FFI.Codec.encArray enc_LeanDataDecl) acc f2
    let acc := (FFI.Codec.encArray enc_LeanLogicDecl) acc f3
    FFI.Codec.encString acc f4

def decode_transpile_module (req : ByteArray) : Option (TranspilerCore.PyModule) := do
  let _verleank_c : FFI.Codec.Cursor := ⟨req, 0⟩
  let (_verleank_arg_0, _verleank_c) ← dec_PyModule _verleank_c
  FFI.Codec.ensureEOF _verleank_c
  pure _verleank_arg_0

/-- Lower a `PyModule` directly into a `LeanModule` over binary ADT FFI. -/
@[export verleank_transpile_module]
def export_transpile_module (req : ByteArray) : ByteArray :=
  match decode_transpile_module req with
  | none => FFI.Codec.encProtocolError "verleank FFI binary decode error"
  | some _verleank_arg_0 =>
      FFI.Codec.encOk (enc_LeanModule ByteArray.empty (TranspilerCore.transpile_module_spec _verleank_arg_0))

end FFI.Transpiler
