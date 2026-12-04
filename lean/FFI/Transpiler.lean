import GeneratedSpecs.TranspilerCore
import Lean.Data.Json.Parser
import Lean.Elab.Deriving.FromToJson

namespace FFI.Transpiler

open GeneratedSpecs.TranspilerCore Lean

deriving instance FromJson, ToJson for PyType, PyBinOp, PyUnOp, PyCmpOp, PyErrKind,
  PurePrimitive, PyPattern, PyParam, LogicExpr
deriving instance FromJson for PyExpr, PyStmt, PyFunc, PyCtorDecl, PyDataDecl, PyLogicRule,
  PyLogicDecl, PyModule
deriving instance ToJson for LeanType, LeanExpr, LeanMonadicOp, LeanStmt, LeanParam, LeanFunc,
  LeanCtorDecl, LeanDataDecl, LeanLogicRule, LeanLogicDecl, LeanModule

/-- Lower one JSON-encoded verleank module and return its Lean IR or a decoding error. -/
@[export verleank_transpile_json]
def transpileJson (input : String) : String :=
  let lowered : Except String LeanModule := do
    let json ← Json.parse input
    let source ← fromJson? json
    return transpile_module_spec source
  let response := match lowered with
    | .ok compiled => Json.mkObj [("module", toJson compiled)]
    | .error message => Json.mkObj [("error", toJson message)]
  response.compress

end FFI.Transpiler
