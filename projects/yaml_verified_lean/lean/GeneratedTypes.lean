/-!
Shared algebraic data types generated from `spec/spec.py` (LOCKED TCB).
-/

set_option autoImplicit false

namespace GeneratedTypes

inductive Reader where
  | BeforeQuote
  | Inside (text : Array (Int))
  | AfterBackslash (text : Array (Int))
  | HexCode (text : Array (Int)) (code : Int) (missing : Int)
  | NextLine (text : Array (Int)) (indented : Bool)
  | Finished (text : Array (Int))
  | Invalid
  deriving Repr, BEq

end GeneratedTypes
