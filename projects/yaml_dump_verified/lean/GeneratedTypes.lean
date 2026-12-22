/-!
Shared algebraic data types generated from `spec/spec.py` (LOCKED TCB).
-/

set_option autoImplicit false

namespace GeneratedTypes

inductive Value where
  | Null
  | Flag (value : Bool)
  | Number (value : Int)
  | Text (text : Array (Int))
  | Items (items : Array (Value))
  | Entries (keys : Array (Array (Int))) (values : Array (Value))
  deriving Repr, BEq

inductive Reader where
  | Inside (text : Array (Int))
  | AfterBackslash (text : Array (Int))
  | HexCode (text : Array (Int)) (code : Int) (missing : Int)
  | Finished (text : Array (Int))
  | Invalid
  deriving Repr, BEq

inductive Piece where
  | Mark (ch : Int)
  | Word (word : Array (Int))
  | Quoted (reader : Reader)
  deriving Repr, BEq

inductive Part where
  | Sign (ch : Int)
  | Data (value : Value)
  deriving Repr, BEq

end GeneratedTypes
