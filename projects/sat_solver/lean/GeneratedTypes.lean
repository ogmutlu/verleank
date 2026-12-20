/-!
Shared algebraic data types generated from `spec/spec.py` (LOCKED TCB).
-/

set_option autoImplicit false

namespace GeneratedTypes

/-- Boolean literal over 0-based variable index `var`, negated iff `neg` is True. -/
structure Lit where
  var : Int
  neg : Bool
  deriving Repr, DecidableEq

/-- Conjunctive Normal Form formula over variables `0 .. num_vars - 1`. -/
structure CNF where
  num_vars : Int
  clauses : Array (Array (Lit))
  deriving Repr, DecidableEq

inductive SatResult where
  | Sat (model : Array (Bool))
  | Unsat
  deriving Repr, BEq

end GeneratedTypes
