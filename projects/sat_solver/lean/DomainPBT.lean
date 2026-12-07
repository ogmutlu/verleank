import SpecCore.PBT
import GeneratedSpec
import Impl

/-!
Domain-specific Lean `Plausible` PBT checks for `sat_solver` (AGENT / USER-OWNED).
Never overwritten by `verleank sync`; run automatically by `lean/PBT.lean`.
-/

namespace DomainPBT

open SpecCore.PBT
open GeneratedTypes
open GeneratedSpec

/-- Build a well-formed CNF over `n + 1` variables from raw generated clauses. -/
def mkCnf (n : Nat) (raw : List (List (Nat × Bool))) : CNF :=
  let nv := n % 5 + 1
  { num_vars := nv
    clauses := (raw.map fun c => (c.map fun (v, neg) => ({ var := (v % nv : Nat), neg } : Lit)).toArray).toArray }

def isSat : SatResult → Bool
  | .Sat _ => true
  | .Unsat => false

/-- Small local `O(2^n)` Lean reference solver for Plausible differential testing. -/
private def bruteSearch (cnf : CNF) (n : Nat) (assign : Array Bool) : SatResult :=
  if assign.size < n then
    match bruteSearch cnf n (assign.push false) with
    | .Sat model => .Sat model
    | .Unsat => bruteSearch cnf n (assign.push true)
  else if eval_cnf cnf assign then
    .Sat assign
  else
    .Unsat
termination_by n - assign.size

private def bruteSat (cnf : CNF) : SatResult :=
  bruteSearch cnf cnf.num_vars.toNat #[]

/-- Decidable contract-and-status relation: `Sat` models are checked directly; the status must
agree with the brute-force reference (which makes `Unsat` answers complete). -/
def contractAndStatus (cnf : CNF) (res : SatResult) : Bool :=
  let statusOk := isSat res == isSat (bruteSat cnf)
  match res with
  | .Sat model => statusOk && decide ((model.size : Int) = cnf.num_vars) && eval_cnf cnf model
  | .Unsat => statusOk

/-- Wrong solver used to check that the PBT relation rejects mutants. -/
def alwaysUnsat (_ : CNF) : SatResult := .Unsat

def checks : List (IO Bool) := [
  checkPropIO "solve_sat: valid_cnf on generated inputs"
    (∀ (n : Nat) (raw : List (List (Nat × Bool))), valid_cnf (mkCnf n raw) = true),
  checkPropIO "solve_sat: contract_and_status vs bruteSat"
    (∀ (n : Nat) (raw : List (List (Nat × Bool))),
      contractAndStatus (mkCnf n raw) (Impl.solve_sat (mkCnf n raw)) = true),
  expectFailsIO "mutant always-Unsat rejected"
    (∀ (n : Nat) (raw : List (List (Nat × Bool))),
      contractAndStatus (mkCnf n raw) (alwaysUnsat (mkCnf n raw)) = true)
]

end DomainPBT
