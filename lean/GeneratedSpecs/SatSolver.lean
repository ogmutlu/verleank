import SpecCore

/-!
Realistic Project Spec: Verified SAT Solver (`pyspec`).

Minimal, audit-first Trusted Computing Base (TCB):
1. Explicit frozen ADTs (`Lit`, `CNF`, `SatResult = Sat | Unsat`).
2. Executable CNF semantics (`valid_cnf`, `eval_lit`, `eval_clause`, `eval_cnf`).
3. Single declarative ground-truth contract (`valid_sat_result`) on `solve_sat(...)`.
4. Super-dumb total `O(2^n)` executable `brute_force_sat` oracle for Python PBT.

All algorithmic details (naive DPLL, trail-based backtracking, propagation, heuristics)
live downstream in Lean `Impl.lean` / `Proof.lean`, free to pick any valid model.
-/

namespace GeneratedSpecs.SatSolver

open SpecCore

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

/-- All variable indices in `cnf` lie in `[0, cnf.num_vars)`. -/
def valid_cnf (cnf : CNF) : Bool := Id.run do
  if (decide (((cnf).num_vars) < (0))) then
    return false
  for clause in (cnf).clauses do
    for lit in clause do
      if ((decide (((lit).var) < (0))) || (decide (((lit).var) ≥ ((cnf).num_vars)))) then
        return false
  return true

/-- Evaluate a single literal under a total Boolean assignment. -/
def eval_lit (lit : Lit) (assign : Array (Bool)) : Bool := Id.run do
  if «pyverean bounds» : ((decide (((lit).var) < (0))) || (decide (((lit).var) ≥ (((assign).size : Int))))) then
    return false
  else
    let mut val := ((((assign)[Int.toNat ((lit).var)]?).get (by have hi : Int.toNat ((lit).var) < (assign).size := (by simp_all only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega); simp [hi])) : Bool)
    if (lit).neg then
      return (!(val))
    return val

/-- A clause (disjunction) is satisfied iff at least one literal is True. -/
def eval_clause (clause : Array (Lit)) (assign : Array (Bool)) : Bool := Id.run do
  for lit in clause do
    if (eval_lit (lit) (assign)) then
      return true
  return false

/-- A CNF formula (conjunction) is satisfied iff every clause is satisfied. -/
def eval_cnf (cnf : CNF) (assign : Array (Bool)) : Bool := Id.run do
  for clause in (cnf).clauses do
    if (!((eval_clause (clause) (assign)))) then
      return false
  return true

/-- Top-level SAT contract: sound witness on `Sat`, complete refutation on `Unsat`. -/
def valid_sat_result (cnf : CNF) (res : SatResult) : Prop :=
  (match res with
  | (SatResult.Sat (model)) =>
    ((((((model).size : Int)) = ((cnf).num_vars))) ∧ ((((eval_cnf (cnf) (model))) = (true))))
  | SatResult.Unsat =>
    (∀ (a : Array (Bool)), ((((((a).size : Int)) = ((cnf).num_vars))) → ((¬ ((((eval_cnf (cnf) (a))) = (true))))))))

def solve_sat_pre (cnf : CNF) : Prop :=
  (((valid_cnf (cnf))) = (true))

/-- Top-level SAT solver entry point: returns `Sat(model)` or `Unsat()`. -/
def solve_sat_post (cnf : CNF) (res : SatResult) : Prop :=
  (valid_sat_result (cnf) (res))

/-- Exhaustively enumerate all `2^(num_vars - len(assign))` assignments. -/
def _search_brute_spec (cnf : CNF) (assign : Array (Bool)) : SatResult := Id.run do
  if (decide ((((assign).size : Int)) ≥ ((cnf).num_vars))) then
    if (eval_cnf (cnf) (assign)) then
      return (SatResult.Sat (assign))
    return SatResult.Unsat
  let mut left := (assign : Array (Bool))
  left := left.push (false)
  match (_search_brute_spec (cnf) (left)) with
  | (SatResult.Sat (model)) =>
    return (SatResult.Sat (model))
  | SatResult.Unsat =>
    let mut right := (assign : Array (Bool))
    right := right.push (true)
    return (_search_brute_spec (cnf) (right))
termination_by Int.toNat (((cnf).num_vars - ((assign).size : Int)))
decreasing_by
  all_goals
    try simp only [decide_eq_true_eq] at *
    try simp only [Array.size_push] at *
    omega

def brute_force_sat_pre (cnf : CNF) : Prop :=
  (((valid_cnf (cnf))) = (true))

def brute_force_sat_post (cnf : CNF) (res : SatResult) : Prop :=
  (valid_sat_result (cnf) (res))

/-- Super-dumb O(2^n) executable SAT oracle for small-formula Python PBT. -/
def brute_force_sat_spec (cnf : CNF) : SatResult :=
  (_search_brute_spec (cnf) (#[]))

end GeneratedSpecs.SatSolver
