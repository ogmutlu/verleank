import SpecCore
import GeneratedTypes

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

set_option autoImplicit false

namespace GeneratedSpec

open SpecCore GeneratedTypes

/-- All variable indices in `cnf` lie in `[0, cnf.num_vars)`. -/
def valid_cnf (cnf : CNF) : Bool := Id.run do
  if (decide (((cnf).num_vars) < ((0 : Int)))) then
    return false
  for clause in (cnf).clauses do
    for lit in clause do
      if ((decide (((lit).var) < ((0 : Int)))) || (decide (((lit).var) ≥ ((cnf).num_vars)))) then
        return false
  return true

/-- Evaluate a single literal under a total Boolean assignment. -/
def eval_lit (lit : Lit) (assign : Array (Bool)) : Bool := Id.run do
  if «index bounds» : ((decide (((lit).var) < ((0 : Int)))) || (decide (((lit).var) ≥ (((assign).size : Int))))) then
    return false
  else
    let mut val := (((assign)[Int.toNat ((lit).var)]'(by grind)) : Bool)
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

/-- Valid 0-terminated DIMACS clause stream over 1-based variables `1 .. num_vars`. -/
def valid_dimacs (num_vars : Int) (dimacs : Array (Int)) : Bool := Id.run do
  if (decide ((num_vars) < ((0 : Int)))) then
    return false
  for x in dimacs do
    if ((decide ((x) < ((-(num_vars))))) || (decide ((x) > (num_vars)))) then
      return false
  return true

/-- Decode a 0-terminated DIMACS integer list (`+k` = var `k-1`, `-k` = `¬(k-1)`, `0` = end clause). -/
def decode_dimacs (num_vars : Int) (dimacs : Array (Int)) : CNF := Id.run do
  let mut clauses := (#[] : Array (Array (Lit)))
  let mut cur := (#[] : Array (Lit))
  for x in dimacs do
    if ((x) == ((0 : Int))) then
      clauses := ((clauses) ++ (#[cur]))
      cur := #[]
    else
      if (decide ((x) > ((0 : Int)))) then
        cur := ((cur) ++ (#[(Lit.mk ((x - (1 : Int))) (false))]))
      else
        cur := ((cur) ++ (#[(Lit.mk (((-(x)) - (1 : Int))) (true))]))
  if (decide ((((cur).size : Int)) > ((0 : Int)))) then
    clauses := ((clauses) ++ (#[cur]))
  return (CNF.mk (num_vars) (clauses))

/-- Encode `SatResult` as `[0]` (Unsat) or `[1, b0, b1, ...]` (Sat, 0/1 ints). -/
def encode_sat_result (res : SatResult) : Array (Int) := Id.run do
  match res with
  | SatResult.Unsat =>
    return #[(0 : Int)]
  | (SatResult.Sat (model)) =>
    return ((#[(1 : Int)]) ++ (((model).attach.map (fun ⟨b, _⟩ => (if b then (1 : Int) else (0 : Int))))))

/-- Decode `[0]` -> `Unsat()` or `[1, b0, ...]` -> `Sat([b0 != 0, ...])`. -/
def decode_sat_result (res : Array (Int)) : SatResult := Id.run do
  let mut head := ((if ((0 : Int)) < 0 then none else (res)[Int.toNat ((0 : Int))]?) : Option (Int))
  if (((head) == (none)) || ((head) == ((some ((0 : Int)))))) then
    return SatResult.Unsat
  return (SatResult.Sat (((((res).extract (Int.toNat ((1 : Int))) (Int.toNat (((res).size : Int))))).attach.map (fun ⟨x, _⟩ => ((x) != ((0 : Int)))))))

/-- Check canonical `[0]` or `[1, 0/1, ...]` result encoding. -/
def valid_dimacs_encoding (res : Array (Int)) : Bool := Id.run do
  let mut tag := ((-((1 : Int))) : Int)
  let mut seen := (false : Bool)
  for x in res do
    if (!(seen)) then
      if (((x) != ((0 : Int))) && ((x) != ((1 : Int)))) then
        return false
      tag := x
      seen := true
    else
      if ((tag) == ((0 : Int))) then
        return false
      if (((x) != ((0 : Int))) && ((x) != ((1 : Int)))) then
        return false
  return seen

/-- DIMACS contract: canonical encoding + `valid_sat_result` on the decoded CNF. -/
def valid_dimacs_result (num_vars : Int) (dimacs : Array (Int)) (res : Array (Int)) : Prop :=
  (((((valid_dimacs_encoding (res))) = (true))) ∧ ((valid_sat_result ((decode_dimacs (num_vars) (dimacs))) ((decode_sat_result (res))))))

def solve_dimacs_pre (num_vars : Int) (dimacs : Array (Int)) : Prop :=
  (((valid_dimacs (num_vars) (dimacs))) = (true))

/-- FFI-exportable DIMACS SAT solver returning `[0]` (Unsat) or `[1, b0, ..., b_{n-1}]` (Sat). -/
def solve_dimacs_post (num_vars : Int) (dimacs : Array (Int)) (res : Array (Int)) : Prop :=
  (valid_dimacs_result (num_vars) (dimacs) (res))

end GeneratedSpec
