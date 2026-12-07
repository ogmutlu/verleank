import Spec

/-!
# Verified SAT solver implementation

Chronological backtracking search with conflict pruning (the "naive DPLL" skeleton without
unit propagation):

* Variables are assigned in index order; a partial assignment is an `Array Bool` whose entry `i`
  is the value of variable `i`, so `a.size` variables are assigned.
* Before branching, every clause is checked against the partial assignment. If some clause has
  all of its literals assigned and false, the whole subtree is refuted at once.
* When all `num_vars` variables are assigned without conflict, the assignment is a model
  (for well-formed CNFs every literal is then assigned).

`Proof.lean` proves soundness and completeness of this search against `Spec.lean`.
-/

namespace Impl

open GeneratedTypes

/-- `l` is assigned (its variable is below `a.size`) and false under the partial assignment `a`.
Literals with a negative variable are never true, so treating them as index `0` is harmless. -/
@[inline] def litFalse (a : Array Bool) (l : Lit) : Bool :=
  if h : l.var.toNat < a.size then a[l.var.toNat] == l.neg else false

/-- Some clause of `cnf` is falsified by the partial assignment `a`. -/
@[inline] def conflict (cnf : CNF) (a : Array Bool) : Bool :=
  cnf.clauses.any fun c => c.all (litFalse a)

/-- Backtracking search over the extensions of the partial assignment `a` up to size `n`. -/
def search (cnf : CNF) (n : Nat) (a : Array Bool) : SatResult :=
  if conflict cnf a then
    .Unsat
  else if a.size < n then
    match search cnf n (a.push false) with
    | .Sat model => .Sat model
    | .Unsat => search cnf n (a.push true)
  else
    .Sat a
termination_by n - a.size

/-- Top-level SAT solver entry point: returns `Sat model` or `Unsat`. -/
def solve_sat (cnf : CNF) : SatResult :=
  search cnf cnf.num_vars.toNat (Array.mkEmpty cnf.num_vars.toNat)

/-- FFI-exportable flat DIMACS entry point reusing the verified `solve_sat` solver. -/
def solve_dimacs (num_vars : Int) (dimacs : Array Int) : Array Int :=
  match solve_sat (Spec.decodeDimacs num_vars dimacs) with
  | .Unsat => #[0]
  | .Sat model => #[1] ++ model.map (fun b => if b then (1 : Int) else 0)

end Impl
