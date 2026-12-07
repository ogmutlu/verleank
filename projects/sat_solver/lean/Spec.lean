import GeneratedTypes

/-!
# Idiomatic SAT specification

Human-auditable, standalone Lean 4 specification (imports ONLY `GeneratedTypes`, never
`GeneratedSpec` or `SpecCore`):

* A CNF is *well formed* when `num_vars` is non-negative and every literal mentions a
  variable in `[0, num_vars)`.
* A literal is true under an assignment when its variable is a valid index and the stored value
  differs from the literal's negation flag.
* An assignment *satisfies* a CNF when every clause contains a true literal.
* `solve_sat` returns either a satisfying model of length `num_vars`, or `Unsat` when no
  assignment of length `num_vars` satisfies the CNF.
* `solve_dimacs` solves the 0-terminated DIMACS stream decoded by `decodeDimacs` and encodes
  the result as `#[0]` (`Unsat`) or `#[1] ++ model.map (0/1)` (`Sat`).

`SpecEquiv.lean` proves these definitions equivalent to `GeneratedSpec`.
-/

namespace Spec

open GeneratedTypes

/-- Every variable index is in `[0, cnf.num_vars)`. -/
def WellFormed (cnf : CNF) : Prop :=
  0 ≤ cnf.num_vars ∧ ∀ c ∈ cnf.clauses, ∀ l ∈ c, 0 ≤ l.var ∧ l.var < cnf.num_vars

/-- Literal `l` is true under `assign`. -/
def LitTrue (assign : Array Bool) (l : Lit) : Prop :=
  0 ≤ l.var ∧ assign[l.var.toNat]? = some (!l.neg)

/-- `assign` makes every clause of `cnf` contain a true literal. -/
def Satisfies (assign : Array Bool) (cnf : CNF) : Prop :=
  ∀ c ∈ cnf.clauses, ∃ l ∈ c, LitTrue assign l

def solve_sat_pre (cnf : CNF) : Prop :=
  WellFormed cnf

def solve_sat_post (cnf : CNF) (res : SatResult) : Prop :=
  match res with
  | .Sat model => (model.size : Int) = cnf.num_vars ∧ Satisfies model cnf
  | .Unsat => ∀ assign : Array Bool, (assign.size : Int) = cnf.num_vars → ¬ Satisfies assign cnf

/-- Every integer in a DIMACS clause stream lies in `[-num_vars, num_vars]`, with `0 ≤ num_vars`. -/
def WellFormedDimacs (num_vars : Int) (dimacs : Array Int) : Prop :=
  0 ≤ num_vars ∧ ∀ x ∈ dimacs, -num_vars ≤ x ∧ x ≤ num_vars

/-- Pure functional decoder for a 0-terminated DIMACS integer list. -/
def decodeDimacsGo (xs : List Int) (clauses : Array (Array Lit)) (cur : Array Lit) :
    Array (Array Lit) × Array Lit :=
  match xs with
  | [] => (clauses, cur)
  | x :: rest =>
    if x == 0 then
      decodeDimacsGo rest (clauses.push cur) #[]
    else if x > 0 then
      decodeDimacsGo rest clauses (cur.push ⟨x - 1, false⟩)
    else
      decodeDimacsGo rest clauses (cur.push ⟨-x - 1, true⟩)

/-- Decode a 0-terminated DIMACS clause stream into a `CNF`. -/
def decodeDimacs (num_vars : Int) (dimacs : Array Int) : CNF :=
  let (clauses, cur) := decodeDimacsGo dimacs.toList #[] #[]
  if cur.size > 0 then ⟨num_vars, clauses.push cur⟩ else ⟨num_vars, clauses⟩

def solve_dimacs_pre (num_vars : Int) (dimacs : Array Int) : Prop :=
  WellFormedDimacs num_vars dimacs

def solve_dimacs_post (num_vars : Int) (dimacs : Array Int) (res : Array Int) : Prop :=
  (res = #[0] ∧ solve_sat_post (decodeDimacs num_vars dimacs) .Unsat) ∨
  (∃ model : Array Bool,
    res = #[1] ++ model.map (fun b => if b then (1 : Int) else 0) ∧
    solve_sat_post (decodeDimacs num_vars dimacs) (.Sat model))

end Spec
