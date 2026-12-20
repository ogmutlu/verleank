import SpecCore

/-!
Benchmark 6 (Python spec): Graph reachability via non-executable `@inductive` predicate.
-/

set_option autoImplicit false

namespace GeneratedSpecs.GraphReachability

open SpecCore

/-- Directed graph represented as an adjacency list. -/
structure Graph where
  adj : Array (Array (Int))
  deriving Repr, DecidableEq

/-- Directed edge `(u, v)` exists in `g`. -/
def has_edge (g : Graph) (u : Int) (v : Int) : Prop :=
  (((((0 : Int)) ≤ (u))) ∧ (((u) < ((((g).adj).size : Int)))) ∧ (((v) ∈ ((((g).adj)[Int.toNat (u)]!)))))

/-- Non-executable reflexive-transitive reachability relation. -/
inductive reachable : Graph → Int → Int → Prop where
  | refl (g : Graph) (u : Int) : ((reachable (g) (u) (u)))
  | step (g : Graph) (u : Int) (w : Int) (v : Int) : ((has_edge (g) (u) (w))) → ((reachable (g) (w) (v))) → ((reachable (g) (u) (v)))

def reach_pre (g : Graph) (src : Int) (dst : Int) : Prop :=
  (((((0 : Int)) ≤ (src))) ∧ (((src) < ((((g).adj).size : Int)))) ∧ ((((0 : Int)) ≤ (dst))) ∧ (((dst) < ((((g).adj).size : Int)))))

/-- Decide whether `dst` is reachable from `src` in directed graph `g`. -/
def reach_post (g : Graph) (src : Int) (dst : Int) (res : Bool) : Prop :=
  ((((res) = (true))) ↔ ((reachable (g) (src) (dst))))

end GeneratedSpecs.GraphReachability
