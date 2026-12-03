import SpecCore

/-!
# Benchmark 6: Graph Reachability — Read-Only Inductive Specification

Non-executable mathematical specification of directed graph reachability (`Reachable`)
as an `inductive ... : ... → Prop`, importing only `SpecCore` (zero `PyCompat`).
-/

namespace Benchmarks.GraphReachability

/-- Directed graph stored as an adjacency list (`adj[u]` lists outgoing neighbors of `u`). -/
structure Graph where
  adj : Array (Array Nat)
  deriving Repr

/-- Directed edge predicate: `v` appears in `g.adj[u]`. -/
def HasEdge (g : Graph) (u v : Nat) : Prop :=
  ∃ (h : u < g.adj.size), v ∈ g.adj[u]

/-- Non-executable reflexive-transitive reachability relation in `g`. -/
inductive Reachable (g : Graph) : Nat → Nat → Prop where
  | refl (u : Nat) : Reachable g u u
  | step {u w v : Nat} : HasEdge g u w → Reachable g w v → Reachable g u v

/-- Precondition: both source and destination vertices are valid node indices in `g`. -/
def reachPre (g : Graph) (src dst : Nat) : Prop :=
  src < g.adj.size ∧ dst < g.adj.size

/-- Postcondition: the Boolean result decides the non-executable `Reachable` relation. -/
def reachPost (g : Graph) (src dst : Nat) (res : Bool) : Prop :=
  res = true ↔ Reachable g src dst

instance instDecidableReachPre (g : Graph) (src dst : Nat) : Decidable (reachPre g src dst) :=
  inferInstanceAs (Decidable (src < g.adj.size ∧ dst < g.adj.size))

end Benchmarks.GraphReachability
