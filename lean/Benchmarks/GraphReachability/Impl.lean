import Std.WP
import SpecCore
import Benchmarks.GraphReachability.Spec

/-!
# Benchmark 6: Graph Reachability — Verified `O(V + E)` DFS Implementation

Computes reachability from `src` to `dst` using an in-place `Array Bool` visited table
and explicit `Array Nat` worklist stack with a linear `Nat` termination measure.
-/

set_option experimental.intrinsic true

namespace Benchmarks.GraphReachability

open SpecCore

/-- Number of unvisited (`false`) vertices in `visited`. -/
def unvisitedCount (visited : Array Bool) : Nat :=
  CountP (fun b => b == false) visited 0 visited.size

/-- Explore all outgoing `neighbors`, marking newly discovered nodes visited and pushing them. -/
def expandNodeM (neighbors : Array Nat) (visited : Array Bool) (worklist : Array Nat) :
    Id (Array Bool × Array Nat) := do
  let mut vis := visited
  let mut wl := worklist
  let mut j := 0
  while j < neighbors.size
    decreasing neighbors.size - j
  do
    if hj : j < neighbors.size then
      let w := neighbors[j]
      if hw : w < vis.size then
        if !vis[w] then
          vis := vis.set w true hw
          wl := wl.push w
    j := j + 1
  return (vis, wl)

/-- `O(V + E)` DFS reachability check from `src` to `dst`. -/
def reachImplM (g : Graph) (src dst : Nat) : Id Bool := do
  if hpre : src < g.adj.size ∧ dst < g.adj.size then
    let mut visited := Array.replicate g.adj.size false
    visited := visited.set src true (by simp [visited, hpre.1])
    let mut worklist : Array Nat := #[src]
    while !worklist.isEmpty
      decreasing 2 * unvisitedCount visited + worklist.size
    do
      if hwl : 0 < worklist.size then
        let u := worklist[worklist.size - 1]
        worklist := worklist.pop
        if hu : u < g.adj.size then
          let next ← expandNodeM g.adj[u] visited worklist
          visited := next.1
          worklist := next.2
    if hdst : dst < visited.size then
      return visited[dst]
    else
      return false
  else
    return false

/-- Pure entry point for `O(V + E)` graph reachability. -/
def reachImpl (g : Graph) (src dst : Nat) : Bool :=
  (reachImplM g src dst).run

end Benchmarks.GraphReachability
