"""Benchmark 6 (Python spec): Graph reachability via non-executable `@inductive` predicate."""

from dataclasses import dataclass

from pyspec.decorators import ensures, inductive, requires, rule, spec
from pyspec.logic import Prop, PropLike, iff, implies


@dataclass(frozen=True)
class Graph:
    """Directed graph represented as an adjacency list."""

    adj: list[list[int]]


@spec
def has_edge(g: Graph, u: int, v: int) -> PropLike:
    """Directed edge `(u, v)` exists in `g`."""
    return 0 <= u and u < len(g.adj) and v in g.adj[u]


@inductive
def reachable(g: Graph, u: int, v: int) -> Prop:
    """Non-executable reflexive-transitive reachability relation."""

    @rule
    def refl(g: Graph, u: int) -> Prop:
        return reachable(g, u, u)

    @rule
    def step(g: Graph, u: int, w: int, v: int) -> Prop:
        return implies(has_edge(g, u, w) & reachable(g, w, v), reachable(g, u, v))


@requires(
    lambda g, src, dst: 0 <= src and src < len(g.adj) and 0 <= dst and dst < len(g.adj),
    label="valid_vertices",
)
@ensures(
    lambda g, src, dst, res: iff(res == True, reachable(g, src, dst)),
    label="decides_reachable",
)
def reach(g: Graph, src: int, dst: int) -> bool:
    """Decide whether `dst` is reachable from `src` in directed graph `g`."""
    ...
