"""Realistic Project Spec: Verified SAT Solver (`pyspec`).

Minimal, audit-first Trusted Computing Base (TCB):
1. Explicit frozen ADTs (`Lit`, `CNF`, `SatResult = Sat | Unsat`).
2. Executable CNF semantics (`valid_cnf`, `eval_lit`, `eval_clause`, `eval_cnf`).
3. Single declarative ground-truth contract (`valid_sat_result`) on `solve_sat(...)`.
4. Super-dumb total `O(2^n)` executable `brute_force_sat` oracle for Python PBT.

All algorithmic details (naive DPLL, trail-based backtracking, propagation, heuristics)
live downstream in Lean `Impl.lean` / `Proof.lean`, free to pick any valid model.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TypeAlias

from pyspec import PropLike, ensures, forall, implies, requires, spec, variant


# ---------------------------------------------------------------------------
# 1. Core Data Structures (Frozen ADTs — zero `None` overloading)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Lit:
    """Boolean literal over 0-based variable index `var`, negated iff `neg` is True."""

    var: int
    neg: bool


@dataclass(frozen=True)
class CNF:
    """Conjunctive Normal Form formula over variables `0 .. num_vars - 1`."""

    num_vars: int
    clauses: list[list[Lit]]


@dataclass(frozen=True)
class Sat:
    """Formula is satisfiable, witnessed by total assignment `model`."""

    model: list[bool]


@dataclass(frozen=True)
class Unsat:
    """Formula has no satisfying total assignment."""


SatResult: TypeAlias = Sat | Unsat


# ---------------------------------------------------------------------------
# 2. Pure Executable CNF Semantics (Ground-Truth Definitions)
# ---------------------------------------------------------------------------


@spec
def valid_cnf(cnf: CNF) -> bool:
    """All variable indices in `cnf` lie in `[0, cnf.num_vars)`."""
    if cnf.num_vars < 0:
        return False
    for clause in cnf.clauses:
        for lit in clause:
            if lit.var < 0 or lit.var >= cnf.num_vars:
                return False
    return True


@spec
def eval_lit(lit: Lit, assign: list[bool]) -> bool:
    """Evaluate a single literal under a total Boolean assignment."""
    if lit.var < 0 or lit.var >= len(assign):
        return False
    val: bool = assign[lit.var]
    if lit.neg:
        return not val
    return val


@spec
def eval_clause(clause: list[Lit], assign: list[bool]) -> bool:
    """A clause (disjunction) is satisfied iff at least one literal is True."""
    for lit in clause:
        if eval_lit(lit, assign):
            return True
    return False


@spec
def eval_cnf(cnf: CNF, assign: list[bool]) -> bool:
    """A CNF formula (conjunction) is satisfied iff every clause is satisfied."""
    for clause in cnf.clauses:
        if not eval_clause(clause, assign):
            return False
    return True


# ---------------------------------------------------------------------------
# 3. Declarative Ground-Truth Contract
# ---------------------------------------------------------------------------


@spec
def valid_sat_result(cnf: CNF, res: SatResult) -> PropLike:
    """Top-level SAT contract: sound witness on `Sat`, complete refutation on `Unsat`."""
    match res:
        case Sat(model):
            return len(model) == cnf.num_vars and eval_cnf(cnf, model)
        case Unsat():
            return forall(
                list[bool],
                lambda a: implies(len(a) == cnf.num_vars, not eval_cnf(cnf, a)),
            )


@requires(lambda cnf: valid_cnf(cnf), label="valid_cnf")
@ensures(lambda cnf, res: valid_sat_result(cnf, res), label="sat_sound_and_complete")
def solve_sat(cnf: CNF) -> SatResult:
    """Top-level SAT solver entry point: returns `Sat(model)` or `Unsat()`."""
    ...


# ---------------------------------------------------------------------------
# 4. Super-Dumb Executable `O(2^n)` Brute-Force Oracle (for Python PBT)
# ---------------------------------------------------------------------------


def _search_brute(cnf: CNF, assign: list[bool]) -> SatResult:
    """Exhaustively enumerate all `2^(num_vars - len(assign))` assignments."""
    variant(cnf.num_vars - len(assign))
    if len(assign) >= cnf.num_vars:
        if eval_cnf(cnf, assign):
            return Sat(assign.copy())
        return Unsat()

    left: list[bool] = assign.copy()
    left.append(False)
    match _search_brute(cnf, left):
        case Sat(model):
            return Sat(model)
        case Unsat():
            right: list[bool] = assign.copy()
            right.append(True)
            return _search_brute(cnf, right)


@requires(lambda cnf: valid_cnf(cnf), label="valid_cnf")
@ensures(lambda cnf, res: valid_sat_result(cnf, res), label="brute_sound_and_complete")
def brute_force_sat(cnf: CNF) -> SatResult:
    """Super-dumb O(2^n) executable SAT oracle for small-formula Python PBT."""
    return _search_brute(cnf, [])
