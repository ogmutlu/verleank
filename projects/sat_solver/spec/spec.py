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

from pyspec import (
    PropLike,
    ensures,
    forall,
    get_opt,
    implies,
    oracle,
    requires,
    slice_list,
    spec,
    strategy,
    target,
)

from hypothesis import strategies as st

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


@target
@strategy(
    cnf=st.integers(0, 5).flatmap(
        lambda n: st.builds(
            CNF,
            num_vars=st.just(n),
            clauses=st.lists(
                st.builds(list[Lit])
                if n == 0
                else st.lists(
                    st.builds(Lit, var=st.integers(0, n - 1), neg=st.booleans()),
                    max_size=4,
                ),
                max_size=8,
            ),
        )
    )
)
@requires(lambda cnf: valid_cnf(cnf), label="valid_cnf")
@ensures(lambda cnf, res: valid_sat_result(cnf, res), label="sat_sound_and_complete")
def solve_sat(cnf: CNF) -> SatResult:
    """Top-level SAT solver entry point: returns `Sat(model)` or `Unsat()`."""
    ...


# ---------------------------------------------------------------------------
# 4. Python-Only Executable `O(2^n)` Brute-Force Oracle (for Python PBT & --bench)
# ---------------------------------------------------------------------------


def _search_brute(cnf: CNF, assign: list[bool]) -> SatResult:
    """Exhaustively enumerate all `2^(num_vars - len(assign))` assignments (Python-only helper)."""
    if len(assign) >= cnf.num_vars:
        if eval_cnf(cnf, assign):
            return Sat(list(assign))
        return Unsat()

    assign.append(False)
    res = _search_brute(cnf, assign)
    if isinstance(res, Sat):
        return res
    assign.pop()
    assign.append(True)
    res2 = _search_brute(cnf, assign)
    assign.pop()
    return res2


@oracle(for_="solve_sat")
def brute_force_sat(cnf: CNF) -> SatResult:
    """Super-dumb O(2^n) Python-only SAT oracle for small-formula Hypothesis PBT."""
    return _search_brute(cnf, [])


# ---------------------------------------------------------------------------
# 5. Flat DIMACS FFI Wrapper (`list[int] -> list[int]` for native `.so` export)
# ---------------------------------------------------------------------------


@spec
def valid_dimacs(num_vars: int, dimacs: list[int]) -> bool:
    """Valid 0-terminated DIMACS clause stream over 1-based variables `1 .. num_vars`."""
    if num_vars < 0:
        return False
    for x in dimacs:
        if x < -num_vars or x > num_vars:
            return False
    return True


@spec
def decode_dimacs(num_vars: int, dimacs: list[int]) -> CNF:
    """Decode a 0-terminated DIMACS integer list (`+k` = var `k-1`, `-k` = `¬(k-1)`, `0` = end clause)."""
    clauses: list[list[Lit]] = []
    cur: list[Lit] = []
    for x in dimacs:
        if x == 0:
            clauses = clauses + [cur]
            cur = []
        elif x > 0:
            cur = cur + [Lit(x - 1, False)]
        else:
            cur = cur + [Lit(-x - 1, True)]
    if len(cur) > 0:
        clauses = clauses + [cur]
    return CNF(num_vars, clauses)


@spec
def encode_sat_result(res: SatResult) -> list[int]:
    """Encode `SatResult` as `[0]` (Unsat) or `[1, b0, b1, ...]` (Sat, 0/1 ints)."""
    match res:
        case Unsat():
            return [0]
        case Sat(model):
            return [1] + [1 if b else 0 for b in model]


@spec
def decode_sat_result(res: list[int]) -> SatResult:
    """Decode `[0]` -> `Unsat()` or `[1, b0, ...]` -> `Sat([b0 != 0, ...])`."""
    head: int | None = get_opt(res, 0)
    if head is None or head == 0:
        return Unsat()
    return Sat([x != 0 for x in slice_list(res, 1, len(res))])


@spec
def valid_dimacs_encoding(res: list[int]) -> bool:
    """Check canonical `[0]` or `[1, 0/1, ...]` result encoding."""
    tag: int = -1
    seen: bool = False
    for x in res:
        if not seen:
            if x != 0 and x != 1:
                return False
            tag = x
            seen = True
        else:
            if tag == 0:
                return False
            if x != 0 and x != 1:
                return False
    return seen


@spec
def valid_dimacs_result(num_vars: int, dimacs: list[int], res: list[int]) -> PropLike:
    """DIMACS contract: canonical encoding + `valid_sat_result` on the decoded CNF."""
    return valid_dimacs_encoding(res) and valid_sat_result(
        decode_dimacs(num_vars, dimacs), decode_sat_result(res)
    )


@target
@strategy(
    num_vars=st.integers(2, 5),
    dimacs=st.lists(st.integers(-2, 2), max_size=14),
)
@requires(lambda num_vars, dimacs: valid_dimacs(num_vars, dimacs), label="valid_dimacs")
@ensures(
    lambda num_vars, dimacs, res: valid_dimacs_result(num_vars, dimacs, res),
    label="dimacs_sound_and_complete",
)
def solve_dimacs(num_vars: int, dimacs: list[int]) -> list[int]:
    """FFI-exportable DIMACS SAT solver returning `[0]` (Unsat) or `[1, b0, ..., b_{n-1}]` (Sat)."""
    ...


@oracle(for_="solve_dimacs")
def brute_force_dimacs(num_vars: int, dimacs: list[int]) -> list[int]:
    """Python-only brute-force oracle for `solve_dimacs`."""
    return encode_sat_result(brute_force_sat(decode_dimacs(num_vars, dimacs)))

