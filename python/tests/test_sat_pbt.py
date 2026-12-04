"""Step 0: Python Hypothesis PBT validating `brute_force_sat` against the SAT specs.

Exercises:
1. `pyspec.pbt.check_function` on `sat_solver.brute_force_sat`: verifies `@requires(valid_cnf)`
   executes, `Sat(model)` branches directly check `valid_sat_result`, and `Unsat()` branches
   transparently report the universal `Prop` quantifier.
2. Full soundness & completeness PBT across 300 generated CNFs (`num_vars` in `0..7`):
   - `Sat(model)` => `len(model) == cnf.num_vars` and `eval_cnf(cnf, model)` is True.
   - `Unsat()` => exhaustively checks ALL `2^num_vars` assignments satisfy `not eval_cnf(cnf, a)`.
3. Targeted edge cases (0 vars, empty CNF, empty clause, tautology, unit conflict, PHP(3,2)).
4. Negative mutation checks proving the spec oracle catches both false-Sat and false-Unsat bugs.
"""

from __future__ import annotations

import itertools

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st
from hypothesis.strategies import SearchStrategy

from benchmarks.sat_solver import (
    CNF,
    Lit,
    Sat,
    SatResult,
    Unsat,
    brute_force_sat,
    eval_cnf,
    valid_cnf,
    valid_sat_result,
)
from pyspec.pbt import check_function


@st.composite
def valid_cnf_strategy(
    draw: st.DrawFn,
    *,
    min_vars: int = 0,
    max_vars: int = 7,
    max_clauses: int = 16,
    max_clause_len: int = 4,
) -> CNF:
    """Generate well-formed CNF formulas (`valid_cnf(cnf) == True`), including edge cases."""
    num_vars = draw(st.integers(min_value=min_vars, max_value=max_vars))
    if num_vars == 0:
        # Either empty CNF (trivially SAT with []) or contains empty clause(s) (trivially UNSAT)
        num_empty = draw(st.integers(min_value=0, max_value=2))
        return CNF(num_vars=0, clauses=[[] for _ in range(num_empty)])

    lit_strat = st.builds(
        Lit,
        var=st.integers(min_value=0, max_value=num_vars - 1),
        neg=st.booleans(),
    )
    clause_strat = st.lists(lit_strat, min_size=0, max_size=max_clause_len)
    clauses = draw(st.lists(clause_strat, min_size=0, max_size=max_clauses))
    return CNF(num_vars=num_vars, clauses=clauses)


def _check_full_sat_spec(cnf: CNF, res: SatResult) -> None:
    """Decide the full `valid_sat_result` ground truth for small `cnf.num_vars`."""
    assert valid_cnf(cnf)
    match res:
        case Sat(model):
            assert len(model) == cnf.num_vars
            assert eval_cnf(cnf, model) is True
            assert valid_sat_result(cnf, res) is True
        case Unsat():
            for bits in itertools.product((False, True), repeat=cnf.num_vars):
                assert eval_cnf(cnf, list(bits)) is False, (
                    f"UNSAT claim refuted by model {list(bits)!r} for {cnf!r}"
                )


def test_pyspec_check_function_on_brute_force_sat() -> None:
    """`pyspec.pbt.check_function` checks `Sat` branches and reports `Unsat` Prop quantifier."""
    cnf_strat: SearchStrategy[CNF] = valid_cnf_strategy(min_vars=0, max_vars=6, max_clauses=12)
    report = check_function(
        brute_force_sat,
        max_examples=200,
        strategies={"cnf": cnf_strat},
    )
    assert report.passed, report.failure_message
    assert report.examples_tested == 200
    assert report.executed_requires == 1
    # `Sat(model)` returns a `bool` from `valid_sat_result` (executed), while `Unsat()` returns
    # a universal `Prop` quantifier (explicitly reported as skipped by `check_function`).
    assert report.executed_ensures == 1
    assert report.skipped_prop_ensures == ["brute_sound_and_complete"]


def test_pbt_brute_force_sat_sound_and_complete_exhaustive() -> None:
    """Fuzz 300 random CNFs (0..7 vars) and verify BOTH Sat soundness and Unsat completeness."""
    sat_seen = 0
    unsat_seen = 0

    @settings(
        max_examples=300,
        derandomize=True,
        database=None,
        suppress_health_check=[HealthCheck.too_slow],
    )
    @given(cnf=valid_cnf_strategy(min_vars=0, max_vars=7, max_clauses=16, max_clause_len=4))
    def _run(cnf: CNF) -> None:
        nonlocal sat_seen, unsat_seen
        res = brute_force_sat(cnf)
        _check_full_sat_spec(cnf, res)
        match res:
            case Sat(_):
                sat_seen += 1
            case Unsat():
                unsat_seen += 1

    _run()
    # Guard against vacuous fuzzing: both Sat and Unsat outcomes must occur heavily.
    assert sat_seen >= 50, f"Expected >= 50 SAT cases, saw only {sat_seen}"
    assert unsat_seen >= 50, f"Expected >= 50 UNSAT cases, saw only {unsat_seen}"


def test_brute_force_sat_known_edge_cases_and_pigeonhole() -> None:
    """Explicit edge cases: empty formula, empty clause, units, tautology, PHP(3, 2), 3-SAT."""
    # 0 vars, 0 clauses -> trivially SAT with []
    c_empty_0 = CNF(num_vars=0, clauses=[])
    r0 = brute_force_sat(c_empty_0)
    assert r0 == Sat([])
    _check_full_sat_spec(c_empty_0, r0)

    # 3 vars, 0 clauses -> SAT with 3-element model
    c_empty_3 = CNF(num_vars=3, clauses=[])
    r3 = brute_force_sat(c_empty_3)
    assert isinstance(r3, Sat) and len(r3.model) == 3
    _check_full_sat_spec(c_empty_3, r3)

    # Empty clause -> immediately UNSAT
    c_empty_clause = CNF(num_vars=2, clauses=[[Lit(0, False)], []])
    r_ec = brute_force_sat(c_empty_clause)
    assert r_ec == Unsat()
    _check_full_sat_spec(c_empty_clause, r_ec)

    # Tautological clause (x0 v ~x0) -> SAT
    c_taut = CNF(num_vars=1, clauses=[[Lit(0, False), Lit(0, True)]])
    r_taut = brute_force_sat(c_taut)
    assert isinstance(r_taut, Sat)
    _check_full_sat_spec(c_taut, r_taut)

    # Contradictory unit clauses (x0) & (~x0) -> UNSAT
    c_contra = CNF(num_vars=1, clauses=[[Lit(0, False)], [Lit(0, True)]])
    r_contra = brute_force_sat(c_contra)
    assert r_contra == Unsat()
    _check_full_sat_spec(c_contra, r_contra)

    # Pigeonhole Principle PHP(3, 2): 3 pigeons, 2 holes (vars p_{i,j} = 2*i + j) -> UNSAT
    php_clauses: list[list[Lit]] = [
        # Each pigeon i in {0, 1, 2} must be in hole 0 or hole 1
        [Lit(0, False), Lit(1, False)],
        [Lit(2, False), Lit(3, False)],
        [Lit(4, False), Lit(5, False)],
        # No two pigeons share hole 0
        [Lit(0, True), Lit(2, True)],
        [Lit(0, True), Lit(4, True)],
        [Lit(2, True), Lit(4, True)],
        # No two pigeons share hole 1
        [Lit(1, True), Lit(3, True)],
        [Lit(1, True), Lit(5, True)],
        [Lit(3, True), Lit(5, True)],
    ]
    c_php = CNF(num_vars=6, clauses=php_clauses)
    r_php = brute_force_sat(c_php)
    assert r_php == Unsat()
    _check_full_sat_spec(c_php, r_php)

    # Unique-model 3-var formula forcing [False, True, True]
    c_unique = CNF(
        num_vars=3,
        clauses=[
            [Lit(0, True)],
            [Lit(0, False), Lit(1, False)],
            [Lit(1, True), Lit(2, False)],
        ],
    )
    r_uniq = brute_force_sat(c_unique)
    assert r_uniq == Sat([False, True, True])
    _check_full_sat_spec(c_unique, r_uniq)


def test_spec_oracle_catches_buggy_solvers() -> None:
    """Mutation test: verify `_check_full_sat_spec` rejects false-Sat and false-Unsat bugs."""
    sat_cnf = CNF(num_vars=2, clauses=[[Lit(0, False), Lit(1, True)]])
    unsat_cnf = CNF(num_vars=1, clauses=[[Lit(0, False)], [Lit(0, True)]])

    # False-Unsat on a satisfiable formula MUST fail
    with pytest.raises(AssertionError, match="UNSAT claim refuted"):
        _check_full_sat_spec(sat_cnf, Unsat())

    # False-Sat (wrong model) on an unsatisfiable formula MUST fail
    with pytest.raises(AssertionError):
        _check_full_sat_spec(unsat_cnf, Sat([True]))

    # Wrong model length MUST fail
    with pytest.raises(AssertionError):
        _check_full_sat_spec(sat_cnf, Sat([True]))
