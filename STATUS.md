# STATUS.md — Antigravity Progress & Handoff State

* **Active Phase:** Phase 1 **COMPLETE** — Ready for Phase 2 (Strict Python Front End, `pyspec`, `py2lean`, Hypothesis PBT)
* **Pinned Toolchain:** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`)
* **Pinned `Plausible`:** `leanprover-community/plausible` @ `v4.36.0` (`054b228ce0ac61d767c6e71ba73a24728f191b72`)
* **Last Verification Gate Run:** PASS (`./scripts/verify_lean.sh`, exit code `0`)

---

## Phase 1 Checklist

### Infrastructure & Smoke Test
- [x] `lean/lean-toolchain` pinned to `leanprover/lean4:v4.36.0`
- [x] `lean/lakefile.toml` initialized with `v4.36.0`-compatible `Plausible` + `testDriver = "pbt_tests"`
- [x] Smoke test passed (`experimental.vcgen`, `experimental.intrinsic`, `grind`, `Plausible`, `lean_verify`, `lake check`, `lake test`)
- [x] Verified options and `Plausible` revision recorded in `AGENTS.md`
- [x] `scripts/verify_lean.sh` created (13 lines, executable: `SpecCore` import boundary + `lake build` + `lake check` + `lake test`)

### `SpecCore` (Standalone Lean 4 — Zero `PyCompat` Imports)
- [x] `SpecCore/Order.lean` (`Sorted`, `SortedRange`, `StrictlySorted`, `StrictlySortedRange`, `Partitioned` + `Decidable` + lemmas)
- [x] `SpecCore/Bag.lean` (`Perm`, `BagEq`, `AllUnique`, `SameElems` + `Decidable` + `swap` lemmas)
- [x] `SpecCore/Frame.lean` (`EqOutside`, `SameSize` + `Decidable` + `set`/`swap` frame lemmas)
- [x] `SpecCore/Aggregate.lean` (`SumRange`, `MinRange`, `MaxRange`, `CountP`, `IsMinInRange`, `IsMaxInRange` + `Decidable` + range lemmas)
- [x] `SpecCore/Search.lean` (`ExistsInRange`, `ForallInRange`, `FirstIndexOf` + `Decidable` + iff characterizations)
- [x] `SpecCore/Refine.lean` (`Refines`, `RefinesId`, `id_run_of_triple`, `FitsUInt64`, fixed-width `UInt64` <-> `Int` lemmas)
- [x] `SpecCore/PBT.lean` (`Plausible` `IO` runners `checkPropIO`, `expectFailsIO`, `runSuite`)

### `PyCompat` (Thin Python Semantic Shim)
- [x] `PyCompat/Error.lean` (`PyError`, `DecidableEq (Except PyError α)`)
- [x] `PyCompat/Ops.lean` (`pyDiv`, `pyMod` via `Int.fdiv`/`Int.fmod`, `pyNormIdx`, `pyGet`, `pySet`, `clampSliceBound`, `pySlice`)
- [x] `PyCompat/Specs.lean` (`@[spec]` Hoare triples for `vcgen`, `except_ok_of_triple`, algebraic lemmas)

### Phase 1 Benchmarks

| Benchmark | Mode | Uses `PyCompat`? | `Spec.lean` | `Impl` + `Proof` | `Plausible` | `lean_verify` |
|---|---|---|---|---|---|---|
| `isqrt` | Contract | No | [x] | [x] | [x] | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `binary_search` | Refinement | No | [x] | [x] | [x] | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `sort` | Contract (`Sorted` + `Perm`) | No | [x] | [x] | [x] | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `prefix_sums` | Refinement (`Aggregate`) | No | [x] | [x] | [x] | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `py_div_indexing` | Refinement (`UInt64` + `PyCompat`) | Yes | [x] | [x] | [x] | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `graph_reachability` | Inductive `Prop` | No | [x] | [x] | [x] | [x] (`propext`, `Classical.choice`, `Quot.sound`) |

---

## Verification Output Log

### `lean_verify` Audit (All Benchmark Theorems)
* `Benchmarks.ISqrt.isqrt_correct` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.BinarySearch.binarySearch_correct` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.BinarySearch.binarySearch_refines` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.Sort.sort_correct` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.PrefixSums.prefixSums_correct` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.PrefixSums.maxWindowSum_correct` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.PrefixSums.maxWindowSum_refines` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.PyDivIndexing.pyTransform_correct` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.PyDivIndexing.pyTransform_refines` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`
* `Benchmarks.GraphReachability.reach_correct` — `trust: "standard"`, axioms: `[propext, Classical.choice, Quot.sound]`, warnings: `[]`

### `./scripts/verify_lean.sh` Output (Exit Code `0`)
```text
Build completed successfully (64 jobs).
Resolving dependencies
Building and exporting
Running Lean default kernel on solution
Lean default kernel accepts the solution
Uses axioms: Classical.choice, propext, Quot.sound
[PASS] SpecCore.Order: qsort produces Sorted
[PASS] SpecCore.Bag: qsort preserves Perm
[PASS] SpecCore.Frame: EqOutside after set
[PASS] SpecCore.Aggregate: SumRange split identity
[PASS] SpecCore.Aggregate: MaxRange matches IsMaxInRange
[PASS] SpecCore.Search: FirstIndexOf matches ExistsInRange
[PASS] PyCompat: pyDiv/pyMod Euclidean identity (a = b * q + r)
[PASS] PyCompat: pyGet(-1) returns last element
[PASS] PyCompat: pySlice length bounded by input size
[PASS] ISqrt: isqrtImpl satisfies isqrtPost
[PASS] ISqrt: off-by-one mutant rejected by isqrtPost (mutant rejected)
[PASS] BinarySearch: binarySearchImpl refines linearSearchSpec on sorted arrays
[PASS] BinarySearch: wrong constant mutant rejected (mutant rejected)
[PASS] Sort: sortImpl satisfies sortPost (Sorted ∧ Perm)
[PASS] Sort: identity mutant rejected by sortPost (mutant rejected)
[PASS] Sort: empty-array mutant rejected by Perm (mutant rejected)
[PASS] PrefixSums: prefixSumsImpl refines prefixSumsSpec
[PASS] PrefixSums: maxWindowSumImpl refines maxWindowSumSpec
[PASS] PyDivIndexing: fastTransformImpl refines pyTransformSpec on valid inputs
[PASS] PyDivIndexing: empty array raises IndexError
[PASS] PyDivIndexing: zero divisor raises ZeroDivisionError
[PASS] GraphReachability: reflexivity on valid vertices
[PASS] GraphReachability: direct edge implies reachability
[PASS] GraphReachability: two-hop path implies reachability (transitivity)
[PASS] GraphReachability: disconnected vertices return false

PBT Summary: 25 passed, 0 failed.
```

---

## Next Agent Starting Point (Phase 2)
1. Initialize `python/` (`pyproject.toml`, `pyspec/`, `tests/`) with `pytest`, `hypothesis`, and `pyright` or `mypy --strict`; update Section 1 of `AGENTS.md` with the Python test command.
2. Implement `pyspec/predicates.py` (1-to-1 executable Python mirror of `SpecCore`: `sorted_list`, `sorted_range`, `strictly_sorted`, `partitioned`, `perm`, `all_unique`, `same_elems`, `eq_outside`, `sum_range`, `min_range`, `max_range`, `count_p`, `first_index_of`), `pyspec/logic.py` (`Prop`, typed `forall`/`exists`/`implies`/`iff`), and `pyspec/decorators.py` (`@requires`, `@ensures`, `@spec`, `@inductive`, `@rule`, `@lean_spec`, `@strategy`).
3. Implement `pyspec/checker.py`: Stage 1 (`pyright`/`mypy --strict`) + Stage 2 conservative AST checker (no-aliasing/single-ownership on mutable `list`/`dict`, banning `Any`/`cast`/`eval`/`exec`/mutable globals/`int`-`bool` conflation, strict positivity for `@inductive`, effect inference for `Except PyError`).
4. Implement deterministic `pyspec/transpiler.py` (`py2lean`) emitting Lean 4 targeting `SpecCore` (+ `PyCompat` only when Python ops/errors are used), preserving docstrings and matching the Lean signatures established in Phase 1.
5. Implement `pyspec/pbt.py` (Hypothesis pre-verification naive spec checks + skipped-`Prop` reporting) and `python/tests/{test_checker.py, test_pbt.py, test_differential.py}` (fuzzing CPython vs. Lean `#eval` on edge cases like negative `//`/`%`, negative indices, and slices), then round-trip all 6 Phase 1 benchmarks from `.py` specs against the Phase 1 Lean implementations/proofs.
