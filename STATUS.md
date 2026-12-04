# STATUS.md — Antigravity Progress & Handoff State

* **Active Phase:** Phase 2.5 (Self-Hosted & Verified `TranspilerCore`) **COMPLETE** — Ready for Phase 3 (AI Optimization & Proof Loop in `agent/`)
* **Pinned Toolchain:** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`)
* **Pinned `Plausible`:** `leanprover-community/plausible` @ `v4.36.0` (`054b228ce0ac61d767c6e71ba73a24728f191b72`)
* **Python Environment:** `python/.venv` (Python 3.13.5, `ty 1.1.0`, `hypothesis 6.170.27`, `pytest 9.2.0`, optional `mypy 2.4.1`)
* **Last Verification Gate Runs:**
  * `./scripts/verify_lean.sh` — **PASS** (exit code `0`, 85 jobs, kernel accepted with `{Classical.choice, propext, Quot.sound}`, 25/25 `Plausible` PBT passed)
  * `python/.venv/bin/ty check --project python --error-on-warning python/pyspec python/scripts python/tests` — **PASS** (`All checks passed!`)
  * `python/.venv/bin/mypy --config-file python/pyproject.toml --follow-imports=silent python/pyspec python/scripts python/tests` — **PASS** (`Success: no issues found in 16 source files`)
  * `python/.venv/bin/pytest -v python/tests` — **PASS** (`69 passed, 0 failed, 0 skipped`: 55 unit/checker/PBT/round-trip + 4 CPython-vs-Lean `#eval` differential + 10 ADT/`match`/self-hosting/bootstrap differential tests)

---

## Phase 1 Checklist (COMPLETE)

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

## Phase 2 Checklist (COMPLETE)

### Strict Python Front End (`python/pyspec/`)
- [x] `python/pyproject.toml` + `python/pyspec/py.typed` (PEP 561) + `python/.venv` (`ty`, `hypothesis`, `pytest`, optional `mypy`)
- [x] `python/pyspec/logic.py` (`Prop`, `PropLike`, 1–5 arg overloaded typed `forall`/`exists`, `implies`, `iff`, `Multiset`, `MathSet`, `Seq`)
- [x] `python/pyspec/predicates.py` (1-to-1 executable Python mirror of all `SpecCore` predicates and aggregates)
- [x] `python/pyspec/decorators.py` (`@requires`, `@ensures`, `@spec`, `@inductive`, `@rule`, `@lean_spec`, `@strategy`, `invariant`, `variant`; `@inductive`/`-> Prop` `@lean_spec` return `Prop` sentinels at runtime for PBT)
- [x] `python/pyspec/checker.py` (Stage 1: `ty` default with strict soundness rules & ignore-comment lockdown, plus optional `mypy`/`pyright`; Stage 2: conservative AST checker for single-ownership/no-aliasing on mutable `list`/`dict`, soundness lockdown banning `Any`/`cast`/`eval`/`exec`/mutable globals/non-frozen classes, `int`/`bool` conflation ban, strict positivity of `@inductive`, and `Except PyError` effect inference)
- [x] `python/pyspec/pbt.py` (Hypothesis PBT runner with auto-derived strategies, `@strategy` overrides, original-input preservation, explicit skipped-`Prop` reporting, and `check_differential`)
- [x] `python/pyspec/transpiler.py` (deterministic `py2lean` emitting `SpecCore` + optional `PyCompat`, total `for` loops, `Int.toNat`, `@inductive`, `@lean_spec`, `@dataclass(frozen=True)`, docstrings, zero unused-variable warnings)

### Test Suites & 6-Benchmark Round-Trip
- [x] `python/tests/test_checker.py` (37 tests covering valid subset, Stage 1 `ty` soundness & ignore-comment rejections + `mypy` fallback, aliasing/move violations, soundness lockdown, `int`/`bool` conflation, strict positivity, effect propagation)
- [x] `python/tests/test_pbt.py` (6 tests covering passing/failing specs, skipped-`Prop` reporting, mutation safety, differential fuzzing, predicates/containers)
- [x] `python/tests/test_differential.py` (4 batched Hypothesis differential suites comparing CPython vs. Lean 4.36.0 `lake env lean` `#eval`: 111 `pyDiv`/`pyMod` cases, 171 `pyGet`/`pySet`/`pySlice` cases, 60×11 `pyspec.predicates` vs. `SpecCore` cases, 79 end-to-end `py2lean`-transpiled `transform_tail` cases)
- [x] `python/benchmarks/{isqrt,binary_search,sort,prefix_sums,py_div_indexing,graph_reachability}.py` + `python/scripts/generate_specs.py` -> `lean/GeneratedSpecs/{ISqrt,BinarySearch,Sort,PrefixSums,PyDivIndexing,GraphReachability}.lean` (added to `lean/lakefile.toml` `defaultTargets`)
- [x] `python/tests/test_roundtrip.py` (12 tests checking Stage 1+2 validation, deterministic byte-for-byte transpilation, `SpecCore`/`PyCompat` import boundary, and Hypothesis PBT across all 6 benchmarks including skipped-`Prop` reporting for `@inductive reachable`)
- [x] `lean/Benchmarks/PyRoundtrip.lean` (re-proves all 6 Phase 1 optimized Lean implementations directly against auto-generated `GeneratedSpecs.*` specs, zero `sorry`, standard axioms only)

### Phase 2 Round-Trip Benchmarks

| Python Benchmark | Generated Lean Spec | Imports `PyCompat`? | Python Checker + PBT | Round-Trip Theorem (`PyRoundtrip.lean`) | `lean_verify` |
|---|---|---|---|---|---|
| `isqrt.py` | `GeneratedSpecs/ISqrt.lean` | No | [x] | `isqrt_py_roundtrip` | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `binary_search.py` | `GeneratedSpecs/BinarySearch.lean` | No | [x] | `binary_search_py_roundtrip`, `binary_search_py_roundtrip_post` | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `sort.py` | `GeneratedSpecs/Sort.lean` | No | [x] | `sort_py_roundtrip` | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `prefix_sums.py` | `GeneratedSpecs/PrefixSums.lean` | No | [x] | `prefix_sums_py_roundtrip`, `prefix_sums_py_roundtrip_post`, `max_window_sum_py_roundtrip` | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `py_div_indexing.py` | `GeneratedSpecs/PyDivIndexing.lean` | Yes | [x] | `py_div_indexing_py_roundtrip` | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `graph_reachability.py` | `GeneratedSpecs/GraphReachability.lean` | No | [x] (skips `decides_reachable` `Prop`) | `graph_reachability_py_roundtrip` | [x] (`propext`, `Classical.choice`, `Quot.sound`) |

---

## Phase 2.5 Checklist: Self-Hosted & Verified `TranspilerCore` (COMPLETE)

### Language Extensions (`pyspec` ADTs & `match`)
- [x] `python/pyspec/checker.py`: Two-pass `TypeAlias` tagged-union collection over `@dataclass(frozen=True)` variants (supporting recursive & forward references), exhaustive `match` (`MatchClass`, `MatchAs`, `MatchValue`, `MatchSingleton`, `MatchOr` with conservative branch aliasing merge), typed tuple unpacking, dataclass field attribute type inference, move-on-dataclass-construction ownership checks, `list.extend`, and `str(...)`.
- [x] `python/pyspec/transpiler.py`: Lean 4 `inductive ... deriving Repr, BEq` emission for sum types (and structures transitively referencing sum types, preserving `deriving Repr, DecidableEq` on plain structures), `Sum.Variant` / `Struct.mk` constructors (positional & keyword), `ast.Match` -> Lean `match`, arbitrary-arity right-nested tuple unpacking, `list.extend` -> `++`, `str`/`list` `+` -> `++`, `str(x)` -> `toString (x)`.

### 3-Layer Self-Hosted Compiler Pipeline & Proofs
- [x] `python/pyspec/ast_lower.py`: Thin untrusted CPython `ast.Module -> PyIR` adapter.
- [x] `python/pyspec/transpiler_core.py`: 100% self-hosted `PyIR -> LeanIR` lowering core inside strict `pyspec` (passes Stage 1 `ty` + Stage 2 checker; pure, zero `PyCompat`, zero `partial`).
- [x] `python/pyspec/lean_printer.py`: Thin mechanical `LeanIR -> Lean 4.36.0` pretty-printer (with parameter mutation `let mut` re-binding).
- [x] `lean/GeneratedSpecs/TranspilerCore.lean`: Deterministically self-transpiled from `transpiler_core.py` via `python/scripts/generate_specs.py` (0 errors, 0 warnings, 0 `PyCompat`, 0 `partial`).
- [x] `lean/Benchmarks/TranspilerProof.lean`: Mechanically verified compiler correctness theorems directly on `GeneratedSpecs.TranspilerCore` (0 errors, 0 warnings, 0 `sorry`, standard axioms only).
- [x] `python/tests/test_transpiler_selfhost.py`: 10 tests covering ADT/`match` checking & compilation, self-hosting determinism/purity/totality, end-to-end 3-layer pipeline vs. CPython, and CPython-vs-Lean `#eval` structural `BEq` bootstrap differential testing.

### Verified Compiler Correctness Theorems (`lean/Benchmarks/TranspilerProof.lean`)

| Theorem | Property Proven on `GeneratedSpecs.TranspilerCore` | `lean_verify` |
|---|---|---|
| `lower_expr_no_raw_divmod` | `OpFloorDiv`/`OpMod` never appear in lowered `LeanExpr` or lifted `LeanStmt`s | [x] (`propext`, `Quot.sound`) |
| `transpile_module_no_raw_divmod` | Whole-module lowering eliminates all raw `OpFloorDiv`/`OpMod` in favor of `MOPyDiv`/`MOPyMod` | [x] (`propext`, `Quot.sound`) |
| `lower_expr_pure_no_lifting` | Pure expressions (`expr_is_fallible_spec e = false`) preserve `next_tmp` and emit `#[]` lifted statements | [x] (`propext`, `Quot.sound`) |
| `transpile_module_boundary_sound` | Pure modules (`imports_pycompat = false`) emit only non-fallible functions with zero `LTExcept`, `LSBind`, `LSThrow`, `LEPySlice`, `OpFloorDiv`, or `OpMod` | [x] (`propext`, `Quot.sound`) |
| `lower_expr_preserves_semantics` | Exact big-step semantic preservation (identical `Val` AND identical left-to-right `PyError` short-circuiting) for all 13 `PyExpr` constructors under temporary-name hygiene | [x] (`propext`, `Classical.choice`, `Quot.sound`) |

---

## Verification Output Log

### `lean_verify` Audit (All Benchmark, Round-Trip & Transpiler Theorems)
* **Phase 1 (`Benchmarks.*`):** `isqrt_correct`, `binarySearch_correct`, `binarySearch_refines`, `sort_correct`, `prefixSums_correct`, `maxWindowSum_correct`, `maxWindowSum_refines`, `pyTransform_correct`, `pyTransform_refines`, `reach_correct` — all `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, warnings `[]`.
* **Phase 2 (`Benchmarks.PyRoundtrip.*`):** `isqrt_py_roundtrip`, `binary_search_py_roundtrip`, `binary_search_py_roundtrip_post`, `sort_py_roundtrip`, `prefix_sums_py_roundtrip`, `prefix_sums_py_roundtrip_post`, `max_window_sum_py_roundtrip`, `py_div_indexing_py_roundtrip`, `graph_reachability_py_roundtrip` — all `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, warnings `[]`.
* **Phase 2.5 (`Benchmarks.TranspilerProof.*`):** `lower_expr_no_raw_divmod`, `transpile_module_no_raw_divmod`, `lower_expr_pure_no_lifting`, `transpile_module_boundary_sound` (`[propext, Quot.sound]`), and `lower_expr_preserves_semantics` (`[propext, Classical.choice, Quot.sound]`) — all `trust: "standard"`, `non_standard_axioms: []`, `warnings: []`.

### `./scripts/verify_lean.sh` Output (Exit Code `0`)
```text
Build completed successfully (85 jobs).
Resolving dependencies
Building and exporting
Running Lean default kernel on solution
Lean default kernel accepts the solution
Uses axioms: Classical.choice, propext, Quot.sound
...
PBT Summary: 25 passed, 0 failed.
```

### Python Static & Test Suite Outputs
```text
$ python/.venv/bin/ty check --project python --error-on-warning python/pyspec python/scripts python/tests
All checks passed!

$ python/.venv/bin/mypy --config-file python/pyproject.toml --follow-imports=silent python/pyspec python/scripts python/tests
Success: no issues found in 16 source files

$ python/.venv/bin/pytest -v python/tests/test_checker.py python/tests/test_pbt.py python/tests/test_roundtrip.py
55 passed in 4.13s

$ python/.venv/bin/pytest -v python/tests/test_differential.py
4 passed in 10.54s

$ python/.venv/bin/pytest -v python/tests/test_transpiler_selfhost.py
10 passed in 3.65s
```

---

## Next Agent Starting Point (Phase 3: AI Optimization & Proof Loop in `agent/`)
1. Create `agent/` with a clean modular harness that accepts either a native Lean `Spec.lean` or a Python spec (checked & transpiled via `pyspec` into a read-only `Spec.lean`).
2. Add the Lean 4.36.0 performance & verification style guide consumed by the synthesis agent (single-owner `Array` updates, `UInt64`/`USize`, tail recursion, `decreasing` in `Impl.lean` + `vcgen invariants` in `Proof.lean` per ADR-005, `SpecCore`/`PyCompat` `@[spec]` usage).
3. Implement the automated verifier gate (`agent/verifier.py`) enforcing:
   * Read-only SHA-256 integrity check on `Spec.lean` (rejecting any mutation of the spec).
   * `lake build`, `lake check` (or `lean_verify` / `lake comparator`), and `Plausible` PBT before accepting a proof.
   * Microbenchmark runner comparing candidate `Impl.lean` runtime against naive `Spec.lean` (or CPython baseline).
4. Implement the iterative synthesis/proof repair loop feeding structured Lean compiler errors, `vcgen` unsolved goals, and `Plausible` counterexamples back into the optimizer/prover until the verifier gate passes with zero `sorry` and standard axioms only.
5. Validate the end-to-end `agent/` loop on benchmark tasks sourced from both native Lean (`lean/Benchmarks/`) and Python-generated specs (`lean/GeneratedSpecs/`), and add automated tests for the verifier gate (including tamper detection on `Spec.lean` and rejection of `sorry`/custom axioms).
