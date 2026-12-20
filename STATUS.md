# STATUS.md — verleank Progress & Handoff State

* **Active phase** Phases 1–4, Transpiler Slice 2, the native backend, the CLI, the optional Rust + Aeneas frontend (ADR-030), and the pyspec/FFI soundness audit (ADR-031) are complete. SAT Step 1 is ready to start.
* **Pinned Toolchain:** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`)
* **Pinned `Plausible`:** `leanprover-community/plausible` @ `v4.36.0` (`054b228ce0ac61d767c6e71ba73a24728f191b72`)
* **Python Environment:** root `uv 0.12.21` (`pyproject.toml` + `uv.lock` -> `.venv`, Python 3.13.5, `ty 1.1.0`, `hypothesis 6.170.28`, `pytest 9.2.0`; no `mypy`/`pyright`)
* **Latest verification gates**
  * `./scripts/verify_lean.sh` exited `0`:
    * `core/lean` (TCB): `lake build` (29 jobs, including binary `FFI.Transpiler`), `bwrap` `lake check` accepted (`Classical.choice`, `propext`, `Quot.sound`), `lake test` (`core_pbt`: `20 passed, 0 failed`).
    * `examples/lean`: `lake build` (76 jobs), staged `bwrap` `lake check` accepted (`Classical.choice`, `propext`, `Quot.sound`), `lake test` (`benchmark_pbt`: `16 passed, 0 failed`).
  * `lean_verify` audited new and updated theorems/exports (`FFI.Codec.decUnit_encUnit`, `FFI.Codec.decProd_encProd`, `FFI.Transpiler.export_transpile_module`, `FFIExports.export_solve_sat_sound`) — all `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]` (or subset), `warnings: []` (zero `Lean.Elab` warnings).
  * `uv run --offline --frozen --no-sync ty check --error-on-warning core/python/pyspec cli/verleank scripts tests` reported `All checks passed!`.
  * `uv run --offline --frozen --no-sync pytest -v tests` reported `196 passed in 435.31s` (0 failed, 0 skipped).
  * `uv run --offline --frozen --no-sync verleank audit projects/sat_solver` reported `PASS` across all 9 checks (binary native transpiler determinism, biconditional `SpecEquiv`, `bwrap` `lake comparator`, `3/3` Lean Plausible + `5/5` Python Hypothesis PBT, and kernel-verified FFI for BOTH direct ADT `solve_sat(CNF) -> SatResult` and `solve_dimacs` with runtime precondition enforcement).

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
| `lower_stmt_preserves_semantics` | Exact big-step semantic preservation for all 7 `PyStmt` constructors (`PSLet`, RHS-first `PSSet`, `PSAppend`, `PSIf`, `PSForRange`, `PSReturn`, `PSRaise`) | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `lower_stmts_preserves_semantics` | Sequential big-step semantic preservation across arbitrary `PyStmt` blocks with `return` & `PyError` short-circuiting | [x] (`propext`, `Classical.choice`, `Quot.sound`) |
| `transpile_func_preserves_semantics` | Whole-function big-step semantic preservation (`evalLeanFunc fnEnv (transpile_func_spec f) args = evalPyFunc fnEnv f args`) | [x] (`propext`, `Classical.choice`, `Quot.sound`) |

---

## Verification Output Log

### `lean_verify` Audit (All Benchmark, Round-Trip & Transpiler Theorems)
* **Phase 1 (`Benchmarks.*`):** `isqrt_correct`, `binarySearch_correct`, `binarySearch_refines`, `sort_correct`, `prefixSums_correct`, `maxWindowSum_correct`, `maxWindowSum_refines`, `pyTransform_correct`, `pyTransform_refines`, `reach_correct` — all `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, warnings `[]`.
* **Phase 2 (`Benchmarks.PyRoundtrip.*`):** `isqrt_py_roundtrip`, `binary_search_py_roundtrip`, `binary_search_py_roundtrip_post`, `sort_py_roundtrip`, `prefix_sums_py_roundtrip`, `prefix_sums_py_roundtrip_post`, `max_window_sum_py_roundtrip`, `py_div_indexing_py_roundtrip`, `graph_reachability_py_roundtrip` — all `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, warnings `[]`.
* **Phase 2.5 & Transpiler Slice 1 (`Benchmarks.TranspilerProof.*`):** `lower_expr_no_raw_divmod`, `transpile_module_no_raw_divmod`, `lower_expr_pure_no_lifting`, `transpile_module_boundary_sound` (`[propext, Quot.sound]`), and `lower_expr_preserves_semantics`, `lower_stmt_preserves_semantics`, `lower_stmts_preserves_semantics`, `transpile_func_preserves_semantics` (`[propext, Classical.choice, Quot.sound]`) — all `trust: "standard"`, `non_standard_axioms: []`, `warnings: []`.
* **Phase 4 (`FFI.Codec.*`, `FFI.Exports.*`):** `FFI.Codec.{decU32_encU32, decU64Raw_encU64Raw, decNat_encNat, decInt_encInt, decString_encString, decArrayInt_encArrayInt, decGraph_encGraph}` and `FFI.Exports.verleankPyTransform_eq_spec` — all `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`.

### `./scripts/verify_lean.sh` Output (Exit Code `0`)
```text
Build completed successfully (92 jobs).
Resolving dependencies
Building and exporting
Running Lean default kernel on solution
Lean default kernel accepts the solution
Uses axioms: Classical.choice, propext, Quot.sound
...
PBT Summary: 30 passed, 0 failed.
```

### Python Static & Test Suite Outputs (`uv` + `ty`)
```text
$ uv run --project python --offline ty check --project python --error-on-warning python/pyspec python/scripts python/tests agent
All checks passed!

$ uv run --project python --offline pytest -c python/pyproject.toml -v python/tests/test_checker.py python/tests/test_pbt.py python/tests/test_roundtrip.py python/tests/test_sat_pbt.py
59 passed in 5.90s

$ uv run --project python --offline pytest -c python/pyproject.toml -v python/tests/test_transpiler_pbt.py python/tests/test_transpiler_selfhost.py
17 passed in 16.52s
```

---

## Phase 3 Checklist: Verification Style Guide & Agent Harness (SUPERSEDED BY `verleank` CLI)

- [x] `docs/lean_style_guide.md` (moved from `agent/style_guide.md`): Curated Lean 4.36.0 performance & verification style guide (Perceus single-owner `Array` updates, `UInt64`/`USize`, `while ... decreasing` + external `vcgen invariants`, `Lean.Order.meet_prop_eq_and`, `SpecCore`/`PyCompat` lemmas, strict anti-cheating rules), referenced by `verleank prompt`.
- [x] The standalone Phase 3 raw-API loop (`agent/*.py`, `agent/tests/test_agent.py`) was retired (ADR-021) after its workspace, locking, scanning, comparator, PBT, and prompt functionality were superseded by the self-contained `python/verleank/` CLI designed for interactive coding agents.

---

## Phase 4 Checklist: Native C FFI Export, Python Drop-In & Binary PBT (COMPLETE)

### Lean 4.36.0 C ABI, Codegen & Shared-Library Builder
- [x] `lean/FFI/verleank_runtime.h`: Self-contained Lean 4.36.0 C runtime initialization (`verleank_init_lean_module`) and refcount-safe marshaling helpers (`int64_t`/`uint64_t`/`Bool`/`String`/`Array Int`/`Array Nat`/CSR `Graph`/`Option`/`Except PyError` -> `VERLEANK_ERR_*`).
- [x] `lean/FFI/Exports.lean` + `lean/FFI.lean` + `lean/lakefile.toml`: Verified `@[export]` wrappers for all 6 Phase 1 benchmarks (`verleank_isqrt`, `verleank_binary_search`, `verleank_sort`, `verleank_prefix_sums`, `verleank_max_window_sum`, `verleank_py_transform` with `theorem verleankPyTransform_eq_spec`, `verleank_reach`), added as `[[lean_lib]] name = "FFI"` in `defaultTargets` (keeping `SpecCore` untouched and `PyCompat`-free).
- [x] `python/pyspec/ffi_gen.py`: Deterministic generators (`generate_lean_exports`, `generate_c_shim`, `generate_python_wrapper` passing `ty --error-on-warning`), transitive `.lake/build/ir/**/*.c` discovery, automatic `initialize_*` detection, `cc -shared -fPIC -O2` RPATH `.so`/`.dylib` builder (`build_shared_library`), and `BENCHMARKS_FFI_SPEC` preset.
- [x] `python/pyspec/pbt.py`: Added `check_compiled_binary` hooking Hypothesis contract PBT and optional naive-spec differential fuzzing directly onto compiled `.so`/`.dylib` wrappers.
- [x] `python/tests/test_ffi.py`: 9 tests covering deterministic `ty`-clean codegen, Hypothesis binary PBT & differential fuzzing across all 6 compiled benchmarks, exact CPython exception parity (`IndexError`, `ZeroDivisionError`, `ValueError`, `KeyError`), >10× measured native speedup on `max_window_sum`, fresh standalone `emit_lean_exports=True` compilation (`str`, `list[nat]`, fallible `Except`), and a 5,000-iteration marshaling stress loop.

---

## Transpiler Slice 1: Statement/Function Verification & Verified Backend Wiring (COMPLETE)

- [x] **Step 0 (Python PBT & bug discovery):** `python/tests/test_transpiler_pbt.py` adds Python big-step reference interpreters (`eval_py_*`, `eval_lean_*`) and Hypothesis fuzzing over 250 `PyFunc`s + 150 generated strict Python programs vs. CPython. Caught two real semantic bugs before Lean proving:
  1. `PSSet` in `python/pyspec/transpiler_core.py` evaluated `index` before RHS `val` (fixed to CPython RHS-first order; regenerated `lean/GeneratedSpecs/TranspilerCore.lean`).
  2. `LSForRange` in `python/pyspec/lean_printer.py` re-evaluated `lo` inside the loop body when mutated (fixed by binding `let _<var>_lo : Int := (<lo>)` once before the loop).
- [x] **Step 1 (Lean big-step statement/function semantics, `Plausible` PBT & proofs):**
  - Added executable big-step semantics (`StmtOutcome`, shared fuel-free `execForLoop`, `evalPyStmt`/`evalPyStmts`/`evalPyFunc`, `execStmtMonadicOp`/`evalLeanStmt`/`evalLeanStmts`/`evalLeanFunc`) to `lean/Benchmarks/TranspilerProof.lean`.
  - Added 5 `Plausible` PBT checks (including negative `OpAdd->OpSub` mutant check) in `lean/Tests/PBT.lean` (`30/30` passing).
  - Proved `lower_stmt_preserves_semantics`, `lower_stmts_preserves_semantics`, and `transpile_func_preserves_semantics` in `lean/Benchmarks/TranspilerProof.lean` (0 `sorry`, `lean_verify` standard axioms `{propext, Classical.choice, Quot.sound}`).
- [x] **Step 2 (Wired verified core back into Python + end-to-end Lean 4 execution PBT):**
  - Added strict Slice-1 AST guard `lower_module_strict` in `python/pyspec/ast_lower.py`.
  - Wired `transpile_verified_source`, `transpile_verified_file`, and `backend: Literal["legacy", "verified", "auto"]` into `python/pyspec/transpiler.py`.
  - Added `test_step2_transpiler_verified_and_auto_backends` and `test_step2_end_to_end_verified_backend_vs_cpython_in_lean4` in `python/tests/test_transpiler_pbt.py`, compiling & executing 12 verified-backend programs (both regressions + 10 fuzzed functions) directly in Lean 4.36.0 and confirming 100% value & `PyError` parity with CPython.

---

## Transpiler Sub-slice 2A — Executable Data and Control Flow (COMPLETE)

- Frozen records and tagged sums, exhaustive pattern compilation, tuple bindings, element iteration, concatenation, string conversion, escaped Lean identifiers, and explicit termination measures now pass through PyIR and LeanIR.
- CPython parity tests cover reordered constructor keywords with competing exceptions, negative and out-of-range match indices, existing pattern and loop bindings, tuple swaps, ranked while, and fallible Boolean short-circuiting. The pure indexed-match test uses a literal array and a statically in-bounds signed index.
- `TranspilerCore.lean` is generated by `transpile_verified_file`. The real Lean bootstrap compares the compiler's complete PyIR input and expected lowered module with structural equality. Generated core uses `SpecCore`, total definitions, and the pinned Lean toolchain.
- `lean_verify` audited 49 new, modified, or directly affected theorems with `trust: "standard"`, no extra axioms, and no warnings.
- `./scripts/verify_lean.sh` exited 0. Lake built 92 jobs, the independent kernel accepted the export using `Classical.choice`, `propext`, and `Quot.sound`, and Plausible reported 35 passed and 0 failed.
- The full offline `ty` check passed. The Python and agent suite reported 106 passed in 80.85s.

## Transpiler Sub-slice 2B — Contracts and Backend Retirement

- The verified pipeline handles ghost definitions, preconditions, postconditions, contract-only stubs, quantified formulas, inductive rules, and references to existing Lean declarations. It regenerates all eight modules under `lean/GeneratedSpecs`. The public entry points use this pipeline, and the legacy emitter has been removed.
- The Lean compiler proofs preserve exact formulas and Horn clauses across the IR and enforce the logical import boundary. All existing theorems in `Benchmarks.PyRoundtrip` compile against the regenerated specs. The self-bootstrap comparison includes both the compiler and SAT inputs.
- `./scripts/verify_lean.sh` exited 0. Lake built 92 jobs, the independent kernel accepted the export with only `Classical.choice`, `propext`, and `Quot.sound`, and Plausible reported 37 passed and 0 failed.
- `lean_verify` audited all seven new or edited 2B theorems with `trust: "standard"`, no nonstandard axioms, and no warnings.
- The full offline `ty` check passed. The Python and agent suite reported 110 passed in 82.88s. CPython differential tests include decidable contract clauses, guarded ADT lookup, and five SAT oracle cases.
- The verified subset rejects case guards, direct mutation of an iterated list, and executable calls to helpers inferred fallible by the checker.

## Native transpiler backend

- `pyspec.transpiler_native.build_native_transpiler(out_dir)` compiles and loads the verleank shared library. Pass the returned object as `backend` to `transpile_source` or `transpile_file`.
- The native backend emitted byte-for-byte matches for all eight committed `GeneratedSpecs` modules. The focused run reported 45 passed in 64.61s, including the bootstrap, Hypothesis comparisons, and FFI cases for Unicode, NUL, large integers, invalid input, and both benchmark/transpiler library load orders.
- `./scripts/verify_lean.sh` exited 0 with 94 build jobs. Independent kernel replay accepted only `propext`, `Classical.choice`, and `Quot.sound`. Plausible reported 37 passed and 0 failed.
- `lean_verify` audited 143 benchmark, round-trip, and transpiler theorems with standard axioms and no issues. It also reported standard axioms for `FFI.Transpiler.transpileJson` and flagged its `Lean.Elab` import for the JSON derivations. The offline `ty` check passed.
- The full Python and agent suite, including the local CLI integration tests, reported 122 passed in 435.94s.

## Runtime and package naming

- The runtime header is `lean/FFI/verleank_runtime.h`. The C ABI uses the `verleank_` prefix, and the Lake package is `verleank` on the same pinned toolchain and dependency revisions.
- The rebuilt native backend reproduced all eight generated Lean files byte for byte. `lean_verify` audited `FFI.Exports.verleankPyTransform_eq_spec` with standard axioms and no warnings. The offline `ty` check passed.
- `./scripts/verify_lean.sh` exited 0 after rebuilding 94 Lake jobs. Kernel replay accepted only `propext`, `Classical.choice`, and `Quot.sound`, and Plausible reported 37 passed and 0 failed. The full Python and agent suite reported 122 passed in 439.31s.

## `verleank` User CLI & Spec Writing Guide (COMPLETE)

- [x] `python/pyspec/decorators.py`, `python/pyspec/__init__.py`, `python/pyspec/checker.py`, `python/pyspec/pbt.py`: Added `@target` (optional `ffi`, `pbt_relation`) and `@oracle(for_=...)` decorators and `reference_fn` support in `check_compiled_binary`.
- [x] `python/verleank/` (`manifest.py`, `analyze.py`, `prompt_gen.py`, `scaffold.py`, `pbt_runner.py`, `ffi_cmd.py`, `audit.py`, `scanner.py`, `cli.py`, `__main__.py`) + `verleank` console script in `python/pyproject.toml`:
  - `verleank init <dir> [--from python|lean] [--direct] [--transpiler python|native]` (uses native Lake `[[require]] path` dependencies to `verleank/lean` and local `plausible` instead of copying `SpecCore`/`PyCompat`/`vendor/plausible`; `idiomatic_spec = true` is default for Python-origin projects; minimal imports in starter specs/stubs)
  - `verleank sync [dir] [--transpiler python|native]` (validates spec, detects `body`/`contract`/`oracle` with exact `Prop` line cause & `forall_in_range` tip, locks `GeneratedSpec.lean`/`Challenge.lean`/`comparator.json` with SHA-256 — including `Spec.*` definition holes & biconditional `SpecEquiv.*_equiv` obligations in `Challenge.lean`/`comparator.json` when `idiomatic_spec = true`, scaffolds `pbt/test_spec_pbt.py` + `lean/PBT.lean`, writes manual `prompts/agent_task.md`)
  - `verleank pbt [dir] [--python] [--lean] [--ffi]`
  - `verleank prompt [dir] [--print | --copy]`
  - `verleank ffi [dir] [--bench] [--allow-unverified]` (builds `dist/lib<pkg>.so` discovering transitive `.c` IR files across `[[require]] path` packages + `ty`-clean `dist/<pkg>_ffi.py`, records `Impl.lean` SHA-256, runs binary PBT & optional speedup benchmark)
  - `verleank audit [dir] [--json] [--transpiler python|native]` (zero-trust gate: SHA-256 locks, deterministic re-transpilation, source-escape scan, `lake build`, fast-fail biconditional `↔` `SpecEquiv` + `#print axioms`, unified `bwrap`-sandboxed `lake comparator` with automatic ephemeral staging for external `path` deps checking both `SpecEquiv` and `Proof`, Lean `Plausible` + Python Hypothesis PBT, FFI staleness/`ty`/binary PBT, and TCB footprint report)
  - `verleank guide` (prints `docs/spec_guide.md`)
- [x] `docs/spec_guide.md`: Concise 1-page Spec Writing Guide covering `@target` (including `impl="python"`), `@spec`, `@oracle` (including `verify=True`), bare `@lean_spec`, `bool` vs. `Prop`, strict `pyspec` rules, and idiomatic `Spec.lean` guidelines.
- [x] `python/tests/test_scanner.py`: 37 adversarial unit tests covering `attribute [implemented_by/extern/csimp]`, multiline attributes, metaprogramming commands (`macro`/`elab`/`syntax`/`initialize`/`run_cmd`), `Char` `'"'` desync defense, raw strings `r#"..."#`, `s!"...{...}..."` embedded code scanning, line-number preservation, and `#print axioms` parsing.
- [x] `python/tests/test_cli.py`: 10 comprehensive end-to-end tests covering legacy project migration, no-copy `[[require]] path` workspace layout, mixed `@target`+`@oracle` Step 0 analysis & PBT, `GeneratedTypes.lean` ADT split, full Python-origin lifecycle with `--transpiler native` `.so` parity + idiomatic `Spec` (reported in TCB Footprint) + biconditional `SpecEquiv` verified inside `bwrap` `lake comparator` + FFI `.so` + full `audit` + 4 anti-cheating rejections (tampered `spec.py`, `native_decide` escape, weakened one-way `SpecEquiv`, stale `.so`), full Lean-origin lifecycle (`init --from lean -> sync -> pbt -> ffi -> audit` including Lean-origin FFI & overflow checks), Lean `Environment` `analyze_lean_spec` inspection + offline multiline/comment fallback, `@target(impl="python")` validation & end-to-end verification (idiomatic + `--direct` + FFI `.so` + `bwrap` `lake comparator`), `@oracle(for_=..., verify=True)` end-to-end verification + locked `GeneratedOracle.lean` tamper rejection, and bare `@lean_spec` hybrid Hoare-consequence strengthening (`→`) + reversed-precondition anti-cheating rejection + pure Python `@target(impl="python") @lean_spec` verification with zero Python contracts.
- [x] `lean/FFI/verleank_runtime.h` + `lean/FFI/Codec.lean` + `lean/FFI/{Exports,Transpiler}.lean` + `python/pyspec/ffi_gen.py` + `python/verleank/{manifest,scaffold,ffi_cmd,audit}.py`: Migrated FFI to the minimal **single-`bytes` CPython C-API (`<Python.h>`) ABI** (ADR-026). The entire C runtime is now one ~100-line header (`verleank_runtime.h`: module init + `verleank_call_bytes` bridging `PyBytes <-> Lean ByteArray`), all typed marshaling lives in pure kernel-verified `FFI.Codec` (fast packed 64-bit arrays + lossless arbitrary-precision `Int`/`Nat` bignums, embedded-`\x00` UTF-8 strings, symmetric `Option`, `Graph`, status envelopes; all round-trip theorems verified with standard axioms only), generated extensions use `METH_O`, and `verleank audit` enforces `ffi_artifacts` SHA-256 locks, scans `FFIExports.lean`, and lists FFI glue in `TCBFootprint`.
- [x] `python/tests/test_ffi.py`: 10 tests covering deterministic single-`bytes` codegen & `ty`-clean facade, Hypothesis binary PBT & differential fuzzing across all 6 compiled benchmarks, exact CPython exception parity, >10× measured native speedup on `max_window_sum`, standalone `emit_lean_exports=True` compilation (including embedded `\x00` + Unicode strings, strict `bool` rejection, symmetric `Optional[int]`, keyword args, 5,000-call + 1,000-error stress), and lossless bidirectional arbitrary-precision bignums (`1 << 200`, `-(1 << 200)`, `1 << 256`) + `bool`/negative-`nat` rejection.
- [x] `python/tests/test_aliasing_fuzz.py`: 46 tests (44 adversarial aliasing/borrowing rejection vectors, 9 safe `.copy()`/swap/early-exit counterparts verified against Lean 4.36.0, and a 120-program Hypothesis differential aliasing fuzzer confirming 0 CPython-vs-Lean divergences across all accepted programs) backing hardened interprocedural mutation/escape/borrowing analysis in `python/pyspec/checker.py` (ADR-025).
- [x] `python/tests/test_lower_printer_fuzz.py`: 5 batched CPython-vs-Lean 4.36.0 differential suites covering string literal/control-char/Unicode escaping, `if`/`elif`/`match` local-binding scope + `Option` pattern narrowing + nested `«index bounds N»` guards + fallible-guard fallback, Lean 4.36.0 reserved keywords & nested shadowing, 50 Hypothesis-generated evaluation-order/competing-error programs (250 executions), and `transpile_file_split` module isolation & compilation (ADR-025).
- [x] `uv run --project python --offline --frozen --no-sync ty check --project python --error-on-warning python/pyspec python/verleank python/scripts python/tests`: `All checks passed!`.

## verleank rename

- The installed command and distribution are `verleank`. The Lake package is `verleank`, the runtime header is `lean/FFI/verleank_runtime.h`, and the C ABI uses the `verleank_` prefix.
- The legacy project regression covers manifest and lock migration, generated scaffold refresh, preservation of a handwritten proof file, and rejection of a missing current lock. The focused CLI run reported 2 passed in 1.57s.
- The offline `uv` lock update changed only the editable distribution entry. The installed `verleank --help` and the repo-wide `ty` check passed.
- The rebuilt `libverleank_transpiler.so` reproduced all generated Lean specs byte for byte. `lean_verify` audited 143 benchmark, round-trip, and transpiler theorems with standard axioms and no issues.

## TCB Minimization & Soundness Overhaul (ADR-027 — COMPLETE)

- [x] **Option A — 100% Total `pyspec` & `PyCompat` Removal:**
  - Deleted `lean/PyCompat/` (`PyCompat.lean`, `Error.lean`, `Ops.lean`, `Specs.lean`); `scripts/verify_lean.sh` and `scanner.py` ban `import PyCompat` repo-wide.
  - Added 7 total Python helpers in `python/pyspec/predicates.py` (`safe_div`, `safe_mod`, `fdiv`, `fmod`, `get_opt`, `get_or`, `slice_list`) mapping 1-to-1 to pure Lean stdlib (`Int.fdiv`, `Int.fmod`, `xs[i.toNat]?`, `xs.getD`, `Array.extract`), plus statically guarded indexing (`0 <= i < len(xs)`, `i < 0 or i >= len(xs)`, `for i in range(len(xs))`, `[... for i in range(len(xs))]`) and `if x is None:` / `if x is not None:` Option narrowing in `ast_lower.py`.
  - Migrated `PyDivIndexing` (`python/benchmarks/py_div_indexing.py`, `lean/Benchmarks/PyDivIndexing/{Spec,Proof}.lean`, `lean/GeneratedSpecs/PyDivIndexing.lean`) and `lean/FFI/Exports.lean` to pure total `Option (Array Int)`.
- [x] **Level 2 — Pure Immutable `pyspec` Everywhere:**
  - Banned all container mutation (`.append`, `.extend`, `.pop`, `.insert`, `.remove`, `.clear`, `.reverse`, `.sort`, `.update`, `.setdefault`, `.popitem`, `xs[i] = v`, container `+=`) and deleted the interprocedural aliasing/borrowing/move/escape analyzer from `python/pyspec/checker.py`.
  - Added pure list comprehensions (`PECompElem`/`LECompElem`, `PECompRange`/`LECompRange`) and ternary `IfExp` (`PEIf`/`LEIf`) across `checker.py`, `ast_lower.py`, `transpiler_core.py`, and `lean_printer.py`.
  - Regenerated all 7 `lean/GeneratedSpecs/*.lean` (`TranspilerCore.lean`: 995 → 390 LOC) and simplified `lean/Benchmarks/TranspilerProof.lean` (4,149 → 717 LOC, ~5.8× reduction) and `lean/Benchmarks/PyRoundtrip.lean` (412 → 269 LOC), all `lean_verify`-audited (`trust: "standard"`, `[propext, Classical.choice, Quot.sound]`).
- [x] **FFI Precondition Enforcement, Kernel-Checked Export Soundness & C Runtime Trim:**
  - Added `SpecCore.instDecidableForallIntRange` / `instDecidableExistsIntRange` (`lean/SpecCore/Search.lean`) and `FFI.Codec.{respTag, respTag_encOk, respTag_encErr, respTag_encProtocolError}` (`lean/FFI/Codec.lean`, all `lean_verify` standard `[propext, Quot.sound]`).
  - Updated `python/pyspec/ffi_gen.py` and `python/verleank/{analyze,manifest,ffi_cmd,audit}.py` so every decidable `@requires` / `Spec.<fn>_pre` is always enforced at runtime in `lean/FFIExports.lean` (error tag `3` → Python `ValueError`), verified builds emit kernel-checked `theorem export_<fn>_sound` (audited in `verleank audit` `#print axioms`), and `TCBFootprint` reports per-target `ffi_preconditions`. Enforced `SpecCore.Sorted` in `FFI.Exports.verleankBinarySearch`.
  - Split `verleank_init_lean_importing_module` out of `lean/FFI/verleank_runtime.h` (now 78 lines / ~45 LOC of C) into transpiler-only `lean/FFI/verleank_lean_import.h` (47 lines).

## TCB Folder Separation, Python-Only `@oracle`, Dead-Code Cleanup & Normative Subset Spec (ADR-028 — COMPLETE)

- [x] **Top-level TCB separation (`core/` / `examples/` / `cli/` / `tests/` + root `pyproject.toml`):**
  - `core/lean/` (package `verleank`): `SpecCore`, `FFI/{Codec,Transpiler,verleank_runtime.h,verleank_lean_import.h}`, `TranspilerCore.lean`, `TranspilerProof.lean`, `Tests/CorePBT.lean`.
  - `core/python/pyspec/`: pure front-end TCB with zero `hypothesis` dependency (`pbt.py` moved to `cli/verleank/pbt.py`).
  - `examples/lean/` (package `verleank_examples` requiring `core/lean`): `Benchmarks/` (including `FFIExports.lean`), `GeneratedSpecs/`, `Tests/BenchmarkPBT.lean`.
  - `examples/python/benchmarks/`: 6 reference Python benchmark specs + `ffi_spec.py` (`BENCHMARKS_FFI_SPEC`).
  - `cli/verleank/`, `tests/`, `scripts/{verify_lean.sh,generate_specs.py}`, unified root `pyproject.toml` + `uv.lock` + `.venv`.
- [x] **Strictly Python-only `@oracle`:**
  - `@oracle(for_="...")` functions and private (`_`-prefixed) helpers reachable solely from `@oracle` functions are exempt from Stage 2 `pyspec` restrictions (arbitrary Python such as `set`, `dict`, `.append`, `//`, `%`, raw slicing, `try`/`except`, `raise` allowed) and completely skipped by `ast_lower.py` and `transpiler.py`.
  - Enforced strict isolation in `checker.py` (`E_SOUNDNESS` if any non-oracle code/contract calls or references an `@oracle`, or combines `@oracle` with `@target`/`@spec`/`@inductive`/`@lean_spec`).
  - Removed `@oracle(verify=True)` and `GeneratedOracle.lean` across `decorators.py`, `transpiler.py`, `manifest.py`, `analyze.py`, `scaffold.py`, `audit.py`, `ffi_cmd.py`, and `prompt_gen.py`.
- [x] **Dead-code removal, `LEInt` soundness fix & standalone CLI packaging:**
  - Deleted `Multiset`, `MathSet`, `Seq`, `as_seq` (`logic.py`), `invariant` (`decorators.py`), `dict`/`set` types & literals (`checker.py`), legacy `pyverean.toml` shims (`manifest.py`, `scaffold.py`), leftover `PyCompat` ban checks (`verify_lean.sh`, `scanner.py`), `transpile_ast_unchecked`, `transpile_verified_*`, `backend="auto"` (`transpiler.py`), `FFIFuncSpec.c_wrapper_symbol` (`ffi_gen.py`), `_has_decorator` (`analyze.py`), and old `lean/` + `python/` directories.
  - Fixed `LEInt` in `core/python/pyspec/lean_printer.py` to always emit `({v} : Int)` (and `Int.toNat` in `index_from_end`), eliminating `Nat`-defaulting bugs in `[1] + [1 if b else 0 ...]` and unannotated scalar locals (`x = 0; y = x - 1`).
  - Moved `pytest>=8.0` into `[project].dependencies` in `pyproject.toml` and prioritized `Path(sys.executable).parent / "ty"` in `audit.py` so `uv tool install --editable .` enables bare `verleank` directly without `uv run`.
- [x] **Modernized `projects/sat_solver/`:** Migrated `spec/spec.py` to pure immutable `pyspec` + Python-only `@oracle`, updated `DomainPBT.lean`, `SpecEquiv.lean`, and `pbt/test_domain_pbt.py` (including FFI runtime precondition rejection checks), re-synced with `--transpiler native`, rebuilt FFI (`_sat_solver_capi.*.so` + `FFIExports.lean`), and passed full `verleank audit projects/sat_solver`.
- [x] **Normative Python subset reference:** Added `docs/pyspec_subset.md` and updated `docs/spec_guide.md`, `README.md`, `AGENTS.md`, `DECISIONS.md` (ADR-028), and `STATUS.md`.

## Generic Binary ADT FFI Codegen & JSON-Free `FFI.Transpiler` (ADR-029 — COMPLETE)

- [x] **`FFI.Codec` extensions:** Added `encUnit`/`decUnit` and `encProd`/`decProd` with kernel-verified round-trip proofs (`decUnit_encUnit`, `decProd_encProd`; `lean_verify` standard axioms only, zero warnings) in `core/lean/FFI/Codec.lean`.
- [x] **General binary ADT FFI codegen (`core/python/pyspec/ffi_gen.py`):** Replaced the closed 10-type table with compositional wire-type parsing (`parse_ffi_type` supporting Python + Lean syntax for primitives, `list[T]`/`Array T`, `Optional[T]`/`Option T`, `tuple[...]`/`A × B`, `Graph`, and user-defined records & tagged sums via `FFIAdtSpec` / `ffi_adts_from_py_data`), directional reachability + Tarjan SCC analysis, total zero-`partial` Lean codecs (`Array.attach.foldl` + `termination_by sizeOf` for recursive encoders; structural `fuel : Nat` + linear `if tag == k` dispatch for recursive/sum decoders), and `ty`-clean Python 3.11+ `TypeVar` wrappers writing into a single shared `bytearray` (with `py_types_module` direct imports or standalone frozen dataclasses + cross-module input fallback + `use_types(module)` output binding).
- [x] **Eliminated JSON & `verleank_lean_import.h` from `FFI.Transpiler`:** Generated `core/lean/FFI/Transpiler.lean` via `scripts/generate_specs.py` (zero `Lean.Data.Json` / `Lean.Elab` imports), deleted `core/lean/FFI/verleank_lean_import.h` and `FFIModuleSpec.uses_lean_library`, added `import FFI.Transpiler` back into `core/lean/FFI.lean` (kernel-replayed by `bwrap` `lake check` and audited by `lean_verify` with standard axioms and zero warnings), and simplified `core/python/pyspec/transpiler_native.py` to direct binary `PyModule -> LeanModule` FFI (with hash-stamped cache invalidation in `cli/verleank/scaffold.py`).
- [x] **CLI ADT discovery & direct ADT FFI in `projects/sat_solver`:** Added automatic ADT discovery from `spec/spec.py` (`ast_lower.lower_data_decls`) and Lean `Spec.lean` (`_discover_lean_adts`) in `cli/verleank/ffi_cmd.py`, wired `use_types(SPEC_MOD)` in generated PBT & sandbox scripts, enabled direct ADT FFI (`solve_sat(CNF) -> SatResult`) alongside `solve_dimacs` in `projects/sat_solver` (with kernel-verified `export_solve_sat_sound` and runtime `valid_cnf` enforcement), and added end-to-end tests (`tests/test_ffi.py`, `tests/test_cli.py`, `core/lean/Tests/CorePBT.lean`).

## SAT Solver Project

- The old benchmark prototype (`python/benchmarks/sat_solver.py`, `lean/GeneratedSpecs/SatSolver.lean`, `python/tests/test_sat_pbt.py`) was removed so the SAT solver lives cleanly as a standalone `verleank` project under `projects/sat_solver/`.
- `python/tests/test_transpiler_selfhost.py` keeps an inline SAT contract/oracle fixture so compiler bootstrap and guarded-indexing/recursion differential tests remain 100% self-contained.

## Local Rust + Aeneas Toolchain Readiness (Pre-Implementation Probes Complete)

- [x] Rebuilt sibling `/home/oguz/logicode/aeneas` (`origin/main` `f23089f4`) on `leanprover/lean4:v4.36.0` (exact toolchain match with `verleank`): built pinned Charon (`26ae19a060729925c7d9af1f140149883567b29e` at `<aeneas>/charon/bin/charon`), Aeneas binary (`<aeneas>/bin/aeneas`), and Lean backend (`<aeneas>/backends/lean`, 3,611 Lake jobs + Mathlib `v4.36.0` cache).
- [x] Verified end-to-end scratch probes: `charon cargo --preset=aeneas` → `aeneas -backend lean -split-files -emit-json` → zero-network `packagesDir`/`lake-manifest.json` build (~21s) → `#print axioms` (`[propext, Classical.choice, Quot.sound]` on arithmetic, `&mut`, loops, slices) → `lake comparator` (~15s).
- [x] Documented complete agent handoff plan in `docs/rust_aeneas_plan.md` (covering all 3 Rust+Aeneas modes inside `cli/verleank/` only, zero FFI, `core/` untouched, hardlink-staged `bwrap` `lake comparator`, and full anti-cheating verification plan).

## Rust + Aeneas Frontend (ADR-030 — COMPLETE)

- [x] **Two workflows, one pipeline (`verleank init --from rust`):** `--spec lean` (default; locked `lean/Spec.lean` over `Aeneas.Std` types; `--lock-impl` for verify-existing) and `--spec rust` (locked executable contracts in `rust/src/spec.rs`). Mode 3 of the plan (`--from lean --target rust`) was dropped at the user's request. `verleank ffi` rejects Rust projects; `--from python` / `--from lean` are unchanged.
- [x] **Implementation (all inside `cli/verleank/`, `core/` untouched):** `aeneas.py` (toolchain resolution, Charon + Aeneas runner, `translation.json` / LLBC parsing, all-`path` Lake config, hardlink staging), `rust_scaffold.py` (`init` / `sync` / `translate`, Challenge + comparator + PBT scaffolds), `rust_audit.py` (zero-trust audit), Lean-`Environment` inspector + target analysis + locked-spec closure check in `analyze.py`, safe-Rust policy in `scanner.py`, dispatch in `scaffold.py` / `audit.py` / `pbt_runner.py` / `prompt_gen.py` / `ffi_cmd.py` / `cli.py` (new `translate` subcommand; `--spec`, `--lock-impl`, `--aeneas-dir`, `pbt --rust`).
- [x] **Obligations are Aeneas total-correctness WP triples** (`<Ns>.<t> args ⦃ res => Spec.<t>_post args res ⦄`; nested triples for `--spec rust`), with signatures read from Lean's elaborated `Environment`.
- [x] **Anti-cheat layers:** SHA-256 file locks; locked Lean declaration snapshots (`rust_locked_decls`) for everything generated from `types.rs` / `spec.rs`; `Environment`-level locked-spec closure check; safe-Rust policy + `-F unsafe-code`; byte-for-byte re-translation; from-scratch staged build + `#print axioms` + `bwrap` `lake comparator`; `cargo test` PBT.
- [x] **Showcase `projects/rust_isqrt/`** (`isqrt` with a `while` loop, `isqrt_in_place(&mut u64)`, `isqrt_rem -> SqrtRem`): `verleank audit projects/rust_isqrt` PASS; `lean_verify` on `isqrt_correct`, `isqrt_in_place_correct`, `isqrt_rem_correct` → `[propext, Classical.choice, Quot.sound]`, no warnings.
- [x] **Tests & docs:** `tests/test_rust_aeneas.py` (16 offline unit tests + 9 end-to-end tests covering both modes and tampering: edited translation, `unsafe` / `cfg` / `build.rs` / `.cargo/config`, weakened spec, `sorry` / `axiom`, leftover `todo!()`, inline `mod spec` shadowing, spec depending on agent code, `--lock-impl`), `docs/rust_aeneas_guide.md`, README §4, `AGENTS.md` §1, ADR-030.
- **Known limitations:** verification targets must be monomorphic crate-root functions; `lean/Proof.lean` must be a single self-contained file; only what Aeneas models of `std` is usable (opaque templates are rejected); Charon + Aeneas and the Aeneas Lean standard-library model are trusted (reported in the TCB footprint); the Aeneas checkout must be built on the same pinned Lean toolchain.

---

## pyspec / Lowering / FFI Soundness Audit (ADR-031 — COMPLETE)

- [x] Adversarial audit of the Stage 2 checker, Python→Lean lowering and printer, and the Lean→Python FFI. Every confirmed divergence is now either rejected by Stage 2 (pinned in `tests/test_checker_soundness.py`) or fails closed in Lean (`set_option autoImplicit false` in every generated module).
- [x] Checker rules added:
  - name discipline: reserved, builtin and Lean-prelude names; temporary shapes; ASCII only; no import aliases of reserved names; no forward references; no unknown callees;
  - strict contract-lambda binding;
  - `is` only against `None`; `~` only on `Prop`; `str(int)` only in contracts;
  - guarded contract and `@spec` subscripts;
  - strict frozen dataclasses; no nested trailing tuples; sum variants are not types;
  - suppression comments banned; a `ty` crash fails closed.
- [x] FFI fixes:
  - nested `Option` / `Option Unit` rejected;
  - unique Python class names across the ADT closure;
  - `Sequence`-only list encoders and exact dataclass field matching;
  - decoder depth capped at 1000.
- [x] `verleank audit`:
  - re-derives `FFIExports.lean`, the shim, the wrapper and the `.so` byte for byte (`link_extension_module` is reproducible);
  - runs FFI binary PBT for Lean-origin projects as well;
  - reports a spec fingerprint, which can be pinned with `--expect-fingerprint`.
- [x] Tamper test on `projects/sat_solver`: a wrapper edit plus a matching `locks.json` hash fails `ffi_binary_integrity`, and a wrong `--expect-fingerprint` fails `spec_fingerprint`.
- [x] Regenerated `TranspilerCore.lean`, `FFI/Transpiler.lean`, `GeneratedSpecs/*.lean`; re-synced and re-built the FFI for `projects/sat_solver`.
- Verification (2026-12-08):
  - `./scripts/verify_lean.sh` exit 0 (core and examples kernel replay; `core_pbt` 20/20; `benchmark_pbt` 16/16).
  - `lean_verify` on `TranspilerProof.transpile_func_preserves_semantics` and `TranspilerProof.lower_logic_decl_preserves_formulas` shows standard axioms only.
  - `uv run verleank audit projects/sat_solver` PASS (fingerprint `fbca2e60…`).
  - `uv run verleank audit projects/rust_isqrt` PASS (fingerprint `eee640c7…`).
  - `ty` clean; `uv run pytest tests` 262 passed (full run 261 plus the re-run of the Rust E2E test after its check list was updated).
- Known limits (not silent divergences):
  - `while` loops are verified for partial correctness only (accepted design) and `variant(...)` is optional on them; recursive functions must prove termination to compile.
  - CPython recursion and `int`→`str` digit limits raise on the Python side.
  - Hardening ideas not done: `len(str)` lowering review, `Inhabited` for generated sums.

## Sandboxed Audit Elaboration & Optional `while` Variant (ADR-031 follow-up, ADR-032 — COMPLETE)

- [x] `while` loops: `variant(...)` is optional. `PSWhile`/`LSWhile` carry `variants`; the proof model `execWhile` is `Lean.Loop.forIn` (`execWhile_unfold` proves exact iteration). Plain `while cond do` is printed without a variant. `core_pbt` 21/21 includes the bogus-variant regression.
- [x] `verleank audit` elaborates and runs agent Lean code only inside `bwrap` (`cli/verleank/lean_sandbox.py`, `lean_sandbox` check, `--allow-unsandboxed` → TAINTED). Staging ignores `lakefile.lean`. `tests/test_lean_sandbox.py` covers the policy and an escape attempt (home read, writes outside `.lake`, network, environment secrets).
- Verification (2026-12-12):
  - `./scripts/verify_lean.sh` exit 0 after the Lean changes.
  - `lean_verify` on `execWhile_unfold`, `lower_stmt_preserves_semantics` and `transpile_func_preserves_semantics` shows standard axioms only.
  - `uv run verleank audit` PASS for `projects/sat_solver` and `projects/rust_isqrt`, both sandboxed.

## Concrete Starting Task for Next Session

Nothing is committed yet: review the working tree, which holds the Rust frontend (ADR-030), the soundness audit (ADR-031) and the audit sandbox (ADR-032), and commit it in logical milestones. Then consider:
1. Make `verleank sync` print the spec fingerprint, so users record it at spec-review time.
2. Sandbox the remaining agent-code execution in the audit (Python Hypothesis PBT importing the FFI `.so`, Rust `cargo test`) and freeze trusted build outputs while agent modules build (ADR-032).
3. Audit the remaining `ast_lower.py` paths flagged as hardening only: `len(str)`, string indexing, and `Inhabited` for sums.
