# STATUS.md — verleank Progress & Handoff State

* **Active phase** Phases 1–4, Transpiler Slice 2, the native backend, the CLI, the optional Rust + Aeneas frontend (ADR-030), the pyspec/FFI soundness audit (ADR-031), sandboxed audit elaboration (ADR-032), the NumPy bug-hunt → Python-spec Rust verification → `TimeM` complexity → PyO3/`rust-numpy` FFI pipeline (ADR-033), and verified-optimization benchmarking (`verleank bench`, ADR-034) are complete.
* **Pinned Toolchain:** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`)
* **Pinned `Plausible`:** `leanprover-community/plausible` @ `v4.36.0` (`054b228ce0ac61d767c6e71ba73a24728f191b72`)
* **Python Environment:** root `uv 0.12.21` (`pyproject.toml` + `uv.lock` -> `.venv`, Python 3.13.5, `ty 1.1.0`, `hypothesis 6.170.28`, `pytest 9.2.0`; no `mypy`/`pyright`)
* **Latest verification gates**
  * `./scripts/verify_lean.sh` exited `0`:
    * `core/lean` (TCB): `lake build` (32 jobs, including binary `FFI.Transpiler` and `ContractProof`), `bwrap` `lake check` accepted (`Classical.choice`, `propext`, `Quot.sound`), `lake test` (`core_pbt`: `21 passed, 0 failed`).
    * `examples/lean`: `lake build` (76 jobs), staged `bwrap` `lake check` accepted (`Classical.choice`, `propext`, `Quot.sound`), `lake test` (`benchmark_pbt`: `16 passed, 0 failed`).
  * `lean_verify` audited new and updated theorems/exports (`FFI.Codec.decUnit_encUnit`, `FFI.Codec.decProd_encProd`, `FFI.Transpiler.export_transpile_module`, `FFIExports.export_solve_sat_sound`, `ContractProof.{lower_form_sound,contract_sound,lower_logic_decl_sound}`) — all `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]` (or subset), `warnings: []` (zero `Lean.Elab` warnings).
  * `uv run --offline --frozen --no-sync ty check --error-on-warning core/python/pyspec cli/verleank scripts tests` reported `All checks passed!`.
  * `pytest` over all of `tests`, run in parallel groups (2026-12-22): `386 passed, 3 skipped, 13 xfailed`, 0 failed. The 3 skipped tests need NumPy; `uv run --with numpy pytest tests/test_contract_fuzz.py -k 'wrapper or struct_fields or arrays_are or default'` reported `16 passed`. The `xfail`s are the thirteen contract forms that do not compile in Lean.
  * `verleank audit` reported `PASS` for `projects/sat_solver`, `projects/rust_isqrt` and `projects/numpy_verified`.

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

## Bug-Hunting (`verleank hunt`), Rust + Python Specs (`RustBridge`), `TimeM` Complexity Proofs & PyO3/`rust-numpy` FFI (ADR-033 — COMPLETE)

- [x] **M1 (`verleank hunt`):** Added `cli/verleank/hunt.py`, `[hunt]` config in `manifest.py`, boundary strategies + `pbt/counterexamples.json` persistence in `pbt.py`, `verleank hunt` CLI (`--save`, `--repro`, `--with`, `--python-bin`, `--timeout`), and automatic FFI counterexample replay in `pbt/test_spec_pbt.py`. Runs untrusted `pbt/sut.py` inside a warm isolated worker subprocess with per-call `SIGKILL` watchdog timeouts. (`tests/test_hunt.py`: 5/5 passed.)
- [x] **M2 (`--from rust --spec python` + `RustBridge.lean`):** Transpiles `spec/spec.py` → locked `lean/GeneratedSpec.lean` + locked `lean/RustBridge.lean` bridging `Aeneas.Std` machine scalars, `Slice`, `alloc.vec.Vec`, `Option`, and tuples to mathematical `pyspec` Lean types, with dual all-`path` Lake dependencies (`aeneas` + staged `verleank/SpecCore`) and `retranspile_determinism` in `verleank audit`. (`tests/test_rust_python_spec.py`: 3/3 passed including full E2E.)
- [x] **M3 (Self-contained CSLib-compatible `TimeM` + complexity anti-cheat):** Added `cli/verleank/time_spec.py` emitting locked `lean/TimeM.lean` (`TimeM T α`, `TimeM.loopIter`, kernel-verified `TimeM.loopIter_spec_decr`) and mechanically derived `lean/TimedFuns.lean` from `Funs.lean` whenever `<target>_time_bound` is declared; added `time_complexity_policy` Environment audit rejecting hidden inner loops or recursion in loop bodies/setup. (`tests/test_time_m.py`: 3/3 passed including E2E + hidden-loop rejection.)
- [x] **M4 (Zero-copy Rust PyO3 + `rust-numpy` FFI):** Added `cli/verleank/rust_ffi.py` generating `dist/py_bridge/` (`pyo3 = "0.25"`, `numpy = "0.25"` when slices/`Vec`s are present, zero handwritten `unsafe`) and `dist/<pkg>_ffi.py` enforcing decidable `@requires` (`ValueError`); wired into `verleank ffi [--bench]`, `verleank pbt --ffi`, and `verleank audit` (`ffi_binary_integrity` checking source-hash freshness, byte-for-byte bridge/wrapper determinism, artifact SHA-256 locks, and FFI binary PBT + counterexample replay). (`tests/test_rust_ffi.py`: 4/4 passed including E2E build/precondition/audit/tamper.)
- [x] **M5 (`projects/numpy_verified/` showcase):**
  - `verleank hunt projects/numpy_verified --save` automatically discovered and saved both real same-dtype `int64` NumPy bugs against pure `spec/spec.py`:
    1. `arange_i64`: `np.arange(-9223372036854775808, 0, -9223372036854775808, dtype=np.int64)` returned `[-9223372036854775808]` instead of `[]` (`ensures[0]`), alongside the `2^53 + 1` float64 precision drop bug.
    2. `take_wrap`: `np.take([4217799621496, 8589934591], [4217799621496], mode="wrap")` hung past timeout and was killed via `SIGKILL` (C-level `while (tmp >= max_item) tmp -= max_item` DoS loop).
  - `verleank hunt projects/numpy_verified --repro` reproduced 2/2 saved bugs cleanly.
  - Verified safe Rust in `projects/numpy_verified/rust/src/lib.rs` (zero `unsafe`, zero overflow, O(1) Euclidean wrap modulo, exact integer `arange_len` with guarded `cur += step`) + `projects/numpy_verified/lean/Proof.lean`:
    - `lean_verify` on `take_wrap_correct`, `take_wrap_time_bound`, `arange_i64_correct`, `arange_i64_time_bound` → all `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`.
  - `verleank ffi projects/numpy_verified --bench`: built `_numpy_verified_py.cpython-313-x86_64-linux-gnu.so` + `numpy_verified_ffi.py`, passed 4/4 FFI binary PBT + NumPy counterexample replay in 0.55s (`take_wrap`: 0.46ms on 200k elements vs NumPy 0.24ms and infinite speedup on `±2^63`; `arange_i64`: 0.14ms on 167k elements vs NumPy 0.07ms).
  - `verleank audit projects/numpy_verified`: **PASS** across all 12 checks (`spec_fingerprint`: `34db98ad…`).
- Verification (2026-12-20):
  - `./scripts/verify_lean.sh` exited `0` (`core/lean` 29 jobs + `core_pbt` 21/21 + kernel replay; `examples/lean` 76 jobs + `benchmark_pbt` 16/16 + staged kernel replay; axioms `{Classical.choice, Quot.sound, propext}`).
  - `uv run --offline --frozen --no-sync ty check --error-on-warning core/python/pyspec cli/verleank scripts tests`: `All checks passed!`.
  - `tests/test_hunt.py` (5/5), `tests/test_rust_python_spec.py` (3/3), `tests/test_time_m.py` (3/3), `tests/test_rust_ffi.py` (4/4), `tests/test_rust_aeneas.py` (25/25), `tests/test_lean_sandbox.py` (3/3), `tests/test_cli.py` (11/11), and offline checker/scanner/PBT suites (154/154) all passed.
  - `uv run --offline --frozen --no-sync verleank audit projects/rust_isqrt`: PASS (fingerprint `eee640c7…`).
  - `uv run --offline --frozen --no-sync verleank audit projects/numpy_verified`: PASS (fingerprint `34db98ad…`).

## Verified-Optimization Benchmarking (`verleank bench`) & `projects/numpy_verified/` Optimization (ADR-034 — COMPLETE)

- [x] **`verleank bench` engine & CLI (`cli/verleank/bench.py`, `cli.py`, `manifest.py`, `analyze.py`, `prompt_gen.py`):**
  - Multi-scenario benchmark discovery (`pbt/bench.py` → `pbt/sut.py` → Python `@oracle`), isolated subprocess worker with `SIGKILL` timeout watchdog (reporting external SUT hangs as `∞x`), `gc.disable()`, adaptive warmup/batching, median/min/p95/IQR stats, pre-timing output equivalence checks, and explicit `verified (wrap)` vs `verified (raw)` `_NATIVE` overhead split.
  - Strict verification checks (`check_verified_ffi_state`) stamping `[VERIFIED]` only when FFI locks, source hashes, locked specs/benchmarks, and `Proof.lean` are clean; `--allow-unverified` marks output `[UNVERIFIED]` and disables `--save-baseline` / `--check`; `verleank ffi --allow-unverified` clears `locks.ffi_impl_sha256` and `locks.ffi_artifacts`.
  - Baseline persistence (`.verleank/bench_baseline.json` via `--save-baseline` / `--compare`), speedup goals (`[bench].min_speedup` via `--check`), lockable `pbt/bench.py` + `pbt/sut.py` (`[bench].lock = true` enforced in `verleank sync` + `verleank audit`), release ASM inspection (`--asm` reporting instruction counts and `DIV/REM` vs `SIMD` ops), `--json`, and `verleank prompt --optimize` (`prompts/optimize_task.md`).
- [x] **Rust PyO3 Release & Wrapper Optimization (`cli/verleank/rust_ffi.py`, `ffi_cmd.py`):**
  - Added `[profile.release]` (`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`) and opt-in `--native-cpu` / `[bench].native_cpu = true` (`RUSTFLAGS="-C target-cpu=native"` scoped to `dist/py_bridge/` only).
  - Cached `np.dtype` (`_DTYPE_CACHE`), `flags.c_contiguous`, and `@requires` callables (`_PRE_CACHE`) in `dist/<pkg>_ffi.py`, reducing Python wrapper overhead from ~60–80 µs to ~1–3 µs.
- [x] **Dogfooded end-to-end on `projects/numpy_verified/` (safe Rust, zero `unsafe`, locked `pbt/bench.py`):**
  - **`arange_i64`:** Pre-sized `vec![0; count]` + branch-free `wrapping_add` unlocked AVX2 SIMD auto-vectorization → **`1.32x` wrap / `1.34x` raw faster than NumPy C** (`1.23x`–`1.43x` across `step1_200k`, `step3_500k`, `neg_step_200k`; **`3.62x` vs pre-optimization baseline**).
  - **`take_wrap`:** Precomputed 128-bit Barrett reciprocal (`fast_rem_u64`, formally proved exact in Lean) + `[-n, n)` fast path + pre-sized `vec![0; m]` eliminated all `DIV/REM` instructions from the loop (`no DIV/REM, SIMD vector ops`) → **`0.83x` wrap/raw geomean vs NumPy C** (`0.94x` raw on `small_wrap_200k`, **`∞x`** on `adversarial_i64min` at `0.0023ms` raw vs NumPy `SIGKILL`; **`1.61x` vs pre-optimization baseline**).
  - Re-proved all 4 theorems in `projects/numpy_verified/lean/Proof.lean` (`take_wrap_correct`, `take_wrap_time_bound`, `arange_i64_correct`, `arange_i64_time_bound`); all 4 passed `lean_verify` (`trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`).
- Verification (2026-12-20):
  - `./scripts/verify_lean.sh` exited `0` (`core/lean` 29 jobs + `core_pbt` 21/21 + kernel replay; `examples/lean` 76 jobs + `benchmark_pbt` 16/16 + staged kernel replay; axioms `{Classical.choice, propext, Quot.sound}`).
  - `uv run --offline --frozen --no-sync ty check --error-on-warning core/python/pyspec cli/verleank scripts tests`: `All checks passed!`.
  - `tests/test_bench.py` (4/4) + `tests/test_hunt.py` (10/10, including PEP 669 `--coverage` / `--coverage-module` in isolated & in-process modes, `SIGKILL` coverage survival, offline-first + online fallback, and `--offline` strict mode): `14 passed`.
  - `tests/test_rust_ffi.py` (4/4) + `tests/test_rust_python_spec.py` (3/3) + `tests/test_time_m.py` (3/3): `10 passed in 271.75s` (0 skipped).
  - `uv run --offline --frozen --no-sync verleank audit projects/numpy_verified`: PASS across all 12 checks (`spec_fingerprint`: `6613f568…`).
  - `uv run --offline --frozen --no-sync verleank audit projects/rust_isqrt`: PASS (`spec_fingerprint`: `eee640c7…`).
  - `uv run --offline --frozen --no-sync verleank bench projects/numpy_verified --save-baseline --check`: exit `0` (`[VERIFIED]`, both goals `[PASS]`).

## Python-Only FFI Precondition Enforcement & Conditional `export_<fn>_sound` (ADR-035 — COMPLETE)

- [x] Removed runtime precondition checking (`dec_pre_*`, `if @decide ...`, `FFI.Codec.encErr 3`) from `generate_lean_exports` (`core/python/pyspec/ffi_gen.py`) and `verleankBinarySearch` (`examples/lean/Benchmarks/FFIExports.lean`), unifying Lean FFI and Rust PyO3 FFI so neither Lean nor Rust checks preconditions at runtime.
- [x] Weakened `theorem export_<fn>_sound` to prove the conditional implication `((Pre args) → (Spec.post args (Impl args)))` (bridged via `SpecEquiv.*_pre_equiv` / `*_pre_refines` under standard axioms `{propext, Classical.choice, Quot.sound}`).
- [x] Added cached Python-side precondition enforcement (`_check_spec_pre` via `py_spec_relpath` + `py_pre_check`, and `py_pre_expr` for standalone specs such as `examples/python/benchmarks/ffi_spec.py`) in `generate_python_wrapper`, updated `cli/verleank/ffi_cmd.py` and `cli/verleank/audit.py` (`tcb.ffi_preconditions`), rebuilt `projects/sat_solver` FFI, and updated `tests/test_ffi.py` + `tests/test_cli.py`.
- Verification (2026-12-20):
  - `lean_verify` on `projects/sat_solver/lean/FFIExports.lean` (`export_solve_sat_sound`, `export_solve_dimacs_sound`): both `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`.
  - `uv run --offline --frozen --no-sync verleank audit projects/sat_solver`: PASS across all 10 checks (`spec_fingerprint`: `fbca2e60…`).
  - `ty check --error-on-warning core/python/pyspec cli/verleank scripts tests`: `All checks passed!`.
  - `tests/test_ffi.py` (15/15) + `tests/test_cli.py` (11/11): all 26 passed (0 skipped).
  - `./scripts/verify_lean.sh`: exited `0` (`core/lean` 29 jobs + `core_pbt` 21/21 + kernel replay; `examples/lean` 76 jobs + `benchmark_pbt` 16/16 + staged kernel replay; axioms `{Classical.choice, propext, Quot.sound}`).

## Idiomatic `Spec.lean` for Rust Python Specs, Readable Drop-In PBT & Auto-Generated `playground.py` (ADR-036 — COMPLETE)

- [x] **Idiomatic Aeneas `Spec.lean` + `RustBridge`-adapted `SpecEquiv.lean` for `--from rust --spec python`:**
  - Enabled `idiomatic_spec = true` by default for `verleank init --from rust --spec python` (with `--direct` opting out to `idiomatic_spec = false`) across `manifest.py`, `aeneas.py`, `analyze.py`, `rust_scaffold.py`, `rust_audit.py`, `ffi_cmd.py`, `cli.py`, and `prompt_gen.py`.
  - `Spec.lean` is written directly in **Aeneas types** (`I64`, `Usize`, `Slice`, `alloc.vec.Vec`, `<Crate>.Types` — identical in style to `--spec lean`, forbidding `GeneratedSpec`, `RustBridge`, `<Crate>.Funs`, `TimedFuns`, `TimeM`, `SpecEquiv`, and `Proof`), `SpecEquiv.lean` isolates all `RustBridge` adapter proofs (`_pre_equiv`, `_post_equiv`, `_time_bound_equiv`), and `Challenge.lean` states all main theorems (`*_correct`, `*_time_bound`) purely in `Spec` language (`Proof.lean` requires no `GeneratedSpec` or `RustBridge` import). `rust_audit.py` runs `bwrap`-sandboxed Environment closure checking on `Spec.lean` as well as `#print axioms`, `SpecEquiv` signature verification, and `bwrap` `lake comparator`.
  - Upgraded `projects/numpy_verified/` with a 54-line Aeneas-typed `lean/Spec.lean` (including `take_wrap_time_bound` and `arange_i64_time_bound`), proved all 6 adapter equivalences in `lean/SpecEquiv.lean`, and simplified `lean/Proof.lean` (all 10 theorems passed `lean_verify` with `trust: "standard"`, axioms subset of `{propext, Classical.choice, Quot.sound}`, `warnings: []`).
- [x] **Readable drop-in `pbt/test_spec_pbt.py`:** Moved boilerplate PBT runtime helpers into `cli/verleank/pbt.py` (`DEFAULT_PBT_SETTINGS`, `load_spec_module`, `assume_requires`, `check_result`, `ffi_strategy`, `unpack_args`, `replay_counterexamples`) and simplified `_render_python_pbt` to import `<pkg>_ffi as verified` directly and call `verified.<target>(...)` cleanly.
- [x] **Unified `playground.py` (retiring `sandbox.py`):** Consolidated `_render_python_sandbox` / `sandbox.py` into `render_playground_py` in `cli/verleank/scaffold.py`, wired into `verleank sync` and `verleank ffi` for both Lean and Rust projects (automatically removing obsolete autogenerated `sandbox.py` while preserving user-edited files). Emits clean drop-in imports (`import <pkg>_ffi as verified`, optional pre-FFI fallback when Python callables exist in `spec/spec.py`), side-by-side Python/FFI demo calls, counterexample replay, and `python -i` REPL support. Refreshed `projects/sat_solver/` (removed `sandbox.py`, updated `playground.py`) and verified `projects/numpy_verified/playground.py` parity.
- [x] **Docs & repo cleanup:** Removed obsolete planning drafts (`PLAN.md`, `docs/rust_aeneas_plan.md`) and updated `README.md`, `docs/rust_aeneas_guide.md`, `docs/spec_guide.md`, `docs/pyspec_subset.md`, `AGENTS.md`, and `DECISIONS.md` to document `--from rust --spec python` (Aeneas-typed `Spec.lean`), `verleank hunt`, `TimeM`, PyO3/`rust-numpy` FFI, `verleank bench`, Python-only FFI precondition enforcement, and unified `playground.py`.
- Verification (2026-12-21):
  - `lean_verify` on all 10 theorems in `projects/numpy_verified/lean/{SpecEquiv,Proof}.lean` (`SpecEquiv.{arange_i64,take_wrap}_{pre,post,time_bound}_equiv`, `{arange_i64,take_wrap}_{correct,time_bound}`): all `trust: "standard"`, axioms subset of `{propext, Classical.choice, Quot.sound}`, `warnings: []`.
  - `uv run --offline --frozen --no-sync verleank audit projects/numpy_verified`: PASS across all 12 checks (`spec_fingerprint`: `6f51c6b4…`, `SpecEquiv` ↔ + `bwrap` closure on `Spec.lean` + `lake_comparator` + `time_complexity_policy` + PyO3 FFI 4/4 PASS).
  - `uv run --offline --frozen --no-sync verleank audit projects/sat_solver`: PASS across all 10 checks (`spec_fingerprint`: `fbca2e60…`).
  - `uv run --offline --frozen --no-sync ty check --error-on-warning core/python/pyspec cli/verleank scripts tests`: `All checks passed!`.
  - `uv run --offline --frozen --no-sync pytest -v tests/test_rust_python_spec.py`: `5 passed in 137.84s` (0 failed, 0 skipped; plus earlier `tests/test_cli.py` + `tests/test_rust_ffi.py` + `tests/test_rust_python_spec.py` 20/20 passed).
  - `./scripts/verify_lean.sh`: exited `0` (`core/lean` 29 jobs + kernel replay + `core_pbt` 21/21; `examples/lean` 76 jobs + staged kernel replay + `benchmark_pbt` 16/16; axioms `{Classical.choice, propext, Quot.sound}`).

## Unified Orthogonal CLI (`--spec` × `--impl` × `--spec-mode`), User-Locked `extend` Mode & `Spec.<name>_prop` (ADR-037 — COMPLETE)

- [x] **Retired overlapping flags & decorator:** Removed `--from`, `--direct`, and `@lean_spec` (`core/python/pyspec/{__init__,decorators,checker}.py`) in favor of three orthogonal options on `verleank init`: `--spec {python,lean,rust}` (default `python`), `--impl {lean,rust,python}` (default `lean`), and `--spec-mode {idiomatic,extend,direct}` (`idiomatic` default for `--spec python`, `direct` default for `--spec rust`, N/A/rejected for `--spec lean`), plus `--spec-mode` override on `verleank sync` (to graduate `idiomatic` → `extend`). Generalized `--lock-impl` to support both `--impl rust` and `--impl lean`.
- [x] **7 valid `(--spec, --impl)` workflows & clean manifest format (`cli/verleank/manifest.py`):** Serializes clean `spec`, `impl`, `spec_mode`, `lock_impl`, and `[[props]]` in `verleank.toml` (with backward-compatible reader for legacy `origin`/`idiomatic_spec`/`[rust].spec_source`), adding `--spec lean --impl python` (executable Python verified directly against locked `lean/Spec.lean` with no `Impl.lean` or `SpecEquiv.lean`) and `--spec rust --impl rust --spec-mode idiomatic|extend`.
- [x] **First-class `--spec-mode extend` with direct `import Spec` (`cli/verleank/{analyze,scaffold,audit,ffi_cmd,rust_scaffold,rust_audit,aeneas,prompt_gen}.py`):**
  - Under `--spec-mode extend` and `--spec lean`, `lean/Spec.lean` is user-owned and SHA-256 locked, `Challenge.lean` directly does `import Spec` (zero `Spec.* := sorry` holes, zero `Spec.*` in `comparator.json` `definition_names`), and `SpecEquiv.lean` proves one-way Hoare-consequence implications (`primary.pre → Spec.pre`, `Spec.post → primary.post` / `→ res = primary.spec`, `Spec.time_bound ≤ primary.time_bound`).
  - Supports extra Lean-only `Spec.<extra>_post` targets (for `--impl lean` and `--impl rust`, no `SpecEquiv` needed) and standalone `Spec.<name>_prop (args...) : Prop` theorem obligations (`PropSpec`), audited via `#print axioms` and `bwrap` `lake comparator`.
- [x] **Migrated showcase projects, tests & docs:** Re-synced `projects/{sat_solver,rust_isqrt,numpy_verified}` to the unified manifest schema; updated `README.md`, `docs/spec_guide.md`, `docs/rust_aeneas_guide.md`, `docs/pyspec_subset.md`, `AGENTS.md`, and `DECISIONS.md` (ADR-037); added full E2E tests for `--spec-mode extend` (Lean & Rust with extra targets + `Spec.*_prop` + tamper checks), `--spec lean --impl python` + FFI, and `--spec lean --impl lean --lock-impl`.
- Verification (2026-12-21):
  - `uv run --offline --frozen --no-sync ty check --error-on-warning core/python/pyspec cli/verleank scripts tests`: `All checks passed!`.
  - `./scripts/verify_lean.sh`: exited `0` (`core/lean` 29 jobs + kernel replay + `core_pbt` 21/21; `examples/lean` 76 jobs + staged kernel replay + `benchmark_pbt` 16/16; axioms `{Classical.choice, propext, Quot.sound}`).
  - `uv run --offline --frozen --no-sync verleank audit projects/sat_solver`: PASS (`python->lean`, fingerprint `fbca2e60…`).
  - `uv run --offline --frozen --no-sync verleank audit projects/rust_isqrt`: PASS (`lean->rust`, fingerprint `eee640c7…`).
  - `uv run --offline --frozen --no-sync verleank audit projects/numpy_verified`: PASS (`python->rust`, fingerprint `6f51c6b4…`).
  - `uv run --offline --frozen --no-sync pytest -v tests`: **294 passed in 963.41s** (0 failed, 0 skipped).

## Audit Sandbox, Structs/Enums for Rust, Contract Lowering Fixes & Random Contracts (ADR-038..042 — COMPLETE)

- [x] **Audit sandbox (ADR-038):** every audit step that elaborates, builds or runs agent code (Lean, `cargo`, Charon, Python/FFI tests) runs inside `bwrap` (`cli/verleank/sandbox.py`).
- [x] **Structs and enums with a Python spec and Rust (ADR-039):** `RustBridge.lean` and the PyO3 wrapper match dataclasses and unions to Rust types by name (`cli/verleank/rust_types.py`); generated `Arbitrary` implementations for `spec_pbt.rs`.
- [x] **Contract lowering and `@requires` checks (ADR-040, `core/`):** tuple indexing and boolean tuple elements in contract lambdas; wrappers rebuild user classes before the check. `projects/sat_solver/dist` rebuilt.
- [x] **Random contracts (ADR-041):** `tests/contract_fuzz.py`, `tests/test_contract_fuzz.py`. No contract that compiled had a different truth value in Lean. Both tests also passed on extra seeds, and they catch the re-planted ADR-040 class bug and ten other planted translation bugs.
- [x] **Exact values for `@requires` (ADR-042):** both wrappers convert arguments by declared type before the check; `projects/{sat_solver,numpy_verified}` rebuilt.
- **Known issues:**
  - (strict `xfail` tests in `tests/test_contract_fuzz.py`) Nine contract forms pass the checker but produce Lean that does not compile (for example `len(<str>)` and `x if c else None`).
- Verification (2026-12-22): `ty` `All checks passed!`; `pytest` `341 passed, 2 skipped, 11 xfailed`; `./scripts/verify_lean.sh` exited `0` (`core_pbt` 21/21, `benchmark_pbt` 16/16, axioms `{Classical.choice, propext, Quot.sound}`); `scripts/generate_specs.py` changed nothing; audits PASS: `sat_solver` (`fbca2e60…`), `rust_isqrt` (`eee640c7…`), `numpy_verified` (`6f51c6b4…`).

## Preconditions Left to the Caller & Verified Contract Translation (ADR-043..047 — COMPLETE)

- [x] **Preconditions (ADR-043):** the wrappers no longer check `@requires` by default; `CHECK_REQUIRES = True` turns the check on, and it warns when `spec/spec.py` or the function in it is missing. The audit report calls preconditions the caller's responsibility.
- [x] **Contract translation (ADR-044):** `ast_lower.py` builds a `PyForm`; `lower_form` in `transpiler_core.py` translates it; `core/lean/ContractProof.lean` proves that the Lean formula means what the Python contract means (`lower_form_sound`, `contract_sound`, `lower_logic_decl_sound`).
  - `lean_verify` on all three: `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`.
  - Generated Lean is byte-identical for all specs in the repository and 1,500 random contracts.
- [x] **Comparison with CPython, lambdas and `match` (ADR-045):** `tests/test_contract_fuzz.py` compares the proof's definition of Python's meaning (`evalWith`) with CPython. The proof now covers lambdas in `count_p` / `forall_in_range` / `exists_in_range`, and `match`.
  - Covers all 19 contracts and 8 helper definitions in `examples/` and `projects/`.
  - The proof fails for 12 of 14 planted translation bugs; the other two are harmless (ADR-045).
- [x] **Optionals (ADR-046):** fixed two bugs where accepted Python meant something else in Lean: `as` patterns on optionals, and optionals inside optionals (now rejected).
- [x] **`all`, `any` and list comprehensions everywhere (ADR-047):** all three work in function bodies and in contracts, also as `all([...])` and `all(flags)`. `ContractProof.lean` covers comprehensions; the same random expressions are now also tested as function bodies against CPython.
- **Known issue:** thirteen contract forms pass the checker but produce Lean that does not compile (strict `xfail` tests in `tests/test_contract_fuzz.py`). They cannot cause a wrong proof, so they have low priority.
- **`lean_verify` after regenerating `TranspilerCore.lean`:** the editor server may still use the old build and report `sorryAx`. Repeat the call, or use `#print axioms` on the built files.
- **Not covered by the proof:** a named function as the predicate of `count_p` / `forall_in_range` / `exists_in_range`; `len` of a string. `forall` / `exists` are covered, but their definition cannot be compared with CPython.
- Verification (2026-12-22): `ty` `All checks passed!`; `pytest` over all of `tests` in parallel groups: `386 passed, 3 skipped, 13 xfailed`, 0 failed (the 3 skipped need NumPy and pass with `uv run --with numpy`); `./scripts/verify_lean.sh` exited `0` (`core/lean` 32 jobs, `core_pbt` 21/21, `examples/lean` 76 jobs, `benchmark_pbt` 16/16, kernel replay accepted, axioms `{Classical.choice, propext, Quot.sound}`); audits PASS: `sat_solver` (`fbca2e60…`), `rust_isqrt` (`eee640c7…`), `numpy_verified` (`6f51c6b4…`).

## YAML String Writer Case Study (COMPLETE)

- [x] **Two implementations of one Python contract:** `projects/yaml_verified` (`--impl rust`) and `projects/yaml_verified_lean` (`--impl lean`), with byte-identical `spec/spec.py`. The contract: `read_quoted(write_quoted(text, ...)) == text`.
- [x] **The bug it fixes:** PyYAML 6.0.5 changes some strings when the indentation is at least as wide as the line. `verleank hunt projects/yaml_verified` finds it; `verified_yaml.py` plugs the Rust writer into PyYAML.
- [x] **Comparison of PyYAML, Rust and Lean** (speed and proof effort): `docs/yaml_case_study.md`.
- [x] **Fix in `cli/verleank/rust_ffi.py`:** with `CHECK_REQUIRES = True`, the Rust wrapper crashed if `spec.py` defined dataclasses that no target uses as a parameter or result. `numpy_verified` was rebuilt because its wrapper contains the same code.
- **Known limit:** for `--impl lean`, converting `list[int]` between Python and Lean takes about 95% of a call with 10,000 numbers. This is accepted: a faster conversion was tried and dropped, because it made `FFI/Codec.lean` too complicated.
- `lean_verify` on both `write_quoted_correct`: `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`.
- **Verification (2026-12-22):** `uv run pytest tests` (run in parallel groups): 388 passed, 3 skipped (need NumPy; they pass with `--with numpy`), 13 xfailed (contract forms that Lean does not compile, ADR-045/047). `ty check --error-on-warning`: passed. `./scripts/verify_lean.sh`: exit 0. `verleank audit`: PASS for `sat_solver`, `rust_isqrt`, `numpy_verified`, `yaml_verified` and `yaml_verified_lean`.

## Small YAML Dumper (COMPLETE)

- [x] **`projects/yaml_dump_verified`** (`--spec python --impl lean --spec-mode direct`): a dumper for None, booleans, whole numbers, text, lists and dictionaries, on one line. The contract: `read_document(dump(value)) == value`.
- [x] `small_yaml.py` offers `safe_dump(data)` for Python data (tested, not proved). Limits and coverage: `docs/yaml_case_study.md`, section 6.
- **The reader in `spec/spec.py` is the part to review by eye:** the proof cannot find a mistake in it. `pbt/test_domain_pbt.py` compares it with PyYAML's loaders on every small document, every character and escape, and random damage; it catches six of six planted mistakes.
- **`verleank audit` skips the tests against PyYAML,** because PyYAML is not a dependency of this repo. Run them with `uv run --with pyyaml python -m pytest projects/yaml_dump_verified/pbt` (8 passed).
- `lean_verify` on `dump_correct`: `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`.
- **Verification (2026-12-22):** `uv run pytest tests` (run in parallel groups): 388 passed, 3 skipped (need NumPy; they pass with `--with numpy`), 13 xfailed. `ty check --error-on-warning`: passed. `./scripts/verify_lean.sh`: exit 0. `verleank audit`: PASS for `yaml_dump_verified` (`6d92f45f…`), `yaml_verified_lean` and `sat_solver`; the three Rust projects were not audited again, because nothing they use has changed.

## Checker and Lowering Accept the Same Calls (ADR-048 — COMPLETE)

- [x] **Soundness fix:** `max(xs)` and `min(xs)` in a contract became the Lean functions `max xs` and `min xs`, so `max(r) != max(xs)` could be proved although Python says `False`. The checker now rejects these calls, and the lowering rejects every unknown function name in a formula. No spec in this repository used them.
- [x] **Earlier errors:** calls that the lowering does not translate (`xs.index(v)`, `xs.count(v)`, `list(xs)`, `range` with a step, ...) are now rejected by the checker with a line number and a replacement.
- [x] Generated Lean is byte-identical for every spec in the repository. 24 of the 30 new test cases in `tests/test_checker_soundness.py` fail without the fix.
- **Do not run tests of `tests/test_rust_aeneas.py` in parallel, and do not kill them:** `test_e2e_lean_spec_full_lifecycle` fails while another audit has a `_bwrap_stage_verleank_*` folder in `aeneas/backends/lean/.lake`, and a killed audit leaves its folder behind.
- **Verification (2026-12-25):** `uv run pytest tests` (run in parallel groups): 418 passed, 3 skipped (need NumPy; they pass with `--with numpy`), 13 xfailed; `test_e2e_lean_spec_full_lifecycle` failed in the parallel run for the reason above and passed when run alone. `ty check --error-on-warning`: passed. `./scripts/verify_lean.sh`: exit 0. `verleank audit`: PASS for `sat_solver`, `yaml_verified_lean` and `yaml_dump_verified`.

## Optionals and String Lengths in Contracts (ADR-049 — COMPLETE)

- [x] **`len(s)` for a `str`** compiles in contracts and in function bodies.
- [x] **Plain values where an optional is expected** compile in contracts: `res == -a`, `a if c else None`, `[a, None]`, `a in xs`, `xs + [a]`, `Box(-a, 1)`, `res == (a > 0)` for `bool | None`.
- [x] `ContractProof.lean` covers both (`FSome`, `str_len`). `#print axioms` on `lower_form_sound`, `contract_sound` and `lower_logic_decl_sound`: `[propext, Classical.choice, Quot.sound]`.
- [x] The random contracts contain these forms. Six of the thirteen `xfail` tests are gone.
- **Known issue:** seven contract forms still pass the checker but produce Lean that does not compile.
- **Verification (2026-12-25):** `pytest` over all of `tests` in parallel groups: 418 passed, 3 skipped (need NumPy; they pass with `--with numpy`), 7 xfailed. `ty check --error-on-warning`: passed. `./scripts/verify_lean.sh`: exit 0. `verleank audit`: PASS for all six projects. Generated Lean is byte-identical for every existing spec.

## Contracts That Mix `bool` and `Prop` (ADR-050 — COMPLETE)

- [x] **Five of the seven remaining forms compile:** `(a > 0) in flags`, `b if c else holds(s, 0)`, `count_p(lambda v: v and a > 0, ...)`, `any` / `all` inside a `count_p` lambda, `case Pt(1 | 2, _)`.
- [x] **The other two are rejected with the exact expression and its line:** a comparison of unions as an argument or as the condition of an `if`. The same rule covers `forall`, `exists` and `Prop` helpers. `res == (s == Nil())`, `x is None` and `xs == []` keep working.
- [x] `ContractProof.lean` covers the changed forms. `#print axioms` on `lower_form_sound`, `contract_sound` and `lower_logic_decl_sound`: `[propext, Classical.choice, Quot.sound]`.
- [x] The random contracts contain the new forms. The seven `xfail` tests are gone.
- **Known issue (older than this change):** one strict `xfail` test, an index loop inside a loop over a literal list with an always-true condition, in a function body. `grind` runs out of time.
- **Note:** contracts with a `count_p` lambda get a different Lean text. No spec in this repository has one.
- **Verification (2026-12-25):** `pytest` over all of `tests` in parallel groups: 428 passed, 3 skipped (need NumPy; they pass with `--with numpy`), 1 xfailed. The first full run had 3 failures in `tests/test_contract_fuzz.py`, two from the changed generator and one from the known issue above; after the fix to the tests, that file was run again. `ty check --error-on-warning`: passed. `./scripts/verify_lean.sh`: exit 0. `verleank audit`: PASS for all six projects. Generated Lean is byte-identical for every existing spec.

## Shorter README & `projects/kadane` (COMPLETE)

- [x] **`README.md`** is now a short introduction with one example. The old details moved to **`docs/REFERENCE.md`** (all options, project files, audit checks, Lean tutorial, repository structure).
- [x] **`projects/kadane`** (`--spec python --impl rust`, idiomatic): largest slice sum with Kadane's algorithm, proved free of overflow, with the time bound `len(xs)`.
- **Verification (2026-12-25):** `verleank audit`: PASS for `kadane` (`6d58799b…`) and `sat_solver`. A copy of `kadane` with `dist/` also passed, including the FFI checks.
- [x] **`LICENSE`:** MIT.

## Four Fixes Found While Writing `projects/kadane` (ADR-051 — COMPLETE)

- [x] `verleank ffi` refuses Rust code that changed since the last `verleank translate`, and changed locked files (Lean and Rust). It uses the same comparison as `verleank audit` (`translation_drift`).
- [x] A Rust target can have the same name as its crate.
- [x] `numpy` is a dependency in `pyproject.toml`, so `verleank ffi` works for Rust projects after a plain install.
- [x] The audit lists the `SpecCore` predicates of Rust projects.
- **Verification (2026-12-25):** `pytest` over all of `tests` in parallel groups: 433 passed, 1 xfailed, none skipped (NumPy is now installed); `test_e2e_lean_spec_full_lifecycle` failed next to other audits, as described above, and passed when run alone. `ty check --error-on-warning`: passed. `./scripts/verify_lean.sh`: exit 0. `verleank audit`: PASS for all seven projects. A project whose Rust code changed after the proof is refused by `verleank ffi`, and one named like its function builds and passes the audit.
- **Known issue:** `verleank ffi` is slow for long lists with a Lean implementation. For 100,000 small numbers, about 20 of 31 ms go into decoding them (`FFI.Codec.decRepeatAux`) and 9 ms into encoding them in Python.

## `@oracle` Instead of a Body Next to `@ensures` (ADR-052 — COMPLETE)

- [x] `verleank sync` warns if a Lean or Rust target has both a body and `@ensures`, and suggests `@oracle`.
- [x] The `tri_sum` tutorial in `docs/REFERENCE.md` and `docs/spec_guide.md` use `...` with a separate `@oracle`.
- [x] `projects/kadane` and `README.md` use a slow version as the specification, because it is easier to read than conditions: `@spec def try_every_slice` and `@ensures(lambda xs, res: res == try_every_slice(xs))`. `SpecEquiv.lean` proves that it returns the largest sum of a slice; `Spec.lean` and `Proof.lean` did not change.
- [x] `kadane` adds in `i128`, so the limits on the length and on the numbers are gone: `@requires` only asks for a non-empty list. The proof shows that no list of `i64` numbers can overflow.
- [x] `verleank sync` prints `contract: the body (the implementation must return the same result)` for a Python target with a body and no `@ensures`. Before, it printed `contract: none`.
- [x] `README.md` shows the main part of the `sat_solver` specification as a second example. The starter templates name the result `res`, like the projects.
- **Verification (2026-12-25):** `tests/test_cli.py`: 12 passed (the other tests were not run again; only the output of `sync` and the starter templates changed). `ty check --error-on-warning`: passed. `verleank audit projects/kadane`: PASS (`9e6391c8…`). A copy with `dist/` also passed, including the FFI checks. Both starter templates and the new `tri_sum` specification sync and pass `verleank pbt --python`.

## Concrete Starting Task for Next Session

1. Optional: `verleank eval` (batch runner over Verina / AlgoVeri), a verified `np.unpackbits`, and printing the spec fingerprint during `verleank sync`.
