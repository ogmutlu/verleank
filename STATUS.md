# STATUS.md — verleank Progress & Handoff State

* **Active phase** Phases 1–4, Transpiler Slice 2, the native backend, and the CLI are complete. SAT Step 1 is ready to start.
* **Pinned Toolchain:** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`)
* **Pinned `Plausible`:** `leanprover-community/plausible` @ `v4.36.0` (`054b228ce0ac61d767c6e71ba73a24728f191b72`)
* **Python Environment:** `uv 0.12.21` (`python/pyproject.toml` + `python/uv.lock` -> `python/.venv`, Python 3.13.5, `ty 1.1.0`, `hypothesis 6.170.28`, `pytest 9.2.0`; no `mypy`/`pyright`)
* **Latest verification gates**
  * `./scripts/verify_lean.sh` exited 0 after 94 build jobs. Independent kernel replay accepted `propext`, `Classical.choice`, and `Quot.sound` only. Plausible reported 37 passed and 0 failed.
  * `uv run --project python --offline --frozen --no-sync ty check --project python --error-on-warning python/pyspec python/verleank python/scripts python/tests agent` reported `All checks passed!`.
  * `uv run --project python --offline --frozen --no-sync pytest -c python/pyproject.toml -v python/tests agent/tests` reported 123 passed in 449.52s.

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
* **Phase 4 (`FFI.Exports.*`):** `verleankPyTransform_eq_spec` — `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`.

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

## Phase 3 Checklist: AI Optimization & Proof Loop (`agent/`) (COMPLETE)

### Framework-Free Harness, Anti-Cheating Gate & Dual-Path Loop
- [x] `agent/style_guide.md`: Curated Lean 4.36.0 performance & verification style guide (Perceus single-owner `Array` updates, `UInt64`/`USize`, `while ... decreasing` + external `vcgen invariants`, `Lean.Order.meet_prop_eq_and`, `SpecCore`/`PyCompat` lemmas, strict anti-cheating rules).
- [x] `agent/task.py`: `OptimizationTask`, `ChallengeSpec`, `PBTSpec`, `BenchmarkSpec`, `make_lean_benchmark_source` (anti-LICM `iterIdx` loop), and dual entry-point loaders `load_lean_task` (Path A native Lean `Spec.lean`) and `load_python_task` (Path B strict Python `spec.py` -> `pyspec.checker` `ty`+AST -> optional `pyspec.pbt` -> `py2lean`).
- [x] `agent/workspace.py`: Isolated offline Lean 4.36.0 Lake workspace manager (`SpecCore`, `PyCompat`, vendored `vendor/plausible`, read-only `0o444` + SHA-256 locked `TaskSpec.lean` & `TaskChallenge.lean`, `comparator.json`, workspace reuse for cached `.olean` builds).
- [x] `agent/diagnostics.py`: Structured parser for Lean 4.36.0 diagnostics (both `lake build` prefix & standalone formats), `vcgen` unsolved VC goals, `Plausible` counterexamples, and `#print axioms`.
- [x] `agent/benchmark.py`: Native compiled `task_bench` executable runner measuring `Impl` vs. naive `Spec` speedup (and optional CPython baseline speedup).
- [x] `agent/verifier.py`: 6-stage anti-cheating `VerifierGate` (1: SHA-256 spec integrity, 2: comment/string-aware source-escape scan, 3: fast-fail `Plausible` PBT, 4: `lake build` + `sorry` check, 5: `#print axioms` + `bwrap`-sandboxed `lake comparator`, 6: native microbenchmark gate).
- [x] `agent/prompts.py`, `agent/backends.py`, `agent/loop.py`, `agent/cli.py`: Structured prompt & repair-feedback builder, `SynthesisBackend` protocol (`ScriptedBackend`, stdlib `OpenAICompatibleBackend`, `CommandBackend`), iterative repair loop (`run_optimization_loop`), and `python -m agent` CLI (`prepare`, `verify`, `run`).
- [x] `agent/tests/test_agent.py`: 11 tests covering unit parsing/scanning/loaders/backends, live Lean 4.36.0 anti-cheating gate rejections (SHA-256 tamper, `sorry`, custom `axiom`, `native_decide`, weakened theorem via `lake comparator`), Path A 4-turn binary search repair loop (`Plausible` counterexample -> `vcgen` goal -> `sorry` blocked -> verified + `lake comparator` + `>= 2x` native speedup), and Path B Python `spec.py` -> `pyspec` -> Lean repair loop (`Plausible` -> verified + `lake comparator` + `>= 2x` vs Lean spec & `> 5x` vs CPython).
- [x] `uv` + `ty`-only toolchain migration (`python/pyproject.toml` + `python/uv.lock`, removed `mypy`/`pyright` fallback code and config).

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
- The verified subset requires a variant for `while` and rejects case guards, direct mutation of an iterated list, and executable calls to helpers inferred fallible by the checker.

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
- [x] `docs/spec_guide.md`: Concise 1-page Spec Writing Guide covering `@target`/`@spec`/`@oracle`, `bool` vs. `Prop`, strict `pyspec` rules, and idiomatic `Spec.lean` guidelines.
- [x] `python/tests/test_cli.py`: 4 comprehensive end-to-end tests (`4 passed in 44.06s`, down from 5m27s!) covering legacy project migration, no-copy `[[require]] path` workspace layout, mixed `@target`+`@oracle` Step 0 analysis & PBT, full Python-origin lifecycle with `--transpiler native` `.so` parity + idiomatic `Spec` + biconditional `SpecEquiv` verified inside `bwrap` `lake comparator` + FFI `.so` + full `audit` + 4 anti-cheating rejections (tampered `spec.py`, `native_decide` escape, weakened one-way `SpecEquiv`, stale `.so`), and full Lean-origin lifecycle (`init --from lean -> sync -> pbt -> audit`).
- [x] `python/tests/test_ffi.py`: `9 passed in 14.55s` (including fresh standalone `PyCompat` FFI `.so` build via `[[require]] name = "verleank" path = ...`).
- [x] `uv run --project python --offline ty check --project python --error-on-warning python/pyspec python/verleank python/scripts python/tests agent`: `All checks passed!`; pure Python unit suites (`test_checker`, `test_pbt`, `test_roundtrip`, `test_sat_pbt`): `59 passed`.

## verleank rename

- The installed command and distribution are `verleank`. The Lake package is `verleank`, the runtime header is `lean/FFI/verleank_runtime.h`, and the C ABI uses the `verleank_` prefix.
- The legacy project regression covers manifest and lock migration, generated scaffold refresh, preservation of a handwritten proof file, and rejection of a missing current lock. The focused CLI run reported 2 passed in 1.57s.
- The offline `uv` lock update changed only the editable distribution entry. The installed `verleank --help` and the repo-wide `ty` check passed.
- The rebuilt `libverleank_transpiler.so` reproduced all eight regenerated Lean specs byte for byte. `lean_verify` audited 143 benchmark, round-trip, and transpiler theorems with standard axioms and no issues. It also checked `FFI.Exports.verleankPyTransform_eq_spec` and `GeneratedSpecs.SatSolver.eval_lit` with standard axioms and no warnings.

## SAT Solver Project — Step 0 Checkpoint (READY FOR STEP 1)

- [x] Minimal audit-first ground-truth spec in `python/benchmarks/sat_solver.py` -> `lean/GeneratedSpecs/SatSolver.lean` (118 lines, zero `PyCompat`, zero `partial`: `Lit`, `CNF`, `SatResult`, `valid_cnf`, `eval_lit`, `eval_clause`, `eval_cnf`, `valid_sat_result`, `solve_sat_pre/post`, total `brute_force_sat_spec` with `termination_by`/`decreasing_by`).
- [x] Step 0 Hypothesis PBT in `python/tests/test_sat_pbt.py` (200 `pyspec.pbt.check_function` examples + 300 exhaustive soundness & completeness CNFs + edge cases & `PHP(3, 2)` + mutation test) + registered in `python/tests/test_roundtrip.py`.

---

## Concrete Starting Task for Next Session

Build and verify textbook DPLL in `lean/Benchmarks/SatSolver/{Spec,Impl,Proof}.lean` against the generated `solve_sat_post`. Use the compiled brute-force oracle for differential testing, then refine DPLL to the trail-based solver.
