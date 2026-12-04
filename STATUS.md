# STATUS.md — Antigravity Progress & Handoff State

* **Active Phase:** **ALL PHASES COMPLETE** (Phase 1, Phase 2, Phase 2.5, Phase 3, and Phase 4)
* **Pinned Toolchain:** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`)
* **Pinned `Plausible`:** `leanprover-community/plausible` @ `v4.36.0` (`054b228ce0ac61d767c6e71ba73a24728f191b72`)
* **Python Environment:** `uv 0.12.21` (`python/pyproject.toml` + `python/uv.lock` -> `python/.venv`, Python 3.13.5, `ty 1.1.0`, `hypothesis 6.170.28`, `pytest 9.2.0`; no `mypy`/`pyright`)
* **Last Verification Gate Runs:**
  * `./scripts/verify_lean.sh` — **PASS** (exit code `0`, 90 jobs including `FFI`, kernel accepted with `{Classical.choice, propext, Quot.sound}`, 25/25 `Plausible` PBT passed)
  * `uv run --project python --offline ty check --project python --error-on-warning python/pyspec python/scripts python/tests agent` — **PASS** (`All checks passed!`)
  * `uv run --project python --offline pytest -c python/pyproject.toml -v python/tests agent/tests` — **PASS** (`88 passed, 0 failed, 0 skipped`: 54 unit/checker/PBT/round-trip + 4 CPython-vs-Lean `#eval` differential + 10 ADT/`match`/self-hosting/bootstrap differential + 11 Phase 3 agent security-gate & dual-path end-to-end loop + 9 Phase 4 native C FFI & binary PBT tests)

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
* **Phase 4 (`FFI.Exports.*`):** `agPyTransform_eq_spec` — `trust: "standard"`, axioms `[propext, Classical.choice, Quot.sound]`, `warnings: []`.

### `./scripts/verify_lean.sh` Output (Exit Code `0`)
```text
Build completed successfully (90 jobs).
Resolving dependencies
Building and exporting
Running Lean default kernel on solution
Lean default kernel accepts the solution
Uses axioms: Classical.choice, propext, Quot.sound
...
PBT Summary: 25 passed, 0 failed.
```

### Python Static & Test Suite Outputs (`uv` + `ty`)
```text
$ uv run --project python --offline ty check --project python --error-on-warning python/pyspec python/scripts python/tests agent
All checks passed!

$ uv run --project python --offline pytest -c python/pyproject.toml -v python/tests/test_checker.py python/tests/test_pbt.py python/tests/test_roundtrip.py
54 passed in 3.36s

$ uv run --project python --offline pytest -c python/pyproject.toml -v python/tests/test_differential.py python/tests/test_transpiler_selfhost.py agent/tests/test_agent.py
25 passed in 54.80s

$ uv run --project python --offline pytest -c python/pyproject.toml -v python/tests/test_ffi.py
9 passed in 15.64s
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
- [x] `lean/FFI/ag_runtime.h`: Self-contained Lean 4.36.0 C runtime initialization (`ag_init_lean_module`) and refcount-safe marshaling helpers (`int64_t`/`uint64_t`/`Bool`/`String`/`Array Int`/`Array Nat`/CSR `Graph`/`Option`/`Except PyError` -> `AG_ERR_*`).
- [x] `lean/FFI/Exports.lean` + `lean/FFI.lean` + `lean/lakefile.toml`: Verified `@[export]` wrappers for all 6 Phase 1 benchmarks (`ag_isqrt`, `ag_binary_search`, `ag_sort`, `ag_prefix_sums`, `ag_max_window_sum`, `ag_py_transform` with `theorem agPyTransform_eq_spec`, `ag_reach`), added as `[[lean_lib]] name = "FFI"` in `defaultTargets` (keeping `SpecCore` untouched and `PyCompat`-free).
- [x] `python/pyspec/ffi_gen.py`: Deterministic generators (`generate_lean_exports`, `generate_c_shim`, `generate_python_wrapper` passing `ty --error-on-warning`), transitive `.lake/build/ir/**/*.c` discovery, automatic `initialize_*` detection, `cc -shared -fPIC -O2` RPATH `.so`/`.dylib` builder (`build_shared_library`), and `BENCHMARKS_FFI_SPEC` preset.
- [x] `python/pyspec/pbt.py`: Added `check_compiled_binary` hooking Hypothesis contract PBT and optional naive-spec differential fuzzing directly onto compiled `.so`/`.dylib` wrappers.
- [x] `python/tests/test_ffi.py`: 9 tests covering deterministic `ty`-clean codegen, Hypothesis binary PBT & differential fuzzing across all 6 compiled benchmarks, exact CPython exception parity (`IndexError`, `ZeroDivisionError`, `ValueError`, `KeyError`), >10× measured native speedup on `max_window_sum`, fresh standalone `emit_lean_exports=True` compilation (`str`, `list[nat]`, fallible `Except`), and a 5,000-iteration marshaling stress loop.

---

## Project Status Summary
All planned phases in `PLAN.md` (Phases 1, 2, 2.5, 3, and 4) are complete and 100% green across Lean (`./scripts/verify_lean.sh`) and Python (`uv` + `ty` + `pytest`). Future extensions can build directly on this foundation (e.g., live LLM benchmark runs via `python -m agent run`, extending `TranspilerCore` semantic preservation to full statements, or exporting additional `pyspec` ADT types across C FFI).
