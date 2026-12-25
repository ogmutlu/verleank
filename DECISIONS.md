# DECISIONS.md — verleank Architecture Decision Records (ADRs)

Record every non-obvious architectural choice, Lean 4.36.0 workaround, or design trade-off here so later agents do not undo intentional design decisions.

---

## ADR-001: Native Lean 4.36.0 (`do` + `vcgen` + `grind`) Over Rust/Aeneas or a Custom DSL
* **Context:** We need fast verified implementations from high-level specs without maintaining a brittle multi-language extraction bridge or a custom imperative language inside Lean.
* **Decision:** Implement optimized code directly in Lean 4.36.0 (compiled via C/LLVM with Perceus in-place `Array` updates) and keep the Lean layer ultra-thin over native `do`-notation, `vcgen`, `requires`/`ensures`, `grind`, and `Plausible`.
* **Consequence:** Zero Charon/Aeneas overhead and full compatibility with upstream Lean 4 improvements; `SpecCore` focuses strictly on reusable spec predicates (`Decidable` + `@[grind]`/`@[spec]`), `Plausible` PBT glue, and refinement/FFI utilities.

## ADR-002: Strict Two-Layer Separation (`SpecCore` vs. `PyCompat`)
* **Context:** The Lean layer must be genuinely useful on its own for native Lean developers, not polluted by CPython quirks.
* **Decision:** Keep `SpecCore` 100% idiomatic Lean 4 and isolate Python-specific semantics (`PyError`, floored `pyDiv`/`pyMod`, negative indexing) inside `PyCompat`. Forbid `SpecCore` from importing `PyCompat`.
* **Consequence:** Pure Lean users import only `SpecCore`; `py2lean` targets `SpecCore + PyCompat`. Enforced automatically by `scripts/verify_lean.sh`.

## ADR-003: Read-Only `Spec.lean` Trust Boundary & MCP + Minimal Gate Workflow
* **Context:** Untrusted AI agents will synthesize implementations and proofs. Relying solely on intrinsic contracts inside `Impl.lean` risks silent spec weakening, while heavy CLI bash loops slow down proving.
* **Decision:** Separate each task into read-only `Spec.lean`, `Impl.lean`, and `Proof.lean`. Agents use `lean-lsp-mcp` (`lean_goal`, `lean_multi_attempt`, `lean_verify`) for inner-loop proving and run the minimal `scripts/verify_lean.sh` (`SpecCore` import check + `lake build` + `lake check` + `lake test`) as the repo-wide acceptance gate.
* **Consequence:** Fast interactive proof iteration paired with a deterministic, tool-agnostic CI gate.

## ADR-004: Lean 4.36.0 `Std.WP`, Intrinsic Contracts, and `SpecCore.PBT` Import Split
* **Context:** In Lean 4.36.0, `vcgen` and intrinsic contracts (`requires`/`ensures`/`throws`/`invariant`/`decreasing`/`assert`) require `import Std.WP` (replacing legacy `Std.Do`/`mvcgen`), monadic return types (`Id α`, `Except ε α`, etc.) with `WP` instances, explicit binder syntax on `invariant` (`invariant exit => ...` for `while`, `invariant pref suff => ...` for `for`), and explicit error type ascription on `throws (e : ε) => ...`. Additionally, `Plausible` (pinned to tag `v4.36.0`, commit `054b228ce0ac61d767c6e71ba73a24728f191b72`) imports `Lean.CoreM`.
* **Decision:**
  1. Standardize on `Std.WP`, `experimental.vcgen true`, and `experimental.intrinsic true` (enabled only where needed).
  2. Keep `SpecCore.lean` lightweight (importing only the pure spec modules `Order`, `Bag`, `Frame`, `Aggregate`, `Search`, `Refine`) while housing `Plausible` helpers in `SpecCore/PBT.lean`, imported by `Tests.PBT` (`lake test`) and users running PBT.
* **Consequence:** Pure spec/proof files and `lake check` do not pay the compile/export overhead of `Lean.CoreM`, while `SpecCore.PBT` remains part of `SpecCore` and runs on every `lake test` via `testDriver = "pbt_tests"`.

## ADR-005: `while` Loop `decreasing` in `Impl.lean` + `vcgen invariants` in `Proof.lean`
* **Context:** In Lean 4.36.0, calling manual `vcgen` on an unfolded `def` whose multi-`mut` `while` loop carries an inline `invariant` clause triggers an internal elaborator error (`unexpected let-declaration term during structural definitional equality ... pre-process and zeta-reduce them`). Intrinsic `def ... ensures ...` handles inline `invariant` cleanly, whereas separate `Proof.lean` verification requires supplying the invariant in `Proof.lean` (which also keeps `Impl.lean` clean of proof terms).
* **Decision:** In benchmark `Impl.lean` files, annotate `while` loops with `decreasing <measure>` only (ensuring totality without `partial`), and supply loop invariants externally in `Proof.lean` via `vcgen invariants · fun exit (v1, v2) => ...`. Reserve inline `requires`/`ensures`/`invariant` for self-contained helpers where desired.
* **Consequence:** Strict separation of implementation (`Impl.lean`) and verification (`Proof.lean`) works reliably with `vcgen` and `grind` under Lean 4.36.0, with zero `partial` opacity.

## ADR-006: `SpecCore` & `PyCompat` Ergonomic Choices Validated on Phase 1 Benchmarks
* **Context:** Several Lean 4.36.0 subtleties surfaced while proving all 6 Phase 1 benchmarks:
  1. Right-recursive definitions for `SumRange`, `CountP`, `MaxRange`, and `MinRange` over `hi` yield single-step equations (`SumRange_succ`, `CountP_succ`) directly compatible with `while`/`for` loop invariants and `omega`, avoiding `List.take`/`List.drop` friction.
  2. `Std.WP.WPMonad (Except PyError)` requires the value type `α` to live in `Type` (`Type 0`, matching `PyError : Type`) so `@[spec]` lemmas on `pyGet`/`pySet` resolve `throw` cleanly under `vcgen`.
  3. Lean 4.36 core already provides `Array.Perm`, `Array.swap_perm`, and `List.decidablePerm`, so `SpecCore.Bag.Perm` wraps `Array.Perm` directly.
  4. In `vcgen` loop-body VCs with a `decreasing` measure, the invariant hypothesis has head `Lean.Order.meet`; simplify with `simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢`, and leave `Variant.ofMeasure` unfolded only by `grind` (do not unfold `Variant.ofMeasure` manually).
* **Decision:** Standardize on right-recursive `SpecCore.Aggregate` definitions, `Type 0` polymorphism in `PyCompat.Ops`/`PyCompat.Specs` (plus `PyCompat.except_ok_of_triple` and `DecidableEq (Except PyError α)`), and wrapping core `Array.Perm` in `SpecCore.Bag`.
* **Consequence:** All 6 benchmarks prove cleanly in seconds with zero brittle tactic scripts; Phase 2's `pyspec.predicates` and `py2lean` can target these stable Lean signatures 1-to-1.

## ADR-007: Phase 2 Strict Python Front End (`pyspec`, Two-Stage Checker & Deterministic `py2lean`)
* **Context:** Building the Python entry point (`pyspec`, two-stage checker, Hypothesis PBT, and `py2lean`) surfaced four concrete interactions between `mypy --strict`, Python runtime PBT, and Lean 4.36.0:
  1. Running `mypy --strict` on external or temporary files requires PEP 561 marker `python/pyspec/py.typed` and `MYPYPATH=<repo>/python`; raw `mypy --strict` also reports `[empty-body]`/`[return]` on contract-only (`...`), `@inductive`, and `@lean_spec` stubs.
  2. Evaluating an `@inductive` predicate (or a `-> Prop` `@lean_spec` stub) at runtime inside an `@ensures` clause during PBT returned `None` instead of `Prop` unless wrapped, causing `iff`/`implies` to misclassify proof-only clauses as executable `bool` failures.
  3. Lean 4.36 defaults untyped numeric literals (`0`) to `Nat`, so emitting `(0).toNat` fails (`Nat.toNat` does not exist), whereas `Int.toNat (...)` elaborates uniformly on literals and `Int` expressions.
  4. Unused parameters in generated `<fn>_pre` / `<fn>_post` trigger `linter.unusedVariables` warnings, and Python `for i in range(lo, hi)` over signed `Int` bounds must lower to total Lean loops without `Nat` underflow.
* **Decision:**
  1. Ship `python/pyspec/py.typed`, pass `MYPYPATH` in `checker.py` Stage 1, and selectively filter only `[empty-body]`/`[return]` diagnostics on AST-verified contract-only/`@inductive`/`@lean_spec` lines while keeping all real type/return errors fatal.
  2. Wrap `@inductive` (and `-> Prop` `@lean_spec`) definitions with `functools.wraps` returning `Prop(name)` so `pyspec.pbt` skips and explicitly reports non-executable clauses.
  3. Emit `Int.toNat (<expr>)` everywhere in `py2lean`, lower `for i in range(lo, hi)` to total `for _i_off in [0:Int.toNat ((hi) - (lo))] do let i : Int := (lo) + (_i_off : Int)`, prefix unused `_pre`/`_post` parameters with `_`, and emit `import PyCompat` strictly when Python ops/errors are referenced.
* **Consequence:** All 6 Phase 1 benchmarks round-trip deterministically from `python/benchmarks/*.py` to warning-free `lean/GeneratedSpecs/*.lean` (only `PyDivIndexing` imports `PyCompat`), pass Hypothesis PBT and CPython-vs-Lean differential fuzzing, and re-prove against the Phase 1 Lean implementations in `lean/Benchmarks/PyRoundtrip.lean` under standard axioms only.

## ADR-008: Adopt Astral `ty` (`>=1.0.0`) as Stage 1 Default Type Checker
* **Context:** Cold-starting `mypy --strict` per file/snippet adds ~0.5–1s latency to `check_source` / `transpile_file` and will slow down Phase 3's iterative synthesis loop, while `pyright` requires a Node.js runtime. Astral's Rust-native `ty` (`1.1.0`) ships as a standalone wheel with millisecond startup, concise structured rule codes, and opt-in soundness rules (`missing-type-argument`, `unsound-assignment`, `unsound-return`, `blanket-ignore-comment`, `possibly-unresolved-reference`, `possibly-missing-attribute`, `truthiness-test-of-none-union`), while Stage 2 already enforces explicit parameter/return annotations and bans `Any`/`cast`.
* **Decision:** Make `ty` the Stage 1 default in `python/pyspec/checker.py` (retaining `type_checker="mypy"` and `"pyright"` as selectable backends), enable all soundness rules above plus `--error-on-warning` and `-c analysis.respect-type-ignore-comments=false` (preventing `# type: ignore` and `# ty: ignore` smuggling), and filter only `invalid-implicit-return-in-function-with-stub-body` / `invalid-implicit-return` on AST-verified contract-only/`@inductive`/`@lean_spec` lines.
* **Consequence:** Stage 1 checking is ~20× faster with zero Node.js dependency, tighter ignore-comment lockdown, and full compatibility with both `ty` and `mypy --strict` across the codebase (`59/59` Python tests passing).

## ADR-009: Phase 2.5 Self-Hosted Verified Transpiler Core (ADTs, `match`, & 3-Layer Split)
* **Context:** Making the transpiler itself translatable and verifiable in Lean required extending the strict `pyspec` subset with Algebraic Data Types (recursive tagged unions), exhaustive `match` statements, tuple unpacking, `list.extend`, and `str(...)`. Three Lean 4.36.0 and architecture constraints guided the design:
  1. `deriving DecidableEq` does not apply to nested `inductive` types containing `Array`/`List` (e.g., `PECall (fn : String) (args : Array PyExpr)`), whereas `deriving Repr, BEq` works cleanly and Lean 4.36.0 proves structural/well-founded termination automatically on `Id.run do ... for a in args do ...` with zero `partial` and zero manual `termination_by`.
  2. Mutual recursion across top-level Python functions (`lower_stmt` ↔ `lower_stmts`) would require `mutual ... end` blocks in emitted Lean; inlining child-statement loops directly inside `lower_stmt` keeps every function cleanly self-recursive.
  3. Separating untrusted CPython `ast` parsing and string formatting from the semantic `PyIR -> LeanIR` lowering pass keeps the verified core 100% pure (`SpecCore`-only, zero `PyCompat`) and compact.
* **Decision:**
  1. Extend `python/pyspec/checker.py` and `python/pyspec/transpiler.py` with two-pass `TypeAlias` sum types over `@dataclass(frozen=True)` variants (emitting Lean `inductive ... deriving Repr, BEq` while preserving `deriving Repr, DecidableEq` on plain non-ADT structures), exhaustive `match` lowering, arbitrary-arity tuple unpacking, move-on-dataclass-construction ownership checks, `list.extend`, and `str(...)`.
  2. Build the 3-layer compiler pipeline: `python/pyspec/ast_lower.py` (`ast -> PyIR`), self-hosted `python/pyspec/transpiler_core.py` (`PyIR -> LeanIR`), and `python/pyspec/lean_printer.py` (`LeanIR -> Lean 4`).
  3. Self-transpile `transpiler_core.py` into `lean/GeneratedSpecs/TranspilerCore.lean` and formally prove in `lean/Benchmarks/TranspilerProof.lean`: floored-division/mod lowering soundness (`transpile_module_no_raw_divmod`), `SpecCore`/`PyCompat` import-boundary soundness (`lower_expr_pure_no_lifting` & `transpile_module_boundary_sound`), and exact big-step semantic preservation (`lower_expr_preserves_semantics`, proving identical values and left-to-right `PyError` short-circuiting under ANF monadic lifting and temporary-name hygiene).
* **Consequence:** `GeneratedSpecs.TranspilerCore` is 100% total (`0` `partial`), pure (`0` `PyCompat` imports), verified under standard axioms only (`{propext, Classical.choice, Quot.sound}`), and cross-checked against CPython via structural `BEq` bootstrap differential tests in `python/tests/test_transpiler_selfhost.py`.

## ADR-010: Phase 3 Framework-Free `agent/` Verification Harness, Isolated `bwrap` Workspaces & `uv` + `ty`-Only Toolchain
* **Context:** Implementing Phase 3 (`agent/`) raised three architectural questions:
  1. Whether to pull in an external agent framework (e.g., LangGraph) or keep the synthesis/verification harness in pure stdlib Python.
  2. How to run `lake comparator` inside its hardened `bwrap` sandbox (which hides `/home/...` outside the project root) and run `Plausible` PBT + native benchmarks without dirtying `lean/` or hitting the network.
  3. Whether `mypy` and `pyright` were still needed alongside Astral's `uv` and `ty 1.1.0`.
* **Decision:**
  1. Keep `agent/` 100% framework-free (zero external runtime deps beyond stdlib + `pyspec`) with a clean `SynthesisBackend` protocol (`ScriptedBackend`, `OpenAICompatibleBackend`, `CommandBackend`), layered anti-cheating `VerifierGate`, and pure Python iterative repair loop (`agent/loop.py`).
  2. Stage each task in an isolated offline `TaskWorkspace` copying `lean-toolchain`, `SpecCore`, `PyCompat`, and vendored `vendor/plausible` inside the workspace root, locking `TaskSpec.lean` / `TaskChallenge.lean` read-only (`0o444`) with SHA-256 verification, using `lake comparator` with `"definition_names"` + `"theorem_names"` + `"permitted_axioms"`, and passing loop-variant `iterIdx` into `task_bench` calls so Lean's LCNF compiler cannot hoist timed pure calls via LICM.
  3. Standardize the Python toolchain exclusively on Astral `uv` (`python/pyproject.toml` + `python/uv.lock`) + `ty` (`>=1.0.0`), removing `mypy` and `pyright` fallback branches and config.
  4. Note Lean 4.36.0 details handled in `agent/diagnostics.py` and `agent/verifier.py`: `lake build` formats diagnostics with leading severity (`warning: File.lean:L:C: ...`), and `native_decide` emits per-theorem axioms named `<decl>._native.native_decide.ax_*` (caught by `#print axioms` and `lake comparator` alongside static scanning).
* **Consequence:** Every anti-cheating check (SHA-256 spec lock, source escape scan, `Plausible` PBT counterexamples, `lake build` + `vcgen` goal parsing, `#print axioms`, `bwrap` `lake comparator`, and native microbenchmarks) executes cleanly offline in isolated workspaces across both native Lean and Python-generated specs, with a single pinned `uv` + `ty` Python workflow.

## ADR-011: Phase 4 Lean 4.36.0 Native C FFI ABI, Shared-Library Linking & Binary PBT
* **Context:** Exporting verified Lean 4.36.0 implementations as Python drop-in `.so`/`.dylib` shared libraries exposed four Lean 4.36.0 C-ABI details:
  1. Lean 4.36.0 module initializers take a single parameter `lean_object* initialize_<pkg>_<Module>(uint8_t builtin)` (no erased `IO` world argument) and double-underscore package names containing `_`.
  2. `@[export]` functions receive **owned** (`lean_obj_arg`) Lean heap objects (enabling Perceus refcount-1 in-place mutation inside `sortImpl`) and return owned `lean_obj_res` objects.
  3. Lean's bundled `leanc` uses a minimal sysroot lacking standard system libc headers (`<stdlib.h>`), whereas compiling generated `.c` IR + our C shim via system `cc -shared -fPIC -O2 -I$(lean --print-prefix)/include` and linking with `-L$(lean --print-prefix)/lib/lean -Wl,-rpath,... -lleanshared -lInit_shared` produces a self-contained `.so`/`.dylib` loadable via `ctypes.CDLL` with zero `LD_LIBRARY_PATH` setup.
  4. `PyDivIndexing`'s fast unboxed `UInt64` kernel (`fastTransformImpl`) refines `pyTransformSpec` conditionally under `pyTransformPre`; wrapping it in `FFI.Exports.verleankPyTransform` with a decidable `if pyTransformPre ... then Except.ok (fastTransformImpl ...) else pyTransformSpec ...` preserves unconditional equality (`theorem verleankPyTransform_eq_spec`, verified via `lean_verify`) while accelerating valid inputs.
* **Decision:**
  1. Place the refcount-safe C runtime header (`lean/FFI/verleank_runtime.h`) and verified benchmark `@[export]` wrappers (`lean/FFI/Exports.lean`) in a dedicated Lake library `FFI` (keeping `SpecCore` untouched and `PyCompat`-free).
  2. Implement `python/pyspec/ffi_gen.py` to generate Lean `@[export]` modules, C shims, and strictly typed (`ty --error-on-warning` clean) Python `ctypes` drop-in wrappers, auto-detecting `initialize_*` symbols and transitive project `.c` IR files directly from `.lake/build/ir/`.
  3. Add `pyspec.pbt.check_compiled_binary` to run Hypothesis contract PBT and optional naive-spec differential fuzzing directly on compiled shared libraries.
* **Consequence:** All 6 verified Phase 1 benchmarks compile into a native `.so` shared library, pass Hypothesis binary PBT and exact CPython exception parity (`IndexError`, `ZeroDivisionError`, `ValueError`, `KeyError`) via `ctypes` with clean buffer deallocation (`verleank_free_*`), and achieve >10× measured native speedup on `max_window_sum`.

## ADR-012: Transpiler Slice 1 — Big-Step Statement/Function Semantics, Compiler Bug Fixes & Verified Backend Routing
* **Context:** Extending compiler verification for `verleank` from expression lowering (`lower_expr_preserves_semantics`) to full statement & function lowering (`lower_stmt`, `lower_stmts`, `transpile_func`) and wiring the verified 3-layer core back into `pyspec.transpiler` surfaced two real compiler semantic bugs during Step 0 Hypothesis PBT:
  1. **CPython `arr[idx] = val` evaluation order (`PSSet`):** CPython evaluates the RHS `val` *before* subscript `idx` (e.g., `xs[1 // 0] = xs[99]` raises `IndexError`, not `ZeroDivisionError`). `transpiler_core.lower_stmt` previously lowered `idx` before `val`.
  2. **`for var in range(lo, hi)` bound capture (`LSForRange`):** CPython evaluates `lo` and `hi` once before entering the loop. `lean_printer._print_stmts` previously emitted `let i : Int := (lo) + (_i_off : Int)` inside the loop body, re-evaluating `lo` on every iteration when a variable inside `lo` was mutated in the body.
  3. **Statement proof architecture:** Fuel-free termination for `PSForRange` / `LSForRange` and environment agreement across sequential statements needed a clean shared invariant without duplicating `lower_expr_inv`.
* **Decision:**
  1. Fix `PSSet` in `python/pyspec/transpiler_core.py` to lower `val` before `index`, fix `LSForRange` in `python/pyspec/lean_printer.py` to bind `let _<var>_lo : Int := (<lo>)` once before the `for` loop, and regenerate `lean/GeneratedSpecs/TranspilerCore.lean`.
  2. Define shared finite `execForLoop` (parameterized by body step `Env → Except PyError StmtOutcome`), executable big-step evaluators (`evalPyStmt`/`evalPyStmts`/`evalPyFunc` and `evalLeanStmt`/`evalLeanStmts`/`evalLeanFunc`), and `StmtResultAgree 0` (`AgreeOutsideFrom 0` on non-temp variables) in `lean/Benchmarks/TranspilerProof.lean`. Bridge `lower_expr_inv` (`execBindStmts`) into `evalLeanStmts` via `IsExprBind`, proving `lower_stmt_preserves_semantics`, `lower_stmts_preserves_semantics`, and `transpile_func_preserves_semantics` under standard axioms only.
  3. Add strict Slice-1 lowering guard `ast_lower.lower_module_strict` (rejecting decorated/contract/ADT modules outside verified `PyIR`) and wire `transpile_verified_source` / `transpile_verified_file` plus `backend: Literal["legacy", "verified", "auto"]` into `python/pyspec/transpiler.py` (preserving byte-for-byte compatibility with existing generated benchmark specs).
* **Consequence:** All 7 `PyStmt` constructors and whole `PyFunc` execution are mechanically proved semantically sound in Lean 4.36.0 (`{propext, Classical.choice, Quot.sound}`), covered by Lean `Plausible` PBT (`lean/Tests/PBT.lean`) and Python Hypothesis + real Lean 4.36.0 differential PBT (`python/tests/test_transpiler_pbt.py`). Slice 2 can incrementally extend `PyIR`/`LeanIR` to ADTs, `match`, `for-in`, and contracts before retiring `_LeanEmitter`.

## ADR-013: SAT Solver Project — Minimal Audit-First Ground-Truth Spec Boundary (Step 0)
* **Context:** Starting a realistic verified SAT solver project in `verleank` raised the trust-boundary question of whether to encode DPLL helper contracts (`unit_propagate`, `choose_unassigned`, `dpll_search`) or executable DPLL bodies inside the top-level specification vs. keeping a minimal declarative contract.
* **Decision:** Keep the specification in `python/benchmarks/sat_solver.py` -> `lean/GeneratedSpecs/SatSolver.lean` strictly minimal (113 lines, zero `PyCompat`, zero `partial`): explicit frozen ADTs (`Lit`, `CNF`, `SatResult = Sat | Unsat`), executable CNF semantics (`valid_cnf`, `eval_lit`, `eval_clause`, `eval_cnf`), single top-level declarative contract `valid_sat_result` on `solve_sat(...)`, and a total `O(2^n)` `brute_force_sat` oracle (with `variant(cnf.num_vars - len(assign))` -> `termination_by`/`decreasing_by`) validated via Step 0 Hypothesis PBT (`python/tests/test_sat_pbt.py`).
* **Consequence:** Downstream Lean DPLL and optimized solvers (`Impl.lean`/`Proof.lean`) are free to use any propagation, trail backtracking, or branching heuristic and return any valid model while keeping the Trusted Computing Base under 70 lines of auditable Lean.


## ADR-014 — Executable data and control flow in the verified compiler

* **Context** The 2A bootstrap for verleank needs typed records, tuple binding, ordered patterns, element iteration, and termination measures. Hypothesis found that the old compiler eagerly lifted a fallible Boolean RHS. For example, CPython skips the subscript in `True or xs[0] // d == 0` even when `xs` is empty.
* **Decision** Carry constructor argument permutations in the IR so evaluation follows source order and construction follows field order. Normalize tuple unpacking to one RHS binding and ordered projections. Share typed patterns across the IRs and carry each match arm as a pattern and a statement block. Emit a branch-local bind for a fallible Boolean RHS. Keep signed dynamic indices checked through PyCompat and prove the Option lookup when a literal array and constant index establish bounds. Reject direct in-place mutation of the named iterated list during element iteration.
* **Consequence** The strict three-layer route now generates the compiler artifact and the bootstrap test compares CPython and Lean on the compiler's own input IR. Lean 4.36.0 needs an explicit `sizeOf` descent proof for recursive traversal through arrays of pattern/body pairs. Function variants and measured while loops emit native termination obligations. The ranked evaluator agrees with ordinary finite while derivations when the measure decreases at every continuation.


## ADR-015 — Logical declarations and one transpiler backend

* **Context** The final verleank benchmarks combine executable bodies with preconditions, postconditions, ghost definitions, and inductive rules. The SAT specification also needs a pure lookup whose bounds follow from a preceding guard.
* **Decision** Resolve Python syntax into typed declarations with a shared logical expression tree. The verified core lowers signature types and preserves the exact formula tree and rule order. It also tracks PyCompat use inside formulas. Recognized array guards supply a proof for Lean's Option lookup, and other dynamic indexing uses checked operations. Both public transpilation entry points use the verified pipeline.
* **Consequence** All eight artifacts use the same generator, and the handwritten benchmark specs remain the reference for their separate Lean implementations. Hypothesis compares executable contract clauses with actual Lean decisions and compares the SAT oracle with CPython. Lean 4.36.0 needs the generated Prop definitions unfolded before instance search can decide those closed test cases. The AST adapter and Lean printer are checked by differential tests, and the preservation theorems apply at the IR boundary.

## ADR-016 — Python binding to compiled IR lowering

* **Context** The verleank bootstrap already compares the Python and Lean compiler cores through `#eval`. Python also needs a callable shared library to test the native lowering pass and the data conversion at its boundary.
* **Decision** Use the existing `ffi_gen` builder and string ABI for a JSON-encoded `PyModule` request and `LeanModule` response. Derive the Lean codecs in `FFI.Transpiler` and use the Python IR dataclass annotations to preserve constructor tags, products, and field types. A loaded backend can be passed explicitly to either checked Python entry point. The default is the Python reference core.
* **Runtime initialization** Loading the transpiler after a benchmark shared library exposed Lean 4.36.0's option-registration guard. The transpiler's shim sets Lean's importing flag while initializing the module and clears it on return. The generated Python wrappers hold the GIL during initialization. A regression test runs both library load orders in fresh Python processes.
* **Consequence** Both backends use the same checker, AST adapter, and printer. The bootstrap and Hypothesis cases exercise native calls directly, and all eight generated files match byte for byte. The preservation proofs apply to typed IR lowering. Tests cover serialization and the compiled ABI.

## ADR-017 — `verleank` User CLI, Explicit Spec Roles, Biconditional `SpecEquiv`, and Zero-Trust `audit`

* **Context:** Users need a simple CLI (`verleank`) and autogenerated project layout supporting both Python-origin and Lean-origin specs (executable, contract-only, or mixed with/without a separate PBT oracle), manual handoff to any external AI coding agent, optional use of the compiled Lean `NativeTranspiler` `.so`, FFI `.so` generation, and an independent zero-trust final audit.
* **Decision:**
  1. Add explicit `@target` (optional `ffi=`, `pbt_relation=`) and `@oracle(for_=...)` decorators to `pyspec` (`decorators.py`, `__init__.py`, `checker.py`) so spec roles never rely on fragile heuristics. Each target is classified orthogonally by `body` (`executable` when recursively stub-free vs. `stub`), `contract` (`bool` vs. `prop` with exact source line & `forall_in_range` tip vs. `none`), and optional `oracle`.
  2. Implement the self-contained `python/verleank/` package (`init`, `sync`, `pbt`, `prompt`, `ffi`, `audit`, `guide`) registered as the `verleank` console script in `python/pyproject.toml`, plus `docs/spec_guide.md`. Each project stages pinned `lean-toolchain`, `SpecCore`, `PyCompat`, and vendored `Plausible` offline so projects work anywhere on disk.
  3. Support `--transpiler {python,native}` on `init`, `sync`, and `audit` (persisted in `verleank.toml`), building and caching the compiled Lean `NativeTranspiler` `.so` under `.verleank/native_transpiler/`.
  4. For Python-origin projects with `idiomatic_spec = true` (default), require pure functional/declarative `lean/Spec.lean` and **biconditional (`↔`)** `SpecEquiv.lean` theorems (`pre_equiv`, `post_equiv`) so users can safely audit readable `Spec.lean` instead of raw `GeneratedSpec.lean`.
  5. Keep `defaultTargets` in generated project `lakefile.toml` scoped to proof roots (`["SpecEquiv", "Proof"]` or `["Proof"]`) and fail-fast in `verleank audit` before `lake check` when locks, re-transpilation, source-escape scans, `SpecEquiv`/`#print axioms`, or FFI hash checks fail; print a structured TCB footprint report at the end of every audit.
* **Consequence:** Both Python-origin and Lean-origin workflows run end-to-end offline (`init -> sync -> pbt -> prompt -> ffi -> audit`), with `lake check`, `bwrap` `lake comparator`, `Plausible`, Hypothesis binary PBT, and anti-cheating checks verified by `python/tests/test_cli.py`.

## ADR-018 — verleank names for the runtime and Lake package

* **Context** verleank's runtime header, native exports, Lake package, and project documentation used different project names.
* **Decision** Use `verleank_runtime.h`, the `verleank_` prefix for the C interface, and `verleank` as the Lake package name. Align the benchmark export declarations, generated bindings, agent messages, and documentation with those names.
* **Consequence** Rebuild the shared library and generated bindings together so their exported symbols agree. The Python wrapper uses the callable names from each `FFIFuncSpec`.

## ADR-019 — Lowercase verleank project name

* **Context** The project name reflects verification in Lean and linking compiled code into Python.
* **Decision** Use lowercase `verleank` for the Python distribution, CLI, Lean package, runtime header, and C ABI prefix. The Python specification language is imported as `pyspec`. Use `index bounds` for the generated Lean proof binder.
* **Consequence** New projects use `verleank.toml` and `.verleank/locks.json`. Existing projects can load the prior manifest and its associated locks. A sync writes the current layout and refreshes older generated scaffolds. The lock path follows the selected manifest so a missing current lock fails the audit even if an older lock exists.

## ADR-020 — Lake `[[require]] path` Dependencies & Unified `lake comparator` Audit

* **Context:** Copying `SpecCore/`, `PyCompat/`, and `vendor/plausible/` into every `verleank init` project cluttered user workspaces and forced Lake to recompile all dependencies from scratch per project. Running both `lake check` and `lake comparator` inside `verleank audit` also exported and replayed `Proof` twice, while unused `import SpecCore` in starter stubs pulled `SpecCore.Refine` (`Std.WP`) into `bwrap` kernel replays (`test_cli.py` took >5 min). Note that Lean 4.36's `bwrap` sandbox masks `/home` outside the project directory, so neither external `[[require]] path` nor symlinks outside `<project>/lean` are visible inside `bwrap`.
* **Decision:**
  1. Replace library copying in `python/verleank/scaffold.py` with native Lake `[[require]]` `path` dependencies pointing to `verleank/lean` (and its local `.lake/packages/plausible`), reusing prebuilt `.olean` and `.c` IR caches across projects. Update `pyspec.ffi_gen.collect_project_c_files` to discover transitive `.c` IR files across `[[require]] path` packages.
  2. When `idiomatic_spec = true` (default for Python-origin projects), emit `Spec.<target>_*` definition holes and biconditional `SpecEquiv.<target>_*_equiv` obligations directly into locked `Challenge.lean` and `comparator.json` alongside `Impl.<target>` and `<target>_correct`.
  3. Remove the redundant `lake check` pass from `python/verleank/audit.py`. Run genuine, unmodified `bwrap`-sandboxed `lake comparator` as the single authoritative independent kernel replay + axiom + signature/spec-equivalence gate, automatically staging a temporary self-contained `.lake/packages/` copy inside `tempfile.TemporaryDirectory()` only when `lakefile.toml` has external `path` dependencies.
  4. Keep starter Lean specs and agent stubs free of unused `import SpecCore` / `import Std.WP` so `Std.WP` is only pulled into `bwrap` replays when actually used.
* **Consequence:** User `<project>/lean/` directories stay clean with zero duplicated libraries or symlinks, FFI links transitive `PyCompat`/`SpecCore` `.c` files cleanly from `verleank/lean`, `lake comparator` independently verifies both `SpecEquiv` and `Proof` in one `bwrap` pass, and the full 4-test real-Lean `test_cli.py` suite dropped from ~5m12s to ~44s.

## ADR-021 — Retire Duplicate `agent/` Harness; Keep `docs/lean_style_guide.md`

* **Context:** The Phase 3 headless API loop under `agent/` duplicated workspace management (`workspace.py`), verification (`verifier.py`), task loading (`task.py`), and prompting (`prompts.py`) that were superseded by the self-contained `python/verleank/` CLI tailored for interactive coding agents.
* **Decision:** Move `agent/style_guide.md` to `docs/lean_style_guide.md` (referenced from `verleank prompt`), remove `agent/`, and narrow `python/pyproject.toml` and `AGENTS.md` checks to `python/`.
* **Consequence:** One canonical verification and project-scaffolding implementation (`python/verleank/`), smaller maintenance surface, and faster full `pytest` runs; any future batch LLM benchmark runner can wrap `verleank` directly instead of duplicating it.

## ADR-022 — Direct Python Implementation Verification (`@target(impl="python")`) and Opt-In Oracle Proofs (`@oracle(verify=True)`)

* **Context:** Two distinct workflows previously lacked first-class CLI support: (1) verifying an executable Python function directly against its `@requires`/`@ensures` contract without writing a separate Lean `Impl.lean`, and (2) optionally proving an `@oracle(for_=...)` function conforms to its target's contract as a spec-realizability / oracle-soundness guarantee while keeping default PBT oracles lightweight and non-TCB.
* **Decision:**
  1. Add `impl: Literal["lean", "python"] = "lean"` to `@target` and `verify: bool = False` to `@oracle` (`python/pyspec/decorators.py`, `python/verleank/manifest.py`, `python/verleank/analyze.py`).
  2. For `@target(impl="python")`: require an executable body and at least one `@ensures` clause; omit `Impl.<target>` from `Challenge.lean` (and omit `lean/Impl.lean` altogether when all targets use `impl="python"`); verify `GeneratedSpec.<target>_spec` directly in `<target>_correct`, `#print axioms`, `bwrap` `lake comparator`, Lean `Plausible`, and `verleank ffi` (exporting `GeneratedSpec.<target>_spec` directly and hashing the backing Lean source via `ffi_source_hash`).
  3. For `@oracle(for_=..., verify=True)`: validate Lean signature/fallibility parity against the target; SHA-256 lock `lean/GeneratedOracle.lean` read-only (`0o444`); verify `GeneratedOracle.lean` determinism in `verleank audit`; include `GeneratedOracle` in `Challenge.lean`, `Proof.lean`, `#print axioms`, and the `bwrap` `lake comparator` workspace; and require `<oracle>_correct` against the target's spec.
* **Consequence:** Users can verify Python programs directly (both idiomatic and `--direct`, with optional native `.so` export) or opt into proving PBT oracles without burdening default unverified `@oracle` workflows, with full anti-cheating lock and `lake comparator` coverage.

## ADR-023 — Bare `@lean_spec` Hybrid Strengthening & `lean/Spec.lean` in TCB Footprint

* **Context:** The legacy `@lean_spec("Lean.Decl")` stub binding could only reference symbols already in default Lean/`SpecCore` scope (not user-authored Lean files), while users writing hybrid Python-executable + Lean-`Prop` specifications wanted a clean way to keep executable `bool` contracts, ADTs, and oracles in Python while writing stronger `Prop` contracts directly in `lean/Spec.lean`. Additionally, because `lean/Spec.lean` is the human-audited specification against which `Impl`/`Proof` are verified, keeping it in `untrusted_verified_files` understated its role in the TCB.
* **Decision:**
  1. Drop `@lean_spec("Some.Lean.Decl")` (`lean_target` removed from `decorators.py`, `checker.py`, `ast_lower.py`) and repurpose bare `@lean_spec` as a zero-argument decorator on `@target` functions (requires `idiomatic_spec = true`; rejected under `--direct`).
  2. Keep per-target biconditional `Spec ↔ GeneratedSpec` (`_pre_equiv`, `_post_equiv`, `_spec_equiv`) mandatory on standard targets, while `@lean_spec` targets use one-way Hoare-consequence strengthening (`SpecEquiv.<t>_pre_refines : GeneratedSpec.<t>_pre → Spec.<t>_pre` contravariantly, and `SpecEquiv.<t>_post_refines : Spec.<t>_post → GeneratedSpec.<t>_post` covariantly, or `→ res = GeneratedSpec.<t>_spec` for executable `impl="lean"` targets without `@ensures`). Pure Python `@target(impl="python") @lean_spec` targets with no Python `@requires`/`@ensures` omit `SpecEquiv.lean` and `Impl.lean` cleanly.
  3. Always list `lean/Spec.lean` in `TCBFootprint.tcb_files` (with per-target `spec_relations` distinguishing `↔ GeneratedSpec` vs. `extended via @lean_spec`) while continuing to run `source_escape_scan` on `lean/Spec.lean`.
* **Consequence:** Hybrid Python-executable + Lean-`Prop` specs work with zero new files or import cycles, vacuous `Spec.pre := False` cheats are rejected by contravariant `_pre_refines`, and `verleank audit` accurately reports `lean/Spec.lean` as part of the audited TCB.

## ADR-024 — Hardened Scanner, Checked 64-Bit FFI Integer ABI, and Lean `Environment` Spec Inspection

* **Context:** Auditing the TCB and verification surface uncovered three high-leverage gaps:
  1. `scanner.py` only matched `@[implemented_by/extern/csimp]`, missing standalone `attribute [...]`, metaprogramming commands (`macro`/`elab`/`syntax`/`initialize`/`run_cmd`), `Char` literals like `'"'` (which could desync string stripping), raw strings `r#"..."#`, and executable code inside `s!"...{...}..."` interpolations.
  2. `ffi_gen.py` and `verleank_runtime.h` silently wrapped/truncated integers outside 64-bit C ABI bounds (`ctypes.c_int64`/`c_uint64` on inputs and `lean_int64_of_int`/`lean_uint64_of_nat` on Lean bignum outputs) and accepted Python `bool` where `int`/`nat` was expected.
  3. `analyze_lean_spec` relied on 4 regexes and a hardcoded 400-character body slice to inspect `lean/Spec.lean`.
* **Decision:**
  1. Upgrade `python/verleank/scanner.py` to strip `Char` literals, raw strings, and plain strings while preserving code inside `s!"...{...}..."` interpolations, and ban `attribute [implemented_by/extern/csimp]` (multiline), `macro`/`elab`/`syntax`/`initialize`/`run_cmd`/`run_meta`, and arbitrary-modifier `axiom`/`opaque`/`partial def`. Cover with 37 adversarial tests in `python/tests/test_scanner.py`.
  2. Add `VERLEANK_ERR_OVERFLOW` (`7` → Python `OverflowError`) and exact `lean_is_scalar` fast-path + round-trip bignum checks (`verleank_int_to_i64_checked`, `verleank_nat_to_u64_checked`) in `lean/FFI/verleank_runtime.h`, route `int`/`nat` FFI returns through the status-code ABI, and validate 64-bit bounds + reject `bool` on inputs in `python/pyspec/ffi_gen.py`.
  3. Upgrade `analyze_lean_spec` (`python/verleank/analyze.py`) to compile `Spec` and inspect Lean 4.36.0's elaborated `Environment` (`forallTelescope` + `trySynthInstance` for `Decidable`, matching `PBT.lean` 1-to-1), with a comment-stripped multiline fallback when `use_lean=False` or `lake` is unavailable.
* **Consequence:** Compiler-level escapes, 64-bit silent truncation in both FFI directions, and fragile Lean spec parsing are eliminated and locked down by automated tests (including Lean-origin `verleank ffi`).

## ADR-025 — Interprocedural Aliasing/Borrowing Analysis & Lowerer/Printer Hardening

* **Context:** Adversarial red-teaming of `checker.py`, `ast_lower.py`, and `lean_printer.py` uncovered concrete CPython-vs-Lean soundness and compilation bugs:
  1. In `python/pyspec/checker.py`, callers could observe silent CPython-vs-Lean divergence through mutating callees (`n = bump(a); return n + len(a)`), pass-through/escaping callees (`b = id_list(a); b.append(1); len(a)`), storing mutable containers via `.append(a)` / `m[0] = a`, mutating borrowed extractions (`row = m[0]`, `b = box.items`, `for row in m`, `match box: case Box(items)`, `match xs: case ys`, `x, n = t` unpacked twice, `unwrap(box)`), non-`Name` mutation targets (`m[0].append(...)`, `m[0][0] = ...`, `m[0] += ...`), `IfExp` aliasing, same-expression move-then-read (`bump(a) + len(a)`, `a[0] = bump(a)`, `a.append(bump(a))`), iteration-2 loop borrowing (`x.append(1); x = m[0]`), and `Optional[list[T]]` / `list[T] | None` moves.
  2. In `python/pyspec/ast_lower.py`, `if`/`elif`/`else` and `match` arm bodies assigning new local variables live after the block emitted branch-scoped `let mut` bindings that failed to compile in Lean; `_array_guard` emitted `PrimProvenIndex` even when the guard expression was fallible (lifted to a temporary); and `match opt:` on `T | None` bound `case v:` after `case None:` as `Option T` instead of `some v`.
  3. In `python/pyspec/lean_printer.py`, `LEStr` missed escaping `\r`, `\t`, `\0`, and control chars `< 0x20`/`0x7f`; nested `LSIf` blocks inside proven-index guards shadowed `«index bounds»`; and several Lean 4.36.0 parser/`do` keywords (`unless`, `repeat`, `try`, `catch`, `finally`, `nomatch`, `calc`, `suffices`, `sorry`, `admit`, `attribute`, `elab`, `macro_rules`, etc.) were missing from `LEAN_RESERVED_KEYWORDS`.
* **Decision:**
  1. Add a fixed-point interprocedural analysis (`_analyze_param_effects`, tracking separate container identity `alias_orig` vs. contained references `held_orig`, `mutates_params`, `escapes_params`, `returns_borrowed`), flow-sensitive `borrowed_mut` tracking (with 2-pass fixed-point checking on loops and non-exiting branch merges), `_unwrap_optional_ann`, full annotation element inference (`var_anns`), and exact left-to-right CPython evaluation-order ownership walking (`_walk_ownership`) in `python/pyspec/checker.py`. Keep `list.extend` / `dict.update` shallow-element copies non-moving (sound because all extracted inner elements are `borrowed_mut` and immutable).
  2. Extend continuation push (`move_tail`, skipping unconditionally exiting branches via `_always_exits`) to `ast.If` and `ast.Match` arm-assigned locals, gate `_array_guard` on `not expr_is_fallible(cond)`, and narrow `PTOption` match arms after `PatNone` (and non-`None` literal/class patterns) via `PatCtor("some", ...)` in `python/pyspec/ast_lower.py`.
  3. Add `_print_string_literal` (control-char escaping), fresh non-shadowing `«index bounds N»` binders in `LSIf` (preserving `"«index bounds»"` on first occurrence for ADR-019 byte compatibility), and the missing Lean 4.36.0 keywords in `python/pyspec/lean_printer.py`.
  4. Lock down with two new suites: `python/tests/test_aliasing_fuzz.py` (44 adversarial rejection cases, 9 safe counterparts, and a 120-program Hypothesis CPython-vs-Lean differential aliasing fuzzer) and `python/tests/test_lower_printer_fuzz.py` (string escaping codepoint fuzzer, control-flow/guards/Option-match/negative-int-pattern tests, Lean keyword/shadowing tests, 50-program Hypothesis eval-order/competing-error fuzzer, and `transpile_file_split` isolation/compilation test).
* **Consequence:** Every program accepted by `checker.py` maintains the single-owner-or-immutable-borrow heap invariant across calls, loops, branches, ADTs, and tuples; all committed `lean/GeneratedSpecs/*.lean` files and `TranspilerCore.lean` remain byte-for-byte identical.

## ADR-026 — Single-`bytes` CPython C-API (`<Python.h>`) FFI, Verified `FFI.Codec`, & Artifact Locks

* **Context:** The Phase 4 `ctypes` FFI layer incurred multi-pass marshaling copies, hardcoded Lean constructor layouts/tags across ~324 LOC of C, restricted integers to 64 bits (`OverflowError`), truncated returned Lean `String`s at embedded `\x00` bytes via `ctypes.c_char_p`, coerced truthy values on `bool` inputs, released the GIL across `ctypes.CDLL` calls into Lean's runtime, and only hashed `Impl.lean` in `locks.json` without locking or reporting the generated FFI artifacts (`lean/FFIExports.lean`, `dist/<pkg>_shim.c`, `dist/<pkg>_ffi.py`, compiled `.so`). Cython was rejected because `ffi_gen.py` already auto-generates the bridge, and an intermediate per-type `<Python.h>` marshaler still required ~756 LOC of unverified C across two headers.
* **Decision:**
  1. Shrink the entire C FFI runtime in `lean/FFI/verleank_runtime.h` to **one single ~100-line file** (~70 lines of C) directly over `<Python.h>` and `<lean/lean.h>`: idempotent Lean module init (`verleank_init_lean_module` / `verleank_init_lean_importing_module`) plus a single `verleank_call_bytes` helper bridging `PyBytes <-> Lean ByteArray` (`lean_alloc_sarray(1, len, len)` + `memcpy` + `PyBytes_FromStringAndSize` + `lean_dec`). Remove all per-type C marshalers, constructor tag switches, and `ctypes` buffer helpers.
  2. Move all typed wire encoding/decoding into a pure, total, `PyCompat`-free Lean module `lean/FFI/Codec.lean` (fast packed 64-bit `Array Int`/`Array Nat` path + lossless arbitrary-precision LE base-256 `Int`/`Nat` bignums, length-prefixed UTF-8 `String` preserving `\x00`, `Bool`, `Option`, `Graph`, and uniform status envelope `0x00` ok / `0x01..0x04` `PyError` / `0xFF` protocol error) with kernel-verified round-trip proofs (`decU32_encU32`, `decU64Raw_encU64Raw`, `decI64Raw_encI64Raw`, `decNat_encNat`, `decInt_encInt`, `decBool_encBool`, `decString_encString`, `decOption_encOption`, `decArray_encArray`, `decArrayInt_encArrayInt`, `decArrayNat_encArrayNat`, `decGraph_encGraph`) audited via `lean_verify` and `lake check` under standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
  3. Update `lean/FFI/Exports.lean`, `lean/FFI/Transpiler.lean`, and `python/pyspec/ffi_gen.py` so every `@[export]` symbol has the uniform `ByteArray -> ByteArray` ABI, every generated C extension (`<pkg>_shim.c`) uses `METH_O` calling `verleank_call_bytes`, and every generated `<pkg>_ffi.py` is a self-contained, `ty`-clean Python facade loading `_<pkg>_capi<EXT_SUFFIX>` via `ExtensionFileLoader` with minimal binary wire codecs (`struct` packed fast path + arbitrary-precision bignums, strict `bool`/`nat` type checks).
  4. Record SHA-256 hashes of all built FFI artifacts (`ffi_artifacts` in `LockState`: compiled `.so`, `_shim.c`, `_ffi.py`, and `lean/FFIExports.lean`) during `verleank ffi`, verify them in `verleank audit`, scan `lean/FFIExports.lean` via `scanner.py`, and report built FFI glue files in `TCBFootprint`.
* **Consequence:** The unverified C FFI TCB drops by >10× to a single ~70-LOC `<Python.h>` `PyBytes <-> ByteArray` bridge under the GIL, Lean `Int`/`Nat` values cross the Python boundary with lossless arbitrary precision (closing the 64-bit semantic gap), embedded NUL bytes and strict `bool` checks pass, `FFI.Codec` round-trip soundness is kernel-verified, dual-module coexistence (`verleank_benchmarks` + `verleank_transpiler`) is preserved, and tampering with any FFI artifact fails `verleank audit`.

## ADR-027 — TCB Minimization: Total Pure Immutable `pyspec`, `PyCompat` Removal, & Kernel-Verified FFI Preconditions

* **Context:** Following ADR-025 and ADR-026, three remaining layers dominated the Trusted Computing Base (TCB) and verification complexity:
  1. `PyCompat` + `Except PyError` ANF monadic lifting (`LSBind`, `LSThrow`, `LSBool`, `LTExcept`, `PyErrKind`, `LeanMonadicOp`, temporary-name hygiene) inflated `transpiler_core.py`, `GeneratedSpecs/TranspilerCore.lean` (995 LOC), and `Benchmarks/TranspilerProof.lean` (4,149 LOC) just to emulate partial Python operators (`//`, `%`, `xs[i]`, `xs[a:b]`, `raise`).
  2. Supporting mutable containers (`list.append`, `xs[i] = v`, etc.) required interprocedural aliasing, borrowing, escape, and move analysis in `python/pyspec/checker.py` (which sits inside the unverified Python TCB).
  3. Generated `FFIExports.lean` wrappers did not enforce decidable `@requires` / `Spec.<fn>_pre` preconditions at runtime, lacked a kernel-checked soundness theorem connecting `export_<fn>` back to `<fn>_correct`, and `verleank_runtime.h` carried `verleank_init_lean_importing_module` (needed only by the transpiler `.so`) inside every user project's C TCB.
* **Decision:**
  1. **Option A — Remove `PyCompat` & enforce 100% total `pyspec`:** Delete `lean/PyCompat/` and ban `//`, `%`, `raise`, `try`/`except`, raw slicing `xs[a:b]`, and unguarded `xs[i]` in executable `pyspec`. Provide 7 total Python helpers in `pyspec.predicates` (`safe_div`, `safe_mod`, `fdiv`, `fmod`, `get_opt`, `get_or`, `slice_list`) with exact 1-to-1 pure Lean stdlib semantics (`Int.fdiv` with `Int.fdiv a 0 = 0`, `Int.fmod` with `Int.fmod a 0 = a`, `xs[i.toNat]?`, `xs.getD i.toNat d`, `Array.extract`), alongside statically guarded indexing (`if 0 <= i < len(xs):`, `if i < 0 or i >= len(xs): return ...`, `for i in range(len(xs)):`, `[... for i in range(len(xs))]`), fixed-arity constant tuple indexing, and literal list indexing. Migrate `PyDivIndexing` to pure `Option (Array Int)`. Ban `import PyCompat` repo-wide in `scripts/verify_lean.sh` and `scanner.py`.
  2. **Level 2 — Pure immutable `pyspec` everywhere:** Ban all in-place container mutation (`.append`, `.extend`, `.pop`, `.insert`, `.remove`, `.clear`, `.reverse`, `.sort`, `.update`, `.setdefault`, `.popitem`, `xs[i] = v`, container `+=`), add pure list comprehensions (`PECompElem`/`LECompElem`, `PECompRange`/`LECompRange`) and ternary `IfExp` (`PEIf`/`LEIf`), and delete the entire interprocedural aliasing/borrowing/move/escape analyzer from `checker.py`. Rewrite `transpiler_core.py` into a pure total homomorphism; regenerate `lean/GeneratedSpecs/*.lean` (`TranspilerCore.lean`: 995 → 390 LOC) and simplify `Benchmarks/TranspilerProof.lean` (4,149 → 717 LOC, a nearly 6× proof-size reduction).
  3. **FFI hardening & C runtime trim:**
     - Always enforce decidable `GeneratedSpec.<fn>_pre` / `Spec.<fn>_pre` preconditions in generated `FFIExports.lean` via `private def dec_pre_<fn>` + `@decide ... = true` (returning error tag `3` → Python `ValueError`; no `check_pre=False` opt-out). Add `SpecCore.instDecidableForallIntRange` and `instDecidableExistsIntRange` so bounded range quantifiers are automatically decidable.
     - Add `FFI.Codec.{respTag, respTag_encOk, respTag_encErr, respTag_encProtocolError}` and emit kernel-checked `theorem export_<fn>_sound` in verified `FFIExports.lean` proving every `ok` (`tag = 0`) FFI response decoded valid arguments satisfying the precondition and returned a result satisfying `<fn>_correct` (bridging `GeneratedSpec.<fn>_pre` to `Spec.<fn>_pre` via `SpecEquiv` when `idiomatic_spec = true`). Require `FFIExports.export_<fn>` and `FFIExports.export_<fn>_sound` in `verleank audit` `#print axioms` and report per-target `ffi_preconditions` (`runtime-enforced` vs. `non-decidable (caller-assumed)`) in `TCBFootprint`.
     - Split `verleank_init_lean_importing_module` out of `lean/FFI/verleank_runtime.h` into transpiler-only `lean/FFI/verleank_lean_import.h`, leaving user projects with a 78-line (~45 lines of C) runtime header (`verleank_runtime.h`).
* **Consequence:** `PyCompat`, ANF monadic lifting, and the aliasing analyzer are eliminated from the TCB; `TranspilerProof.lean` shrinks nearly 6×; Python callers cannot silently violate decidable verified preconditions across the FFI boundary; and `FFIExports.lean` itself is kernel-verified end-to-end against `<fn>_correct` under standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## ADR-028 — TCB Folder Separation (`core/` / `examples/` / `cli/`), Python-Only `@oracle`, Dead-Code Removal & Normative `pyspec` Spec

* **Context:** After ADR-027 shrank the TCB, three structural ambiguities remained:
  1. Trusted core libraries (`SpecCore`, `FFI/Codec`, `FFI/Transpiler`, `TranspilerCore`, `TranspilerProof`, `pyspec`) lived side-by-side with example benchmarks (`Benchmarks/`, `GeneratedSpecs/`, `python/benchmarks/`), CLI utilities (`verleank/`), and Hypothesis PBT helpers (`pyspec/pbt.py`), obscuring which files must actually be audited as the TCB.
  2. Several dead or unlowered declarations still existed (`Multiset`, `MathSet`, `Seq` in `logic.py`; `dict` in `checker.py`; unused `invariant` stub in `decorators.py`; `BENCHMARKS_FFI_SPEC` inside `ffi_gen.py`; `FFI/Exports.lean` inside `FFI/`; legacy `pyverean.toml` rename shims).
  3. `@oracle(for_="...")` functions were checked by Stage 2 and transpiled into `GeneratedOracle.lean` (with `@oracle(..., verify=True)`), forcing authors to rewrite brute-force Python PBT oracles inside the pure immutable `pyspec` subset even though oracles exist to let users write natural arbitrary Python (`set`, `dict`, `.append`, `//`, `%`, stdlib) for Step 0 Hypothesis PBT and `--bench`.
  4. The exact allowed Python subset had no single normative specification file matching `checker.py` and `ast_lower.py` 1-to-1.
* **Decision:**
  1. **Top-level TCB separation:** Reorganize the repository into `core/` (`core/lean/` package `verleank` containing `SpecCore`, `FFI`, `TranspilerCore`, `TranspilerProof`, `Tests/CorePBT.lean`; `core/python/pyspec/` with zero `hypothesis` dependency), `examples/` (`examples/lean/` package `verleank_examples` depending on `core/lean`, containing `Benchmarks/` including `FFIExports.lean`, `GeneratedSpecs/`, `Tests/BenchmarkPBT.lean`; `examples/python/benchmarks/` including `ffi_spec.py`), `cli/verleank/` (including `pbt.py` moved out of `pyspec/`), `tests/`, `scripts/`, and a single unified root `pyproject.toml`. Keep the compiled native transpiler (`TranspilerCore.lean`, `TranspilerProof.lean`, `FFI/Transpiler.lean`, `FFI/verleank_lean_import.h`, `transpiler_native.py`) inside `core/`.
  2. **Strictly Python-only `@oracle`:** Exempt `@oracle(for_="...")` functions and private (`_`-prefixed) helpers reachable solely from `@oracle` functions from Stage 2 `pyspec` subset checking and skip them completely in `ast_lower.py` and `transpiler.py` (`SplitTranspileResult` drops `oracle_lean`). Enforce strict isolation in `checker.py` (`E_SOUNDNESS` if any non-oracle code or contract calls/references an `@oracle`, or combines `@oracle` with `@target`/`@spec`/`@inductive`/`@lean_spec`). Remove `@oracle(verify=True)` and `GeneratedOracle.lean` across `decorators.py`, `transpiler.py`, `manifest.py`, `analyze.py`, `scaffold.py`, `audit.py`, `ffi_cmd.py`, and `prompt_gen.py`. Retain `@oracle` for Python Hypothesis PBT (`verleank pbt`), FFI differential PBT, `sandbox.py`, and `verleank ffi --bench`.
  3. **Delete dead code:** Remove `Multiset`, `MathSet`, `Seq`, `as_seq` from `logic.py`; ban `dict` (and `dict`/`set` literals & constructors) in `checker.py`; remove unused `invariant` from `decorators.py`; move `BENCHMARKS_FFI_SPEC` to `examples/python/benchmarks/ffi_spec.py` and `Exports.lean` to `examples/lean/Benchmarks/FFIExports.lean`; drop legacy `pyverean.toml` compatibility shims.
  4. **Normative subset specification:** Add [`docs/pyspec_subset.md`](docs/pyspec_subset.md) documenting every allowed top-level construct, type, Lean mapping, decorator, statement, expression, total helper, static bounds guard, `Option` narrowing form, `SpecCore` predicate, `@inductive` positivity rule, `@oracle` boundary, and diagnostic error code. Defer any experimental mutating transpiler.
* **Consequence:** Auditors can inspect `core/` directly as the minimal TCB with zero example/CLI clutter; authors can write idiomatic arbitrary Python in `@oracle` functions without touching Lean; `core/lean` and `examples/lean` build, kernel-verify, and pass `Plausible` PBT independently; and `docs/pyspec_subset.md` provides an exact contract for the Python front end.

## ADR-029 — Generic Binary ADT FFI Codegen & JSON-Free `FFI.Transpiler`

* **Context:** Two separate FFI gaps shared the exact same root cause:
  1. `core/python/pyspec/ffi_gen.py` and `cli/verleank/ffi_cmd.py` restricted FFI to 10 hardcoded flat types (`int`, `nat`, `bool`, `str`, `list[int]`, `list[nat]`, `Optional[int]`, `Optional[nat]`, `Optional[list[int]]`, `Graph`), forcing ADT-based projects like `projects/sat_solver` to flatten `CNF -> SatResult` into integer streams (`solve_dimacs`) and mark `solve_sat` as `@target(ffi=False)`.
  2. `core/lean/FFI/Transpiler.lean` and `core/python/pyspec/transpiler_native.py` marshaled `PyModule -> LeanModule` via JSON (`Lean.Data.Json.Parser` + `Lean.Elab.Deriving.FromToJson`), which forced linking Lean's compiler library (`uses_lean_library = True`), keeping a dedicated C init header (`core/lean/FFI/verleank_lean_import.h`), excluding `FFI.Transpiler` from `core/lean/FFI.lean` (`lake check`), and triggering `lean_verify` warnings on the `Lean.Elab` import.
* **Decision:**
  1. **Extend `core/lean/FFI/Codec.lean`:** Add total `encUnit`/`decUnit` and `encProd`/`decProd` combinators with kernel-verified round-trip proofs (`decUnit_encUnit`, `decProd_encProd`, standard axioms only).
  2. **General compositional binary ADT codegen (`core/python/pyspec/ffi_gen.py`):** Replace the closed 10-type table with a recursive-descent Python/Lean type parser (`parse_ffi_type`), `FFICtorSpec` / `FFIAdtSpec` schema declarations (`ffi_adts_from_py_data`), directional reachability + Tarjan SCC analysis, and automatic zero-`partial` binary codec emission:
     - **Lean side:** Non-recursive records/sums emit direct `enc_*`/`dec_*`; recursive/mutually recursive encoders use `Array.attach.foldl` with inline `have _ : sizeOf _ < sizeOf _ := Array.sizeOf_lt_of_mem _` + `termination_by sizeOf v`; recursive/mutually recursive decoders use structural `fuel : Nat` initialized to `(c.buf.size - c.pos + 1) * scc_size` (guaranteed sufficient since every recursive step consumes ≥1 tag/length byte). Sum decoders emit linear `if tag == k then ...` chains rather than `match (tag : UInt8)` to avoid `O(k²)` `BitVec` match-splitter blowup during `lake check`. Fast packed 64-bit `encArrayInt`/`encArrayNat` wire compatibility is preserved bit-for-bit.
     - **Python side:** Emit `ty --error-on-warning`-clean (`Python 3.11+` `TypeVar`) wrappers encoding into a single shared `bytearray`. When `py_types_module` is set (e.g. `"pyspec.transpiler_core"`), import nominal ADT classes directly; in standalone mode (`dist/<pkg>_ffi.py`), emit frozen `@dataclass` / `TypeAlias` definitions, accept cross-module matching dataclasses on input, and expose `use_types(module)` so `verleank pbt` and `sandbox.py` bind outputs directly to `spec/spec.py` classes.
  3. **Remove JSON & `verleank_lean_import.h` from `FFI.Transpiler`:** Generate `core/lean/FFI/Transpiler.lean` deterministically via `scripts/generate_specs.py` using `generate_lean_exports(transpiler_ffi_spec())` (importing ONLY `FFI.Codec` and `TranspilerCore`), delete `core/lean/FFI/verleank_lean_import.h` and `FFIModuleSpec.uses_lean_library`, add `import FFI.Transpiler` back into `core/lean/FFI.lean` (so `lake check` verifies it in `core/lean`), rewrite `transpiler_native.py` to call `transpile_module` directly with zero JSON, and hash-stamp the `.verleank/native_transpiler` cache against `FFI/Transpiler.lean`.
  4. **Wire CLI ADT discovery & enable `solve_sat` ADT FFI:** Extract ADTs automatically from `spec/spec.py` (`lower_data_decls`) for Python-origin projects and from Lean's `Environment` (`_discover_lean_adts`) for Lean-origin projects in `cli/verleank/ffi_cmd.py`. Enable `@target` (`ffi=True`) on `solve_sat(CNF) -> SatResult` in `projects/sat_solver/spec/spec.py` alongside `solve_dimacs`.
* **Consequence:** Every user project (Python-origin or Lean-origin) can now export functions over arbitrary frozen records, tagged sums, tuples, lists, options, and recursive ADTs with runtime-enforced decidable preconditions and kernel-verified `export_<fn>_sound` theorems; `FFI.Transpiler` has zero JSON and zero `Lean.Elab` dependencies, passes `lean_verify` (`trust: "standard"`, zero warnings) and `bwrap` `lake check` directly, and `verleank_runtime.h` is now the sole C FFI header in the entire repository.

## ADR-030 — Optional Rust + Aeneas Frontend (`--from rust`): Two Modes, WP-Triple Obligations, Environment-Level Spec Closure

* **Context:** `docs/rust_aeneas_plan.md` specified an optional frontend that verifies safe Rust through Charon + Aeneas with zero FFI and zero `core/` changes. Implementing it against the local toolchain (Aeneas `f23089f4`, Charon `0.1.336`, Lean `v4.36.0`) surfaced several points where the plan's sketch was either unnecessary, unprovable in practice, or unsound:
  1. The plan's third mode (`--from lean --target rust`, Lean spec → Rust implementation) is the same workflow as `--from rust --spec lean`; the user confirmed it is not needed.
  2. Aeneas's `Result` is an interaction tree (`ok` / `vis` / `div`), not a plain inductive, so the plan's equational theorem forms (`f x = .ok true`, `∃ r, f x = .ok r ∧ …`) fight Aeneas's own `step` automation, which works on total-correctness WP triples `f args ⦃ res => P res ⦄`.
  3. SHA-256 file locks on `rust/src/spec.rs` do not pin the *meaning* of the specification: the agent-owned `lib.rs` can replace `pub mod spec;` with an inline `mod spec { … }`, shadow it through a macro, or have a locked contract call an agent-editable helper, all without touching a locked file.
  4. Aeneas's `backends/lean` depends on Mathlib through git entries in `lake-manifest.json`; a project manifest that repeats them makes Lake clone/fetch (network, minutes) and, inside the `bwrap` comparator sandbox, fail.
* **Decision:**
  1. **Two modes only (Mode 3 dropped):** `verleank init --from rust` with `--spec lean` (default; user-owned locked `lean/Spec.lean` over `Aeneas.Std` types; `--lock-impl` additionally locks every file under `rust/src/` for verify-existing) or `--spec rust` (user-owned locked executable contracts in `rust/src/spec.rs`). There is no `--target` flag. `verleank ffi` rejects Rust projects.
  2. **Module layout:** All Rust code lives in `cli/verleank/` (`aeneas.py` — toolchain resolution, Charon/Aeneas runner, translation/LLBC parsing, Lake config, staging; `rust_scaffold.py` — init/sync/translate; `rust_audit.py` — audit; Lean-`Environment` analysis appended to `analyze.py`; Rust rules appended to `scanner.py`), dispatched lazily from `scaffold.py`, `audit.py`, `pbt_runner.py`, `prompt_gen.py`, and `cli.py` on `manifest.is_rust_project`. `core/` is untouched and never imported by the Rust path.
  3. **WP-triple obligations** (generated into locked `lean/Challenge.lean`):
     - `--spec lean`: `theorem <t>_correct (args) [(h_pre : Spec.<t>_pre args)] : <Ns>.<t> args ⦃ res => Spec.<t>_post args res ⦄`
     - `--spec rust` with `<t>_post`: `<Ns>.<t> args ⦃ res => <Ns>.spec.<t>_post args res ⦃ holds => holds = true ⦄ ⦄`
     - `--spec rust` with only `<t>_spec`: `<Ns>.spec.<t>_spec args ⦃ expected => <Ns>.<t> args ⦃ res => res = expected ⦄ ⦄`
     - precondition hypothesis (`--spec rust`): `(h_pre : <Ns>.spec.<t>_pre args = ok true)`
     These are at least as strong as the plan's forms (termination + no panic + no overflow + postcondition) and require the executable contract itself to be total under the precondition. Signatures are read from Lean's elaborated `Environment` (an inspector script run with `lake env lean`), never parsed from Rust or Lean source text. Generic targets are rejected.
  4. **Specification integrity beyond file hashes:**
     - `rust_locked_decls` in `.verleank/locks.json` records the SHA-256 of the exact Lean text Aeneas emits for every declaration whose Rust source file is locked (`src/types.rs`, `src/spec.rs`); `translate` and `audit` require an identical snapshot, which defeats module/macro shadowing.
     - A **locked-spec closure check** on the elaborated `Environment` requires every translated constant reachable from a locked declaration, from module `Spec`, or from a `Challenge` theorem statement to be owned by a locked Rust source (the only exception: a theorem naming its own target). Theorem-kind dependencies are ignored (proof irrelevance; Lean shares auxiliary `_proof_n` constants across definitions) and matchers are looked through. Skipped with `--lock-impl`, where all Rust sources are locked.
     - **Safe-Rust policy** (`scanner.py`): comment/literal-aware ban on `unsafe`, `extern`, raw pointers, inline asm, linkage attributes, `#[path]`, `include!*`, `env!`, `transmute`, `cfg_attr`, `cfg!`, every `#[cfg]` except exactly `#[cfg(test)]`, plus `build.rs`, proc-macro crates, a relocated `[lib] path`, and `.cargo/config*` (crate and project root); `todo!()`/`unimplemented!()` are allowed at `sync` and rejected at `audit`. Every cargo invocation adds `RUSTFLAGS="-F unsafe-code"`, and a crate failing the policy is never handed to cargo or Charon.
  5. **Zero-trust audit stage:** `verleank audit` re-runs Charon + Aeneas and requires byte-for-byte equality with `lean/<Ns>/` (no extra files), then builds `<Ns> [Spec] Challenge Proof` from scratch in a throwaway stage containing only the fresh translation, the locked files, and `Proof.lean` (which must therefore be a single self-contained file), and runs `#print axioms`, the closure check, and the `bwrap` `lake comparator` there. The stage hardlinks the prebuilt Aeneas + Mathlib packages (copying only mutable trace/config files) and is created under `<project>/.verleank/_bwrap_stage_verleank_*` when that shares a filesystem with the Aeneas checkout, otherwise under `<aeneas>/backends/lean/.lake/`; it is always removed.
  6. **All-`path` Lake manifest:** `lean/lakefile.toml` requires `aeneas` by path and `lean/lake-manifest.json` lists Aeneas and its transitive packages as `path` entries into `<aeneas>/backends/lean/.lake/packages`, so Lake never touches git or the network. Both files are derived, untrusted, and regenerated by `sync` / `translate` / `audit` (relative paths when the Aeneas checkout is a sibling of the repository). The toolchain must be a built checkout whose `lean-toolchain` equals `core/lean/lean-toolchain`; resolution order is `--aeneas-dir` → `[rust].aeneas_dir` → `VERLEANK_AENEAS_DIR` / `AENEAS_HOME` → `aeneas` on `PATH` → sibling `../aeneas`.
  7. **Dependency-free Rust PBT:** `rust/tests/common/mod.rs` (SplitMix64 `Rng` + `Arbitrary`), user/agent-owned `rust/tests/domain_pbt.rs`, and for `--spec rust` an autogenerated `rust/tests/spec_pbt.rs` whose parameter modes come from Charon's LLBC. `verleank pbt` runs `cargo test`; Lean `Plausible` / Hypothesis suites do not apply.
  8. **Aeneas quirks at this revision:** `#setup_aeneas_simps` is deprecated and not emitted; a separately stated `<fn>_loop.body` lemma does not unify under `loop.spec_decr_nat`, so loop bodies are proved inline; `scalar_tac` treats products of variables as opaque. `--no-compile` has no effect on Rust `sync` (signatures come from Lean).
* **Consequence:** Rust projects get the same zero-trust guarantees as Python/Lean-origin projects (locked statements, standard axioms only, sandboxed kernel replay) with Charon + Aeneas and the Aeneas Lean standard-library model reported explicitly as trusted translators in the TCB footprint. `--from python` / `--from lean` behaviour, manifests, and lock files are byte-for-byte unchanged (the `[rust]` manifest section and `rust_locked_decls` are only serialized for Rust projects). `rust/Cargo.lock` is not locked because the policy forbids build scripts/proc macros and Aeneas rejects unmodelled external crates. The showcase `projects/rust_isqrt` (loop, `&mut`, struct result) passes `verleank audit`.

---

## ADR-031 — Soundness Audit of `pyspec` → Lean Lowering and the Lean → Python FFI

* **Context:** An adversarial audit of `core/python/pyspec/` (checker, lowering, printer, FFI generator) and of `verleank audit` found programs that Stage 2 accepted but whose generated Lean meant something different from CPython, plus FFI gaps. Root causes:
  1. **Name capture:** the printer emits bare names (`some`, `none`, `decide`, `id`, `true`, `min`, `toString`, helpers, `_<param>`, `_<v>_lo`/`_idx`/`_nat`, `__opt_<x>_<n>`, `<fn>_spec`, `res`), so user bindings, shadowed builtins, import aliases (`fmod as fdiv`) and forward references silently re-bound them; contract lambdas are bound positionally, so renamed or keyword-only lambda parameters captured the wrong variables.
  2. **Unmodelled Python semantics:** `is` on non-`None` (identity), `~` on `bool` (bit-flip), `str(bool)` inside contracts, nested tuples (right-nested `×`), sum variants used as standalone types, non-default `@dataclass` keywords (`eq=False`), unguarded subscripts in contracts/`@spec` (`xs[-1]` wraps in Python, `xs[i]!` defaults in Lean), comprehension/match variables re-binding a guarded index.
  3. **Stage 1 bypass:** `# type: ignore` comments and `ty` crashes (exit code 2) were not rejected.
  4. **Implicit binders:** `@inductive` rules could refer to an undefined lowercase name and Lean auto-bound it.
  5. **FFI:** `Option (Option T)` / `Option Unit` collapse to one Python `None`; two ADTs with a constructor of the same short name shadowed each other in the wrapper; list encoders accepted any iterable; the wrapper accepted dataclasses with the right class name but different fields; recursive decoders' fuel scaled with input size (C stack overflow on deep values); and `verleank audit` only hash-compared `dist/` against the agent-writable `locks.json`.
* **Decision:**
  1. Stage 2 (`checker.py`) enforces a name discipline: ASCII identifiers only; reserved pyspec, builtin and Lean-prelude names cannot be rebound anywhere; compiler-temporary name shapes are reserved; reserved names may only be imported from their defining module without aliasing; no forward references between top-level definitions; no unknown callees; locals cannot shadow module constants.
  2. Contracts must be exactly `@requires(lambda <fn params>: …)` / `@ensures(lambda <fn params>, <result>: …)` with identical parameter names in order (only `label=` allowed as a keyword).
  3. `is`/`is not` only against `None`; `~` only on `Prop`; `str()` in contracts only on `int`; contract and `@spec` subscripts follow the executable guard discipline (guards from `implies`, `and`, `or`, `range(len(xs))`, `len(ys) == e`); bounds are dropped when a comprehension, lambda or match pattern re-binds a guard variable.
  4. Strict `@dataclass(frozen=True)` (one decorator, no bases or keywords, literal or `field(default_factory=list)` defaults); sum variants are not types; tuples whose last component is a tuple are rejected.
  5. Suppression comments are banned outside `@oracle`; a `ty` crash fails closed.
  6. Every generated Lean module starts with `set_option autoImplicit false`; `at`, `using`, `λ`, `Π`, `Σ` are added to the Lean keyword list.
  7. FFI:
     - nested `Option` and `Option Unit` are rejected at codegen time;
     - Python class names must be unique across the ADT closure;
     - list encoders require a `Sequence`;
     - record and sum encoders check the exact dataclass field tuple;
     - decoder fuel is capped at `FFI_MAX_ADT_DEPTH = 1000` nesting levels.
  8. `verleank audit` re-derives `lean/FFIExports.lean`, the C shim, the Python wrapper and the `.so` from the audited sources and compares them byte for byte. For this, `link_extension_module` passes the shim and output paths relative to `cwd=out_dir`, so relinking is reproducible. The FFI binary PBT now also runs for Lean-origin projects.
  9. `verleank audit` reports a **spec fingerprint**: a SHA-256 over the current contents of every locked file plus the locked Rust declarations. `--expect-fingerprint <sha256>` fails the audit on a mismatch. This is the human trust anchor that `locks.json` alone cannot provide.
* **Consequence:**
  - Specs that rebind reserved names, rename contract-lambda parameters, or rely on the rejected constructs must be rewritten; every bundled benchmark, `transpiler_core.py` and `projects/sat_solver` already comply. All confirmed repros are pinned in `tests/test_checker_soundness.py`.
  - The regenerated `TranspilerCore.lean`, `GeneratedSpecs/*.lean` and `FFI/Transpiler.lean` carry the `autoImplicit` line and the depth cap.
  - Known residual limits, none of which is a silent divergence:
    - `while` loops are verified for partial correctness only. `repeatM` is a least fixpoint, so a terminating Python loop and the Lean loop provably agree; a non-terminating one has an unspecified Lean value about which only type-trivial facts are provable. Recursive functions, by contrast, must prove termination to compile.
  - **`while` variant made optional (follow-up).** The proof model previously ran loops through `execMeasuredWhile`, which recursed on the variant and *left the loop* as soon as the measure failed to decrease. Python and the printed Lean keep looping, so with an unchecked bogus variant the model diverged from both. `PSWhile`/`LSWhile` now carry `variants : Array _` (empty when no `variant(...)` is written). The model is `execWhile`, defined with `Lean.Loop.forIn` (the combinator a printed `while ... do` elaborates to) and independent of the measure. `execWhile_unfold` proves the operational unfolding. The printer emits a plain `while cond do` when no variant is given; a given variant is still printed as a `decreasing` hint for `vcgen`.
    - CPython's recursion and `int`→`str` digit limits raise on the Python side.
    - FFI values nested deeper than 1000 levels are refused as a protocol error.
    - Without a pinned fingerprint, the audit can only prove that the locks are consistent with themselves.

## ADR-032 — Sandboxed Elaboration of Agent Lean Code in `verleank audit`

* **Context:** Elaborating `Impl.lean` / `Proof.lean` / `SpecEquiv.lean` runs code the agent wrote (macros, `#eval`, initializers of imported modules), and `lake test` runs the compiled implementation. Only `lake comparator` was sandboxed. Every other audit step ran this code unsandboxed with the auditor's privileges:
  - `lake build`;
  - `#print axioms`;
  - the build of the staged comparator workspace;
  - `lake build Challenge Proof`;
  - Plausible `lake test`;
  - the FFI re-derivation build;
  - the Rust project and stage builds.

  The source-escape scanner is a text scan. Google's Anneal treats unsandboxed elaboration as tainting a result. Separately, the comparator staging copied every project file, so an agent-created `lakefile.lean` would have overridden the generated `lakefile.toml`.
* **Decision:**
  - `cli/verleank/lean_sandbox.py` runs `lake`/`lean` (the toolchain binaries directly, not the elan shim) under `bwrap` with this policy:
    - `--unshare-all` (no network) and `--clearenv`;
    - host filesystem read-only, `$HOME` and `/tmp` replaced by tmpfs;
    - read-only re-binds of the toolchain, the workspace and its `path` dependencies;
    - the only writable path is `<workspace>/.lake`, with `.lake/packages` re-mounted read-only.
  - Two agent-free helper steps are allowed narrowly more:
    - a missing `lake-manifest.json` is created by `lake env true` with a writable root, refused when a `lakefile.lean` exists;
    - staged trusted packages are built (`lake build @pkg`) with writable packages before any agent module is built.
  - Both audits add a `lean_sandbox` check and fail closed when `bwrap` cannot start a sandbox. `verleank audit --allow-unsandboxed` overrides this and reports `lean_sandbox` as skipped and `TAINTED`.
  - Staging skips `lakefile.lean`.
* **Consequence:**
  - `verleank audit` now requires a working `bwrap` (already required by `lake comparator`).
  - Outside the sandbox, agent code can no longer read credentials, use the network, see environment secrets, or modify locks, sources, `core/`, the Aeneas checkout or verleank itself.
  - Remaining limits:
    - Inside one workspace, agent code can still rewrite that workspace's own `.lake/build` outputs. A later step that trusts those outputs (`#print axioms`, which reads `Proof.olean`) relies on the comparator's independent kernel replay. Freezing trusted outputs (e.g. `Challenge.olean`) while agent modules build is a possible follow-up.
    - Python Hypothesis PBT, which imports the compiled FFI `.so`, and Rust `cargo test` still run unsandboxed.

## ADR-033: External Library Bug Hunting (`verleank hunt`), Rust + Python Specs (`RustBridge`), Self-Contained `TimeM` Complexity Proofs & PyO3/`rust-numpy` FFI
* **Context:** Replacing buggy C kernels in external Python libraries (exemplified by real same-dtype `int64` NumPy bugs found via Hypothesis: `np.take(..., mode="wrap")` uninterruptible C-level `while (tmp < 0) tmp += n` hang on `±2^63` indices, and `np.arange(..., dtype=np.int64)` dropping `2^53` via internal `float64` length rounding plus returning `[-2^63]` on `arange(-2^63, 0, -2^63)` signed subtraction overflow) requires five capabilities without touching `core/`:
  1. Fuzzing an untrusted external SUT against pure `spec/spec.py` with hard `SIGKILL` timeouts and counterexample persistence.
  2. Specifying Rust + Aeneas implementations directly from pure `pyspec` (`spec/spec.py`) rather than hand-translating specs to `Aeneas.Std` types.
  3. Mechanically proving worst-case loop complexity (ruling out O(|idx|/n) inner-loop hangs) on Lean `v4.36.0` without pulling an external CSLib dependency or trusting hand-instrumented tick counts.
  4. Delivering a zero-copy Python/NumPy drop-in `.so` compiled from the verified safe-Rust crate while keeping `rust/` dependency-free and `-F unsafe-code`.
* **Decision:**
  1. **`verleank hunt` (`cli/verleank/hunt.py`, `[hunt]` in `verleank.toml`):** Keeps `spec/spec.py` pure and untrusted library adapters (`sut_<target>`, optional `strategy_<target>` / `bench_args_<target>` / `bench_sut_<target>`) in `pbt/sut.py`. Executes SUT calls inside a warm isolated worker subprocess (with a post-import `"ready"` handshake so cold imports never trigger false timeouts) guarded by a per-call `select` watchdog + `SIGKILL`. Saves shrunk counterexamples to `pbt/counterexamples.json` (`--save` / `--repro`), replayed automatically against the verified FFI `.so` during `verleank ffi`, `verleank pbt --ffi`, and `verleank audit` (`verleank audit` never executes `pbt/sut.py`).
  2. **`--from rust --spec python` + `RustBridge.lean` (`cli/verleank/{aeneas,analyze,rust_scaffold,rust_audit}.py`):** Transpiles `spec/spec.py` → locked `lean/GeneratedSpec.lean` (plus `GeneratedTypes.lean` if needed) and generates locked `lean/RustBridge.lean` mapping `Aeneas.Std` fixed-width scalars (`I8`..`I128`, `U8`..`U128`, `Isize`, `Usize`), `Slice`, `alloc.vec.Vec`, `Option`, and tuples to mathematical `pyspec` Lean types (`Int`, `Array`, `Option`, `Prod`). Dual all-`path` Lake dependencies (`aeneas` + private staged `verleank/SpecCore`) stay pinned to `v4.36.0` with zero network access; `verleank audit` verifies `retranspile_determinism`, Charon/Aeneas determinism, `#print axioms`, locked-spec closure, and `bwrap` `lake comparator`.
  3. **Self-contained CSLib-compatible `TimeM` + anti-cheat (`cli/verleank/time_spec.py`):** Opt-in per target whenever `spec/spec.py` declares `@spec def <t>_time_bound(...) -> int` (or `lean/Spec.lean` declares `def Spec.<t>_time_bound ... : Nat`). Emits locked `lean/TimeM.lean` (`structure TimeM T α`, `TimeM.loopIter` over unmodified Aeneas `@[rust_loop_body]` functions, and kernel-verified `TimeM.loopIter_spec_decr`) and mechanically derives `lean/TimedFuns.lean` from `Funs.lean` (replacing `Aeneas.Std.loop` with `TimeM.loopIter _verleank_fuel`, leaving `lean/<Ns>/` pure Charon/Aeneas output). Adds locked `<t>_time_bound` theorems to `Challenge.lean` and an Environment-level `time_complexity_policy` audit check rejecting any hidden inner loop or recursive helper reachable from loop bodies or setup code.
  4. **Zero-copy Rust PyO3 + `rust-numpy` FFI (`cli/verleank/rust_ffi.py`, `ffi_cmd.py`, `rust_audit.py`):** Generates a separate `dist/py_bridge/` `cdylib` crate (`pyo3 = "0.25"`, plus `numpy = "0.25"` when slice/`Vec` targets exist) depending on `../../rust` by path (keeping `rust/` dependency-free and `-F unsafe-code`). Borrows 1D C-contiguous NumPy arrays zero-copy as `&[T]` (`PyReadonlyArray1::as_slice`) and returns `Vec<T>` zero-copy (`Vec::into_pyarray`), with a generated Python drop-in facade `dist/<pkg>_ffi.py` enforcing decidable `@requires` (`ValueError`) before calling Rust. `verleank audit` checks `rust/src/` source-hash freshness, byte-for-byte re-derivation of `Cargo.toml`/`lib.rs`/`<pkg>_ffi.py`, zero handwritten `unsafe` in `dist/py_bridge/src/lib.rs`, artifact SHA-256 locks, and FFI binary PBT + `counterexamples.json` replay.
* **Consequence:**
  - `core/lean/` and `core/python/pyspec/` remain untouched.
  - Demonstrated end-to-end in `projects/numpy_verified/` (`take_wrap` and `arange_i64`): `verleank hunt --save` discovers and reproduces both real NumPy bugs; safe Rust fixes both with zero overflow and single-pass loops; all 4 theorems (`*_correct`, `*_time_bound`) pass `lean_verify` (`[propext, Classical.choice, Quot.sound]`), `verleank ffi --bench` compiles and benchmarks the zero-copy NumPy drop-in, and `verleank audit projects/numpy_verified` passes all 12 checks.
  - Known limits: `TimeM` currently supports at most one top-level loop per timed target (with loop-free O(1) body/setup); PyO3 bridge codegen supports integer/bool scalars, `&[T]`, `Vec<T>`, `Option<T>`, `Option<Vec<T>>`, `()` (1D C-contiguous arrays); `--from c` (Meta `proofcert` + `lean-compcert`) remains deferred to a future milestone.

## ADR-034: Verified-Optimization Benchmarking (`verleank bench`), Locked Benchmarks, Rust PyO3 LTO/`--native-cpu` & Release Assembly Inspection
* **Context:** Proving functional correctness and asymptotic `TimeM` bounds is only half the story for replacing C kernels in external libraries like NumPy: our initial verified `projects/numpy_verified/` crate was ~2.2× slower than NumPy C on typical inputs (`0.45x` on `arange_i64`, `0.46x` on `take_wrap`) because `Vec::push` blocked LLVM auto-vectorization, hardware `idiv`/`div` executed per element in `take_wrap`, and PyO3 compiled without LTO or `-C target-cpu=native` while the Python wrapper spent ~60–80 µs constructing temporary `np.dtype` objects and dict-looking-up `flags['C_CONTIGUOUS']`. Agents needed a sound, tamper-proof way to benchmark verified binaries against an external SUT or `@oracle`, inspect release assembly, iterate rapidly, and gate optimization passes without weakening specs or faking `[VERIFIED]` status.
* **Decision:**
  1. **`verleank bench` (`cli/verleank/bench.py`, `[bench]` in `verleank.toml`):** Multi-scenario benchmark harness supporting `pbt/bench.py` (`bench_cases_<t>` / `bench_sut_<t>`, falling back to `pbt/sut.py` and Python `@oracle`). Runs timings in an isolated worker subprocess with per-call `SIGKILL` watchdog timeouts (handling external SUT hangs cleanly as `∞x` wins), `gc.disable()`, adaptive warmup and batching, median/min/p95/IQR statistics, pre-timing output equivalence checks, and explicit `verified (wrap)` vs `verified (raw)` `_NATIVE` overhead split.
  2. **Verification & Anti-Cheat Discipline:** `verleank bench` verifies FFI lock hashes, `rust/src/` source freshness, locked spec/bench SHA-256 hashes, and clean `Proof.lean` before stamping `[VERIFIED]`; refuses unverified artifacts unless `--allow-unverified` (prints `[UNVERIFIED]` and blocks `--save-baseline` and `--check`). Fixed `verleank ffi --allow-unverified` (`cli/verleank/ffi_cmd.py`) to clear `locks.ffi_impl_sha256` and `locks.ffi_artifacts` so exploratory builds can never masquerade as verified. Added opt-in `[bench].lock = true` so `verleank sync` SHA-256-locks `pbt/bench.py` and `pbt/sut.py` and `verleank audit` enforces them.
  3. **Baselines, Speedup Goals, Assembly Inspection & Optimize Prompt:** Persists verified-only baselines to `.verleank/bench_baseline.json` (`--save-baseline` / `--compare`), enforces per-target geometric-mean speedup goals (`[bench].min_speedup` via `--check`), inspects release assembly (`--asm` via `cargo rustc --release --lib -- --emit=asm`, reporting instruction counts, `DIV/REM` vs `SIMD` ops, and hot snippets), and adds `verleank prompt --optimize` (`prompts/optimize_task.md`).
  4. **Rust PyO3 Release Optimization (`cli/verleank/rust_ffi.py`):** Enabled `[profile.release]` (`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`) on `dist/py_bridge/Cargo.toml`, added `--native-cpu` / `[bench].native_cpu = true` (`RUSTFLAGS="-C target-cpu=native"` scoped strictly to `dist/py_bridge/` so `rust/` remains `-F unsafe-code` and portable), and cached `np.dtype` (`_DTYPE_CACHE`), `flags.c_contiguous`, and `@requires` callables (`_PRE_CACHE`) in `dist/<pkg>_ffi.py` (cutting wrapper overhead from ~60–80 µs to ~1–3 µs).
* **Consequence:**
  - `core/` remains completely untouched.
  - Dogfooded end-to-end on `projects/numpy_verified/` (safe Rust, zero `unsafe`, locked `pbt/bench.py`, all 4 theorems re-proved with standard axioms `{propext, Classical.choice, Quot.sound}` and `verleank audit` 12/12 PASS):
    - **`arange_i64`:** Pre-sized `vec![0; count]` + branch-free `wrapping_add` unlocked AVX2 SIMD auto-vectorization (`1.32x` wrap / `1.34x` raw geomean **faster than NumPy C**, `3.62x` vs pre-optimization baseline).
    - **`take_wrap`:** Precomputed 128-bit Barrett reciprocal (`fast_rem_u64`, formally proved exact in Lean) + `[-n, n)` fast path + pre-sized `vec![0; m]` eliminated all `DIV/REM` from the loop (`0.83x` wrap/raw geomean vs NumPy C, `0.94x` raw on `small_wrap_200k`, `∞x` on `adversarial_i64min`, `1.61x` vs baseline).
  - **Follow-up (`verleank hunt --coverage` & offline fallback):** Added zero-dependency Python 3.12+ PEP 669 (`sys.monitoring` `LINE | BRANCH`) per-function line & two-arm branch coverage (`--coverage`, `--coverage-module M`) piggybacked as per-call deltas across the isolated worker pipe (surviving `SIGKILL` timeouts and crashes) to support Ephyra-style inductive strategy refinement without external dependencies, plus offline-first `uv run --offline --with ...` resolution with automatic online fallback (guarded by a driver `started.flag` sentinel and `--offline` / `UV_OFFLINE` override).

## ADR-035: Python-Only FFI Precondition Enforcement & Conditional `export_<fn>_sound`
* **Context:** Previously, Lean FFI (`lean/FFIExports.lean`) enforced decidable preconditions inside compiled Lean (`dec_pre_*` + `if @decide ... else FFI.Codec.encErr 3`) while Rust PyO3 FFI (`dist/<pkg>_ffi.py`) enforced them only in the generated Python wrapper. Keeping precondition checks out of both Lean and Rust keeps the compiled native code and proofs uniform, avoids runtime `@decide` overhead in Lean exports (e.g., `O(n)` `Sorted` check on `O(log n)` `binary_search`), and eliminates `Decidable` instance boilerplate in `FFIExports.lean`.
* **Decision:**
  - Removed runtime precondition checking (`dec_pre_*`, `if @decide ...`, `FFI.Codec.encErr 3`) from `generate_lean_exports` in `core/python/pyspec/ffi_gen.py` and from `verleankBinarySearch` in `examples/lean/Benchmarks/FFIExports.lean`.
  - Weakened kernel-checked `theorem export_<fn>_sound` in `generate_lean_exports` so every function with a precondition proves the conditional implication `((Pre args) → (Spec.post args (Impl args)))` (still bridged across `SpecEquiv.*_pre_equiv` / `*_pre_refines` under standard axioms `{propext, Classical.choice, Quot.sound}`).
  - Added Python-side precondition enforcement to `generate_python_wrapper` (`FFIModuleSpec.py_spec_relpath` + `FFIFuncSpec.py_pre_check` calling cached `_check_spec_pre` from `spec/spec.py`, plus `FFIFuncSpec.py_pre_expr` for standalone FFI specs such as `examples/python/benchmarks/ffi_spec.py`), matching Rust PyO3 FFI uniformly.
  - Updated `cli/verleank/ffi_cmd.py` and `cli/verleank/audit.py` (`tcb.ffi_preconditions` reports `"enforced in Python FFI wrapper (assumed in export_sound)"`), regenerated `projects/sat_solver/` FFI, and updated `tests/test_ffi.py` and `tests/test_cli.py`.
* **Consequence:**
  - Neither Lean (`Impl.lean` / `FFIExports.lean`) nor Rust (`rust/src/lib.rs` / `dist/py_bridge/src/lib.rs`) checks preconditions at runtime; Python FFI wrappers enforce decidable `@requires` uniformly across both backends, and `TCBFootprint` explicitly records Python FFI wrappers as trusted for precondition enforcement.

## ADR-036: Idiomatic `Spec.lean` + `SpecEquiv.lean` for Rust Python Specs, Readable Drop-In PBT & Auto-Generated `playground.py`
* **Context:** Three usability and auditability gaps remained across FFI-enabled projects (especially `projects/numpy_verified/`):
  1. `--from rust --spec python` hardcoded `idiomatic_spec = false`, forcing users and auditors to inspect heavily parenthesized `GeneratedSpec.lean` directly instead of a clean human-readable `lean/Spec.lean` bridged by biconditional `SpecEquiv.lean` (unlike Python-origin projects such as `projects/sat_solver/`).
  2. Generated `pbt/test_spec_pbt.py` embedded ~115 lines of `importlib` / contract / counterexample boilerplate and called `_native_fn('...')` instead of importing `<pkg>_ffi` naturally as a drop-in.
  3. Rust projects did not generate an interactive Python playground at all, while Python-origin `sandbox.py` hid the FFI module behind `importlib` plumbing instead of showing natural drop-in usage.
* **Decision:**
  1. **Default `idiomatic_spec = true` in Aeneas types for `--from rust --spec python` (`cli/verleank/{manifest,aeneas,analyze,rust_scaffold,rust_audit,ffi_cmd,cli,prompt_gen}.py`):**
     - `verleank init --from rust --spec python` now defaults to `idiomatic_spec = true` (`--direct` opts out to `idiomatic_spec = false`, mirroring `--from python`).
     - `verleank sync` scaffolds agent/user-owned `lean/Spec.lean` directly in **Aeneas types** (`I64`, `Usize`, `Slice`, `alloc.vec.Vec`, `<Crate>.Types` — matching `--spec lean`, forbidding `GeneratedSpec`, `RustBridge`, `<Crate>.Funs`, `TimedFuns`, `TimeM`, `SpecEquiv`, and `Proof`) and `lean/SpecEquiv.lean` proving `RustBridge`-adapted equivalences (`Spec.<t>_pre ↔ GeneratedSpec.<t>_pre (bridge ...)`, `Spec.<t>_post ↔ GeneratedSpec.<t>_post (bridge ...)`, and `Spec.<t>_time_bound = (GeneratedSpec.<t>_time_bound (bridge ...)).toNat`; for executable Python targets without `@ensures`, `Spec.<t>_post` relates `bridge res = GeneratedSpec.<t>_spec (bridge ...)`).
     - Locked `lean/Challenge.lean` and `lean/comparator.json` declare Aeneas-typed `Spec.*` (`_pre`, `_post`, `_time_bound`) in `definition_names`, `SpecEquiv.*_equiv` in `theorem_names`, and state all main obligations (`<t>_correct` and `<t>_time_bound`) purely in `Spec` language (zero `RustBridge`/`GeneratedSpec` noise in main theorems or `Proof.lean`). `verleank audit` scans `Spec.lean`/`SpecEquiv.lean`/`Proof.lean`, enforces `Spec.lean`'s import boundary and `bwrap`-sandboxed Environment-level `check_locked_spec_closure` (confirming `Spec` never touches unlocked `rust/src/lib.rs`), verifies exact `SpecEquiv` signatures + `#print axioms`, runs `bwrap` `lake comparator`, and reports `lean/Spec.lean` in `TCBFootprint.auditable_spec_file`.
  2. **Clean, human-readable `pbt/test_spec_pbt.py` (`cli/verleank/{pbt,scaffold}.py`):**
     - Extracted generic PBT runtime helpers (`DEFAULT_PBT_SETTINGS`, `load_spec_module`, `assume_requires`, `assert_ensures`, `check_result`, `status_tag`, `unpack_args`, `ffi_strategy`, `replay_counterexamples`) into `cli/verleank/pbt.py`.
     - Generated `pbt/test_spec_pbt.py` now puts `dist/` on `sys.path`, imports `import <pkg>_ffi as verified` directly, and calls `verified.<target>(...)` cleanly in ~55–85 lines.
  3. **Auto-generated `playground.py` replacing `sandbox.py` (`render_playground_py` in `cli/verleank/scaffold.py`, wired into `sync_project`, `sync_rust_project`, `build_project_ffi`, `_build_rust_project_ffi`, and `cli.py`):**
     - Retired `_render_python_sandbox` / `sandbox.py` (automatically unlinking obsolete autogenerated `sandbox.py` on `verleank sync`/`ffi` while preserving user-edited files) and consolidated Python interactive experimentation into `<project>/playground.py` (with `# verleank:autogen` so user edits are preserved once removed).
     - Emitted for every Python-origin or FFI-enabled project: imports `<pkg>_ffi as verified` naturally (optionally falling back to `verified = None` before `verleank ffi` when Python callables exist in `spec/spec.py`), imports `spec` (with `verified.use_types(spec)` for custom ADTs) and `numpy as np` for NumPy-backed Rust crates, runs friendly side-by-side demo calls, replays saved `pbt/counterexamples.json`, and supports `-i` interactive REPL experimentation.
* **Consequence:**
  - `core/` remains completely untouched.
  - Upgraded `projects/numpy_verified/` to `idiomatic_spec = true` with a 41-line standalone `lean/Spec.lean`, proved `lean/SpecEquiv.lean`, updated `lean/Proof.lean` (all 8 theorems audited via `lean_verify` with standard axioms `{propext, Classical.choice, Quot.sound}`), removed `projects/sat_solver/sandbox.py`, regenerated clean `pbt/test_spec_pbt.py` and `playground.py` for both `projects/numpy_verified/` and `projects/sat_solver/`, and passed `verleank audit` on both projects (`12/12` and `10/10`).

## ADR-037: Unified Orthogonal CLI (`--spec` × `--impl` × `--spec-mode`), User-Locked `extend` Mode & Standalone `Spec.<name>_prop` Obligations
* **Context:** Earlier milestones accumulated overlapping flags (`--from python|lean|rust`, Rust-only `--spec lean|rust|python`, `--direct`, Rust-only `--lock-impl`, and the Python `@lean_spec` decorator). In addition, users needed a clean, uniform workflow across every `(spec, impl)` backend where:
  1. If an auto-generated spec (`GeneratedSpec.lean` or `rust/src/spec.rs`) is not expressive enough, the user can own and SHA-256-lock `lean/Spec.lean`, have `Challenge.lean` directly `import Spec` (zero `Spec.* := sorry` definition holes), prove only **one-way Hoare-consequence implication** (`→` / `≤`) against the primary spec, and add extra Lean-only targets (`Spec.<extra>_post`) or standalone theorem obligations (`Spec.<name>_prop : Prop`).
  2. All valid `(spec, impl)` pairs (including `--spec lean --impl python` and `--spec rust --impl rust --spec-mode idiomatic|extend`) share one consistent mental model and manifest format without special-case decorators like `@lean_spec`.
* **Decision:**
  1. **Orthogonal CLI & manifest (`cli/verleank/{manifest,cli,analyze,scaffold,rust_scaffold,audit,rust_audit,ffi_cmd,pbt_runner,prompt_gen,aeneas,rust_ffi}.py`):**
     - Replaced `--from`, `--direct`, and `@lean_spec` (removed from `core/python/pyspec/{__init__,decorators,checker}.py`) with three clean flags on `verleank init`: `--spec {python,lean,rust}` (default `python`), `--impl {lean,rust,python}` (default `lean`), and `--spec-mode {idiomatic,extend,direct}` (defaults: `idiomatic` for `--spec python`, `direct` for `--spec rust`, N/A/rejected for `--spec lean`). Added `--spec-mode` override to `verleank sync` so projects can graduate from `idiomatic` to `extend`.
     - Validated 7 combinations (`--spec rust` requires `--impl rust`; `--spec lean --impl python` verifies executable Python in `spec/spec.py` directly against locked `lean/Spec.lean` with no `Impl.lean` or `SpecEquiv.lean`).
     - Generalized `--lock-impl` to support both `--impl rust` and `--impl lean` (locking `lean/Impl.lean` and importing it directly in `Challenge.lean`).
     - `verleank.toml` serializes clean `spec`, `impl`, `spec_mode`, `lock_impl`, and `[[props]]` fields (while `load_manifest` retains backward-compatible reading of legacy `origin`/`idiomatic_spec`/`[rust].spec_source`).
  2. **First-class `--spec-mode extend` with direct `import Spec`:**
     - Because `lean/Spec.lean` is **user-owned and SHA-256 locked** under `--spec-mode extend` and `--spec lean`, `Challenge.lean` directly does `import Spec` (zero `Spec.* := sorry` holes, zero `Spec.*` in `comparator.json` `definition_names`). Under `idiomatic` mode (agent-authored `Spec.lean`), `Challenge.lean` keeps `Spec.* := sorry` holes so untrusted `Spec.lean` cannot inject typeclass instances or notations into `Challenge.lean`.
     - Under `extend`, `SpecEquiv.lean` proves one-way Hoare-consequence implications (`_pre_implies`: contravariant `primary.pre → Spec.pre`; `_post_implies`: covariant `Spec.post → primary.post` or `→ res = primary.spec`; `_time_bound_implies`: covariant `Spec.time_bound ≤ primary.time_bound`) for primary targets only.
     - Extra `Spec.<extra>_post` targets defined only in locked `lean/Spec.lean` (`lean_only = true`, supported for `--impl lean` and `--impl rust`) require no `SpecEquiv` theorems and generate `<extra>_correct` (+ optional `<extra>_time_bound`).
     - Standalone `Spec.<name>_prop (args...) : Prop` obligations (`PropSpec`) in locked `lean/Spec.lean` generate `theorem <name>_prop (args...) : Spec.<name>_prop args := by sorry` in `Challenge.lean`, checked by `#print axioms` and `bwrap` `lake comparator`.
     - `source_escape_scan` forbids `Spec.lean` from importing `Impl`, `Proof`, `SpecEquiv`, `Challenge`, `<Crate>.Funs`, or `TimedFuns` (and in `idiomatic` mode additionally forbids `GeneratedSpec` and `RustBridge`).
* **Consequence:**
  - Every supported `(spec, impl, spec_mode)` combination shares one orthogonal CLI, one manifest schema, and one uniform audit trust boundary.
  - Migrated all three showcase projects (`projects/sat_solver`, `projects/rust_isqrt`, `projects/numpy_verified`) to the clean manifest format and added full E2E coverage for `--spec-mode extend` (Lean and Rust), extra Lean-only targets, standalone `Spec.*_prop` theorems, `--spec lean --impl python`, and `--spec lean --impl lean --lock-impl`.

## ADR-038: One Sandbox for All Agent Code in `verleank audit` (Lean, Rust, Python)
* **Context:** ADR-032 sandboxed Lean only; `cargo test` and the Python/FFI tests still ran agent code with the auditor's privileges. Closing that gap turned up further ways for project files to run code outside the sandbox. The first four were reproduced with harmless probes; the last two follow from how elan and nightly cargo resolve those files:
  1. A crate could run code during `cargo check` and Charon, not only `cargo test`: a `path` dependency brings its own `build.rs`, and the policy scan did not look at dependencies.
  2. A `rust-toolchain.toml` in the project makes the rustup shim run a project-supplied `cargo` / `rustc`.
  3. The compiled `py2lean` backend was cached in `<project>/.verleank/native_transpiler/` and loaded into the audit process itself, guarded only by the hash of a public file. A planted build could have forged a passing report.
  4. The Lean sandbox bound `/` read-only, which left Unix sockets usable: code inside it could connect to the session bus and to the user's `systemd`, which start programs outside the sandbox. `lake comparator` was not affected (it hides `/run/user`).
  5. elan follows the project's `lean-toolchain`, which can name a release of any GitHub repository, and the audit started `lean` in the project to locate the toolchain.
  6. `cargo-features` in `Cargo.toml` unlocks nightly-only profile settings such as `rustflags`, and Charon uses a nightly cargo.
* **Decision:**
  - `cli/verleank/sandbox.py` holds the one `bwrap` policy: ADR-032's, plus `/run` and `/var` hidden (as in Lake's own sandbox) and a refusal to expose any directory that contains a hidden one. `LeanRunner` uses it for `lake` / `lean`; `AgentSandbox` uses it for `cargo check`, `cargo test`, Charon and pytest.
  - Cargo and Charon work on a throwaway copy of `rust/` without `target/`, mounted at the crate's own path. The project is read-only and no cached build output is trusted.
  - Python tests see the project read-only. `[hunt].packages` are installed on the host from wheels only (`uv pip install --only-binary :all:`, cache first), because building a source distribution runs its code. `[hunt].python` is located without being run and starts only inside the sandbox.
  - `validate_rust_crate_policy` allows only `Cargo.toml` tables that describe the crate itself, and rejects dependencies, toolchain files and enclosing workspaces. It applies to every `verleank` command that builds the crate, not only to the audit.
  - The compiled transpiler is cached in `core/lean/.lake/native_transpiler/<source hash>/`, never in a project.
  - The audit requires `lean/lean-toolchain` to equal verleank's own pin, refuses an `[rust].aeneas_dir` inside the project, refuses projects with symlinks that lead outside them (new `project_symlinks` check, reported only on failure), and exposes `path` dependencies only if they are Lake packages.
  - The check keeps the name `lean_sandbox` so `--json` consumers do not break; it now covers all agent code.
* **Consequence:**
  - Rust crates with dependencies are now rejected by `sync`, `translate`, `pbt`, `ffi` and `audit`. The guide already described `rust/` as dependency-free.
  - Property tests that write into the project, or need the network, fail under `verleank audit` (they still work under `verleank pbt`).
  - Remaining limits:
    - `verleank pbt`, `hunt`, `bench` and `ffi` still run agent code on the host; only `audit` is meant for untrusted projects.
    - The rest of the host filesystem (`/etc`, `/usr`, `/opt`, ...) stays readable inside the sandbox.
    - An `[rust].aeneas_dir` elsewhere on the machine is trusted. Pass `--aeneas-dir` to choose the checkout yourself.
    - The Rust FFI `.so` is checked against `locks.json`, which the agent can write, and is not rebuilt. It is only ever loaded inside the sandbox.

## ADR-039: Rust Structs and Enums in Python Specs and the Python FFI
* **Context:** Aeneas translates structs and enums, but verleank stopped at its own two borders. `rust_bridge_fn` rejected user types under `--spec python`, and `rust_ffi.py` rejected them for every spec language. Tuples with a Python spec also failed, because `analyze.py` left `tuple[...]` untranslated. The main risk is a silent mismatch: two swapped fields of one type still typecheck in Lean. Aeneas's Lean output cannot rule that out, because it drops the field names of enum variants.
* **Decision:**
  - `cli/verleank/rust_types.py` reads types, field names and variant names from Charon's LLBC (`TranslationReport.rust_adts`).
  - `render_adt_bridges` pairs a Python dataclass or union with the Rust struct or enum of the same name and requires equal sets of field and variant names. Order is free. Unnamed fields, generic types and a missing or duplicate Rust type are errors. A variant that wraps one struct (`Mark(Point)`) takes that struct's field names.
  - The generated functions (`RustBridge.toSpec_<T>`, `@[simp]`) are appended to the locked `lean/RustBridge.lean`. `sync` now writes that file after the translation, and `audit` compares it in `retranslate_determinism`, where the fresh LLBC exists, instead of `retranspile_determinism`. Projects without such types keep the same file byte for byte.
  - The PyO3 bridge converts through a local `Bridge` trait. The Rust code names every field, so `rustc` checks names and types again. The facade's dataclasses are keyword-only and are passed to each native call as `_TYPES`; there is no global state in the extension. `@requires` predicates get values rebuilt with the spec's own classes, so `match` in a predicate works.
  - `verleank ffi` runs Charon + Aeneas only when a target needs this bridge, for the field names and to tell `&T` from `T`.
  - `spec_pbt.rs` gets generated `Arbitrary` impls, except for types that `tests/common/mod.rs` already covers. Python strategies for dataclasses are deferred, so recursive types no longer overflow the stack.
* **Consequence:**
  - Values with user types are copied, not shared; NumPy arrays stay zero-copy only as direct arguments and results.
  - `RustBridge.lean` is part of the TCB and now depends on Charon's field names, which the audit already trusts for the translation itself.
  - A type used by a Python spec must live in the locked `rust/src/types.rs`; `check_locked_spec_closure` enforces it.

## ADR-040: Typed Contract Formulas and Class-Correct Precondition Checks (`core/`)
* **Context:** Two bugs in the TCB, both older than ADR-039.
  1. `ast_lower._logic` (contract lambdas and `Prop` definitions) did not track the types of lambda and comprehension variables. `res[0]` on a tuple became a list lookup, and a comparison inside a tuple (`(xs, len(xs) > 0)`) stayed a `Prop` where Lean needs a `Bool`. Both produced Lean that does not compile. Executable functions use a different path and were correct.
  2. The generated Lean FFI wrapper evaluated `@requires` on the caller's dataclasses, while the predicate's `match` tests the classes of `spec.py`. A valid value could be rejected, and with a `case _: return True` branch an invalid one was accepted, so the exported theorem's hypothesis did not hold for that call. Kernel-checked proofs were not affected.
* **Decision:**
  - `_bound` scopes variable types while a lambda or comprehension body is lowered. Tuple indexing emits the new `tuple_get` operation, printed like the executable path's projection. Tuple and list elements that are propositions are wrapped in `decide`.
  - Elements that `decide` cannot handle (`forall`/`exists`, equality of union values) raise a `LowerError` that points to a `@spec` function.
  - `ffi_gen.PY_TO_SPEC` rebuilds arguments that contain user types with the classes of `spec.py` before the check. The Rust wrapper uses the same function; its first version skipped sequences other than `list` and `tuple`.
* **Consequence:**
  - Every existing spec translates byte for byte as before. `transpiler_core.py` is unchanged, so `TranspilerCore.lean` and its proofs are too.
  - Lean FFI wrappers with user types must be rebuilt with `verleank ffi`; until then `audit` reports them as stale. `projects/sat_solver` was rebuilt. Its precondition reads fields only, so it was never affected.
  - The check walks the whole argument once more in Python on each call.

## ADR-041: Random Contracts as the Test Oracle for Contract Lowering and FFI Preconditions
* **Context:** Function-body lowering is proved and fuzzed, but only one hand-written contract was ever compared between Python and Lean. A contract that is translated wrongly but still compiles makes Lean prove the wrong statement, and `verleank audit` cannot notice because it re-runs the same translator. ADR-040 fixed two bugs in this untested area.
* **Decision:**
  - `tests/contract_fuzz.py` generates well-typed contracts. It goes through every contract operation in turn instead of picking at random, and most contracts have the form `res == <expression>` with `res` set to the true value half of the time. An earlier version made mostly trivial contracts and missed a re-planted ADR-040 bug.
  - `tests/test_contract_fuzz.py` compares the Python predicate with `decide` on the Lean proposition, and calls the real generated Lean and Rust wrappers (compiled library stubbed) with dataclasses from the wrapper and from a second import of `spec.py`.
  - Known gaps are strict `xfail` tests and are left out of the generator, so closing one makes its test fail until the mark is removed.
* **Consequence:**
  - No contract that compiled had a different truth value in Lean.
  - The tests exposed that both wrappers evaluated `@requires` on inexact values; ADR-042 fixes it.
  - **Open, fails loudly:** nine contract forms pass the checker but produce Lean that does not compile; `test_accepted_contract_compiles` lists them.
  - Three wrapper cases need `uv run --with numpy pytest tests/test_contract_fuzz.py`; the project environment has no NumPy and skips them.

## ADR-042: `@requires` Is Checked on Exact Values
* **Context:** The wrappers evaluated `@requires` on the caller's own values. In the Rust wrapper these could be 64-bit NumPy integers, also nested in lists, tuples, structs and `Option`, so `x * x < 100` passed for `x = 2**32`. In the Lean wrapper a `tuple` or `deque` given for a `list` never equals a list, so `xs != [1]` passed for `(1,)`. The proof's hypothesis was then false for an accepted call.
* **Decision:**
  - `_to_spec(value, ty)` follows the declared type: exact `int`s, real lists and tuples, and the classes of `spec.py`. Both generators render `ty` and the `_SPEC_FIELDS` table; an unknown class is a `TypeError`.
  - The Rust wrapper converts array parameters with `.tolist()`, except when `spec.py` uses the parameter only as `len(...)` in `@requires` (`_only_measured`). Conversion made `take_wrap` about 55 times slower at 1e6 elements, and the length of an array is already exact.
* **Consequence:**
  - `generate_rust_python_wrapper` takes the text of `spec.py`; `verleank audit` passes the locked file, so the exemption is re-derived.
  - A rule that reads the contents of an array costs one conversion of that array per call.
  - `projects/sat_solver` and `projects/numpy_verified` were rebuilt; the `numpy_verified` wrapper is unchanged.
  - When `spec/spec.py` was missing at run time, both wrappers skipped the check without a warning; ADR-043 adds one.

## ADR-043: Preconditions Are the Caller's Responsibility
* **Context:** The exported theorem says "precondition implies postcondition", so it holds whether or not anybody checks the input. The audit report nevertheless said that preconditions are "enforced in Python FFI wrapper", which made the check look like part of the guarantee. It also costs time: a sortedness rule takes longer than the binary search it guards.
* **Decision (user, 2026-12-22):**
  - The wrappers of both lanes do **not** check `@requires` by default. `CHECK_REQUIRES = True` in `dist/<pkg>_ffi.py` turns the check on, for example while debugging. The generated `playground.py` turns it on, because its sample arguments may violate a rule.
  - The audit report and the docs call preconditions the caller's responsibility.
  - If the check is on but the function cannot be found in `spec/spec.py`, for example because the file is missing, its first call emits a `RuntimeWarning`.
  - The check is not moved into Lean (see ADR-035). A function that has to handle bad input should say so in its postcondition.
* **Consequence:**
  - A call that violates `@requires` usually returns a meaningless result without an error: `take_wrap` on an empty array returns `[0, 0]`, and `solve_sat` with an undeclared variable returns `Sat([False])`. Type errors, and negative values for `nat`, are still rejected.
  - `PY_CHECK_REQUIRES` in `core/python/pyspec/ffi_gen.py` is the one implementation for both lanes. ADR-042 still describes how the values are converted when the check is on.
  - `projects/sat_solver` and `projects/numpy_verified` were rebuilt; `sat_solver`'s domain tests turn the check on.

## ADR-044: Verified Translation of Contracts
* **Context:** The meaning of function bodies was proved to survive translation, but contracts went from the Python AST straight to the Lean formula in about 400 unproved lines, and the only theorem said that the finished formula is copied unchanged. A mistranslated contract makes Lean prove the wrong statement, and nothing later can notice.
* **Decision:**
  - `ast_lower.py` now only builds a `PyForm`, a tree of the contract as written, with names and the two meanings of `+` resolved. `lower_form` in `transpiler_core.py` makes every other choice: `Prop` or `Bool`, `decide`, quantifier bounds, filters, `= true`, and natural-number conversions.
  - `core/lean/ContractProof.lean` defines what a `PyForm` means in Python (`evalForm`) and what a formula means in Lean (`meaning`). `lower_form_sound` proves that whenever Python has a value, Lean means the same value; `contract_sound` states it for `Prop`s and `lower_logic_decl_sound` for the generated `_pre` / `_post`.
  - `evalForm` has no value where Python raises, for what the checker rejects (such as an unguarded index), and for constructs that are not covered yet.
  - `meaning` gives a tuple or array with a bare `Prop` element an arbitrary value, because Lean would not elaborate it. The ADR-040 bug therefore breaks the proof.
* **Consequence:**
  - The generated Lean is byte-identical for every spec in the repository and for 1,500 random contracts.
  - The proof fails for each of 7 planted bugs, among them the ADR-040 tuple bug, a wrong range bound, an ignored filter and swapped operands.
  - Covered: 18 of the 19 contracts in `examples/` and `projects/`, and 92% of 3,000 random formulas. **Not covered:** lambdas given to `count_p`, `forall_in_range` and `exists_in_range`, `match` in `Prop` definitions, `len` and `<` on strings, and `in` on a list of optionals. The counts above only look for lambdas and `match`.
  - **Still trusted:** that `evalForm` describes Python; parsing and name resolution (`ast_lower.py`); the printer and Lean's elaboration; and that `SpecCore` predicates match `pyspec.predicates`. `tests/test_contract_fuzz.py` tests these together.
  - The theorem `lower_logic_decl_preserves_formulas` is replaced by `lower_logic_decl_sound`.
  - ADR-045 extends the coverage and compares the definition of Python's meaning with CPython.

## ADR-045: Contract Proof Compared with CPython, Lambdas and `match` Covered
* **Context:** ADR-044 is only as good as its hand-written definition of what a contract means in Python, and nothing compared that definition with Python. It also left out lambdas given to `count_p`, `forall_in_range` and `exists_in_range`, and `match` in `Prop` definitions.
* **Decision:**
  - `evalWith` is a computable version of the definition with the meaning of `forall` / `exists` as a parameter; `evalForm` is `evalWith` with the real quantifiers. `tests/test_contract_fuzz.py` runs `evalWith` on random contracts, on contracts with unguarded indexing, on random `match` helpers, and on every built-in total function with all small arguments, and requires CPython's result.
  - Optional values are represented as Python sees them, the value itself or `None`. The first version wrapped them in `some`, and the comparison showed that it was wrong for `a == Box(b, 2)` with an optional field: `False` in the definition, `True` in Python and in the real Lean.
  - `FSpan` represents the three predicates with a lambda, and `lower_span` translates it. The proof uses the real `SpecCore.CountP`, `ForallInRange` and `ExistsInRange`. `match` is covered with nested, alternative and `as` patterns.
  - `FLambda` is removed. A lambda anywhere else in a formula is rejected. Comparing two lambdas used to be accepted, although Python compares identity and Lean compares behaviour.
* **Consequence:**
  - All 19 contracts and 8 helper definitions in `examples/` and `projects/` are covered. The generated Lean did not change.
  - The comparison catches 9 of 10 mistakes planted in the definition. The tenth, `some p` also matching `None`, makes no difference for the patterns that the test generates; looking into it led to the `as` bug of ADR-046. The proof fails for 12 of 14 bugs planted in the translator. The other two omit a `Prop`-to-`Bool` conversion that Lean inserts itself.
  - **Not covered:** a named function as the predicate of the three span predicates; `len` of a string. `forall` and `exists` cannot be run in Python, so their definition is still reviewed by hand only. The assumptions in the header of `ContractProof.lean` remain.
  - The comparison led to two soundness bugs in the unproved part of `core/`, fixed in ADR-046.

## ADR-046: Optionals Mean the Same in Python and Lean
* **Context:** ADR-045 exposed two places where accepted Python had a different meaning in Lean, in contracts and in function bodies. The generated Lean compiled, and the proof could not notice, because both happen before `lower_form`. No spec in this repository was affected.
  1. `case Box(_ as v, _)` on an optional field became `Box.mk (some (v@_)) _`, which does not match `none`. Python matches `None`.
  2. Python has a single `None`, but `Option (Option α)` has `none` and `some none`. For `a == [None]`, `get_opt(a, 0) is None` is `True` in Python and was false in Lean.
* **Decision:**
  - `_pattern` in `ast_lower.py` adds no `some` around an `as` pattern whose inner pattern can match `None`.
  - The checker rejects `Optional[T]` when `T` is `None` or optional itself (`E_TYPE`), as the FFI already did.
  - `ast_lower.py` rejects `get_opt` on a list whose elements may be `None`, and on a list whose element type it cannot determine. `get_or(xs, i, None)` reads such a list. The variable of a lambda in `count_p`, `forall_in_range` and `exists_in_range` now has a type, so the check also works there.
* **Consequence:**
  - The generated Lean is byte-identical for every spec in the repository and for 1,500 random contracts, and none of them is rejected.
  - `tests/test_formula_lowering.py` covers both. The random `match` helpers now contain `as` patterns, and with the old behaviour put back, the comparison of ADR-045 fails.
  - Specs that use `Optional[Optional[T]]`, or `get_opt` on a `list[T | None]`, must be rewritten.

## ADR-047: `all`, `any` and List Comprehensions in Bodies and Contracts
* **Context:** `all(...)` / `any(...)` worked only in contracts, and list comprehensions only in function bodies. The two are translated by different code.
* **Decision:**
  - **Bodies:** two new primitives, `PrimAll` and `PrimAny`, apply to a comprehension. The printer fuses the two into `xs.attach.toList.all (fun ⟨x, _⟩ => ...)` or `(List.finRange n).all (...)`. `attach` keeps recursive functions terminating. `toList` is there because `simp` gets stuck on `xs.attach.all`.
  - **Contracts:** a new form `FComp` becomes `Array.map` over `Array.filter`; `range(lo, hi)` becomes an array. The variable has a type in the generated Lean, because Lean otherwise takes a `bool` variable for a `Prop`.
  - `all([...])` and `all(flags)` mean the same as the generator form in both places. `flags` becomes `flag for flag in flags`.
  - The checker rejects `all` and `any` over values that are not `bool`, and `if n` with an `int` in a generator.
* **Consequence:**
  - `ContractProof.lean` covers `FComp` and `range`; its theorems are unchanged. The proof fails for each of 5 bugs planted in the new translation. The printer is outside the proof: random tests or the exhaustive range check catch each of 5 bugs planted there.
  - Random contracts now contain comprehensions, and the same generator also tests function bodies against CPython.
  - The generated Lean of every existing spec is unchanged.
  - **Known gaps (Lean does not compile, so nothing wrong can be proved):** `any(... for v in [None, a])` as an argument of a class or function in a contract; `[get_opt(xs, i), None]` in a body.

## ADR-048: The Checker and the Lowering Accept the Same Calls
* **Context:** The checker rejected mutating methods and unknown function names, and let every other call through. In function bodies the lowering then failed with an internal error (`xs.index(v)`, `max(xs)`, `list(xs)`). In contracts it wrote unknown calls into the Lean file unchanged, and one of them compiled with another meaning: `max(xs)` became `max xs`, a function. So `max(xs) == max(ys)` compared two functions, and `max(r) != max(xs)` could be proved for an implementation whose result has the same maximum. `ContractProof.lean` did not notice, because it gives such calls no meaning in Python and therefore states nothing about them.
* **Decision:**
  - The checker accepts only the calls that the lowering translates: `xs.copy()` as the only method, `len`, `abs`, `str`, `all` and `any` with one argument, `min` and `max` with two, and `range` with one or two arguments as what a loop or comprehension iterates over. The messages name a total replacement where there is one.
  - The lowering rejects a function name in a formula that is neither a module function nor a local variable, so a future gap in the checker cannot reach Lean.
  - "Unsupported" errors of the lowering show the line number and the source text instead of a syntax tree.
  - `xs.copy()` now also works in contracts.
* **Consequence:**
  - The generated Lean is byte-identical for every spec in the repository, and none of them is rejected.
  - Contracts that use `max(xs)` or `min(xs)` on a single list must be rewritten. Proofs about them did not show what the Python contract says.
  - `tests/test_checker_soundness.py` covers each rejected form in a body and in a contract, and checks that the replacements work.
  - **Known gap (fails safely in the lowering):** a lambda as an argument of `count_p`, `forall_in_range` or `exists_in_range` in a function body.

## ADR-049: Optionals and String Lengths in Contracts Compile
* **Context:** Lean does not always turn a plain value into an `Option` by itself. So `res == -a`, `res == (a if a > 0 else None)`, `res == [a, None]` and `a in xs` (for `xs: list[int | None]`) passed the checker, but the generated Lean did not compile. The same happened to `len(s)` for a `str`, in contracts and in function bodies, although `docs/pyspec_subset.md` lists it.
* **Decision:**
  - `ast_lower.py` passes the expected type down when it lowers a contract, as it already did for function bodies. Comparisons, `in`, `+` on lists, arguments, list and tuple elements and the branches of an `if` provide it.
  - A plain value where an optional is expected becomes the new form `FSome`, printed as `some x`. A `Prop` inside it gets `decide`.
  - `some` is left out where Lean adds it anyway (`_operand`), because locked specs contain the shorter text.
  - The type of a list, of `xs + ys` and of a conditional expression now depends on all parts, not only on the first one.
  - `len(s)` becomes `(String.length s : Int)`.
* **Consequence:**
  - `ContractProof.lean` covers both. `evalWith` gives `FSome` the value of its argument and no value to `some none`, which has no counterpart in Python.
  - The random contracts now contain these forms, so they are compared with CPython. Six of the thirteen `xfail` tests are gone; one of them, `any(v is None for v in [None, a])` as an argument, had the same cause.
  - The generated Lean of every existing spec and of 3,600 random contracts from the previous generator is byte-identical.
  - **Known gaps (Lean does not compile, so nothing wrong can be proved):** the seven remaining `xfail` tests (six about a `Prop` where Lean needs a `Bool` or the other way round, one about alternatives inside a pattern); `len([None for x in xs])` and `None == None`, where nothing says what `None` is an option of; `[a, None]` in a body without an expected type (ADR-047); `-a` in a chained comparison with an optional.
  - **CPython bug:** in 3.12 and 3.13, `[[a for a in [9]] for v in range(2) if all(a == 1 for z in range(1))]` raises a `NameError` if `a` is a parameter of the surrounding lambda. If a random test fails this way after a change to the generator, the contract is not at fault.

## ADR-050: Contracts That Mix `bool` and `Prop` Compile, or Are Rejected With a Reason
* **Context:** Seven contract forms still passed the checker although their Lean did not compile (ADR-049). In six of them Lean needs a `bool` where the formula is a `Prop`, or the other way round. The seventh is `case Pt(1 | 2, _)`: Lean only allows alternatives outside of other patterns.
* **Decision:**
  - The left side of `in` gets `decide` if it is a `Prop`: `(a > 0) in flags`.
  - The variable of a `count_p` lambda is printed with its type (`FSpan.typed`), because `CountP` takes the lambda before the list. That is enough for `lambda v: v and a > 0` and for `any` and `all` inside.
  - Lean converts the branches of an `if` to the type of the first one. If some branch is a `Prop` that Lean cannot compute, a plain `bool` in the first one becomes `b = true`.
  - `==` between `bool` values becomes `iff` if one side only compiles as a `Prop`, as in `res == (not (s == Nil()))`.
  - `C(1 | 2)` becomes `C(1) | C(2)`, in contracts and in function bodies.
  - A comparison of unions, `forall`, `exists` or a `Prop` helper is rejected where Lean has to compute a value. While it lowers a formula, `ast_lower.py` records these parts, so the error names the exact one and its line.
* **Why not derive `DecidableEq` for unions:** Lean cannot derive it for a union that contains lists of itself, such as the YAML documents in `projects/`. It would also change the generated types, and with them the fingerprint of every locked spec that uses a union.
* **Consequence:**
  - The seven `xfail` tests are gone. The random contracts now contain all of these forms, so they are compared with CPython.
  - `ContractProof.lean` covers the new `decide` and `FSpan.typed`. The other changes only choose between forms that it already covers.
  - The generated Lean of every existing spec is byte-identical. Contracts with a `count_p` lambda get a different text (`fun (v : Int) => ...`), so a locked spec outside of this repository that uses one needs a new `verleank sync` and a new approval.
  - Alternatives are multiplied out: `C(1 | 2, 3 | 4)` becomes four patterns.
  - **Known gaps (Lean does not compile, so nothing wrong can be proved):** those of ADR-049 about optionals whose type nothing determines; an `int` as the condition of an `if` when it comes from a loop over a literal list, `x if v else y for v in [1, 2]`, which the checker should reject with `E_BOOL_INT`; and, found by the new random bodies but older than this change, an index loop inside a loop over a literal list with a condition that is always true, `all(all(xs[i] <= a for i in range(len(xs))) for v in [b for b in [1, 2] if a >= a])` in a function body, where `grind` runs out of time (strict `xfail` test).

## ADR-051: `verleank ffi` Refuses Files That Changed After the Proof
* **Context:** `verleank ffi` built `lean/Proof.lean`, which is about the translation in `lean/<Crate>/`, but compiled the module from `rust/`. If the Rust code had changed since the last `verleank translate`, it built the new code and recorded it as verified. Only `verleank audit` noticed. Writing `projects/kadane` also showed that a Rust function named like its crate did not compile in the bridge, that NumPy was missing from the dependencies, and that the audit never listed `SpecCore` predicates for Rust projects.
* **Decision:**
  - `translation_drift` in `rust_scaffold.py` compares a fresh translation with the Lean files of the project. `ffi` and `audit` both use it, so they cannot disagree.
  - `ffi` also checks the hashes of the locked files, for Lean and Rust. `--allow-unverified` skips both checks.
  - If a target is named like its crate, the bridge uses `::crate_name::f` and `wrap_pyfunction!(crate::f, m)`. Every other bridge keeps its text, so recorded `dist/` hashes stay valid.
  - `numpy` is a normal dependency: the wrapper of every Rust module with arrays imports it.
  - The audit of a Rust project lists the `SpecCore` predicates in `GeneratedSpec.lean` and `Spec.lean`, as for Lean.
* **Consequence:**
  - `verleank ffi` on a Rust project needs Charon and Aeneas even if no type needs the bridge, and one more translation (a few seconds). `--allow-unverified` works without them.
  - After a change in `rust/`: `verleank translate`, repair the proof, then `verleank ffi`.

## ADR-052: A Body Next to `@ensures` Gets a Warning That Points to `@oracle`
* **Context:** A `@target` with a body and `@ensures` looks as if the body were proved. For a Lean or Rust implementation the theorem is only about `@ensures`; the body was a test helper, and it was translated into `GeneratedSpec.lean`, which has to be trusted. `projects/kadane`, the README and the `tri_sum` tutorial were written like this, and `docs/spec_guide.md` recommended it. `@oracle` already does the same: `verleank pbt --python` checks its results against `@ensures`, and the compiled module is compared with it.
* **Decision:**
  - `verleank sync` prints a warning for a Python specification if a target with `impl` other than `python` has both an executable body and `@ensures`. It is not an error, so existing specifications keep working and their locks stay valid.
  - No warning if the body has a meaning in the proof: with `impl="python"` it is the implementation, and without `@ensures` it is the specification.
  - The guides use `...` with a separate `@oracle`. `projects/kadane` has no oracle: there, the slow version is easier to read than conditions, so it is a `@spec` function and `@ensures` requires the same result. A `@target` body without `@ensures` means the same and stays as a short form. A new decorator such as `@ensures(body)` was rejected, because this needs no new feature.
* **Consequence:**
  - The specifications in `examples/python/benchmarks` stay as they are. They have no `@target`, and the theorems in `examples/lean` say that the implementation equals the body.
  - `verleank pbt --lean` compares `Impl` with the body of a target. For a target with `...`, it checks `@ensures` instead.

<!-- Template for new entries:
## ADR-NNN: Short Title
* **Context:** What problem, quirk, or trade-off came up?
* **Decision:** What was chosen?
* **Consequence:** What changes for downstream modules or later phases?
-->
