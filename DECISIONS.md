# DECISIONS.md — verleank Architecture Decision Records (ADRs)

Record every non-obvious architectural choice, Lean 4.36.0 workaround, or deviation from `PLAN.md` here so later agents do not undo intentional design decisions.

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

---

<!-- Template for new entries:
## ADR-NNN: Short Title
* **Context:** What problem, quirk, or trade-off came up?
* **Decision:** What was chosen?
* **Consequence:** What changes for downstream modules or later phases?
-->
