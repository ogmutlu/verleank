# AGENTS.md — verleank Engineering & Verification Contract

Read `STATUS.md` and `DECISIONS.md` before modifying any file. Every agent working in this repository owns code quality, proof soundness, and clean handoff state.

---

## 1. Environment, MCP Workflow & Canonical Commands

* **Lean toolchain (pinned, do not change):** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`)
* **`Plausible` dependency (pinned):** `leanprover-community/plausible` @ tag `v4.36.0` (rev `054b228ce0ac61d767c6e71ba73a24728f191b72`)
* **Verified Lean options & imports:**
  * `import Std.WP` + `open Std.WP` (Hoare triples `⦃ P ⦄ prog ⦃ Q ⦄` / `⦃ P ⦄ prog ⦃ Q; E ⦄`)
  * `set_option experimental.vcgen true` (silences `vcgen` experimental warning; use `vcgen [...] with finish` or `vcgen with (try finish)`)
  * `set_option experimental.intrinsic true` (enables `given`/`requires`/`ensures`/`throws (e : ε) => ...` on monadic `def`s such as `Id α` / `Except ε α`, `while ... invariant exit => ... decreasing ... do`, `for ... invariant pref suff => ... do`, `assert P`, and optional `where finally | spec => ...`)
* **Inner proving loop (primary):** Use `lean-lsp-mcp` tools directly instead of running slow CLI rebuilds on every edit:
  * `lean_goal`, `lean_diagnostic_messages`, `lean_multi_attempt`, `lean_code_actions`, `lean_local_search` for tactic development and lemma discovery.
  * `lean_verify` to audit each completed theorem's axioms and scan for source-level soundness escapes (`unsafe`, `@[implemented_by]`, `set_option debug.*`).
  * `lean_build` only when dependency modules change and need recompilation / LSP refresh.
  * `lean_run_code` for quick standalone smoke tests.
* **Outer acceptance gate (before committing / handoff):** `./scripts/verify_lean.sh`:
  1. `core/lean`: `lake build`, `lake check` (`bwrap` `0.12.0` independent kernel replay covering `SpecCore`, `FFI.Codec`, `FFI.Transpiler`, `TranspilerCore`, `TranspilerProof`, and `ContractProof`, rejecting non-standard axioms), and `lake test` (`core_pbt`).
  2. `examples/lean`: `lake build`, staged `bwrap` `lake check`, and `lake test` (`benchmark_pbt`).
  * *Spec-vs-impl comparator (optional per-benchmark audit):* `cd core/lean && lake comparator --config=<file>` (available locally with `bwrap 0.12.0`)
* **Python checks, PBT, round-trip & `verleank` CLI (`uv` + `ty`):**
  * Package manager & env: root `uv` (`pyproject.toml` + `uv.lock` -> `.venv`, Python 3.13+, `ty 1.1.0`, `hypothesis`, `pytest`; no `mypy`/`pyright`).
  * Sync environment: `uv sync`
  * Static type check (`ty`, Stage 1 & repo-wide): `uv run ty check --error-on-warning core/python/pyspec cli/verleank scripts tests`
  * Unit, checker, PBT, round-trip, differential, FFI & CLI suite: `uv run pytest -v tests`
  * After changing contract lowering or an FFI wrapper: `uv run --with numpy pytest tests/test_contract_fuzz.py` (random contracts: Python vs. Lean, and Python vs. the definition in `ContractProof.lean`; ADR-041, ADR-045)
  * Regenerate Lean specs & binary `FFI/Transpiler.lean` from `transpiler_core.py` & Python benchmarks: `uv run python scripts/generate_specs.py`
* **Unified CLI & optional Rust + Aeneas frontend (`verleank init --spec {python,lean,rust} --impl {lean,rust,python} [--spec-mode {idiomatic,extend,direct}] [--lock-impl]`; Rust modules in `cli/verleank/{aeneas,rust_types,rust_scaffold,rust_audit,time_spec,rust_ffi,hunt,bench}.py`, never `core/`):**
  * Toolchain: a built Aeneas checkout on Lean `v4.36.0` (verified locally: sibling `../aeneas` @ `f23089f4`, Charon `0.1.336` at `<aeneas>/charon/bin/charon`), resolved via `--aeneas-dir` → `[rust].aeneas_dir` → `VERLEANK_AENEAS_DIR` / `AENEAS_HOME` → `aeneas` on `PATH` → sibling `../aeneas`. Never rebuild or modify the Aeneas checkout from `verleank`.
  * Spec modes: `--spec python` (default `--spec-mode idiomatic`, opt-in `extend` or `direct`), `--spec rust` (`--impl rust` only; default `--spec-mode direct`, opt-in `idiomatic` or `extend`), or `--spec lean` (`--spec-mode` N/A; locked `lean/Spec.lean`). Under `--spec-mode extend` and `--spec lean`, `lean/Spec.lean` is user-owned & SHA-256 locked, `Challenge.lean` directly imports `Spec` (zero `Spec.* := sorry` holes), `SpecEquiv.lean` proves one-way Hoare-consequence implication (`→` / `≤`), and `Spec.lean` may add extra Lean-only `Spec.<extra>_post` targets and standalone `Spec.<name>_prop : Prop` obligations. Optional `<target>_time_bound` unlocks locked `TimeM.lean` + derived `TimedFuns.lean` + `time_complexity_policy` anti-cheat.
  * Loop: optional `uv run verleank hunt <dir> [--coverage] [--coverage-module M] [--offline] --save` (fuzzes external `pbt/sut.py` with offline-first `uv` fallback, `SIGKILL` watchdog, and PEP 669 line/branch coverage → `pbt/counterexamples.json`) → `uv run verleank sync <dir>` → edit `rust/src/lib.rs` → `uv run verleank pbt <dir>` (`cargo test`, `-F unsafe-code`) → `uv run verleank translate <dir>` → prove `lean/Proof.lean` (`step*`, `scalar_tac`, `loop.spec_decr_nat`, `TimeM.loopIter_spec_decr`) → optional `uv run verleank ffi <dir> [--native-cpu] [--bench]` (zero-copy PyO3 + `rust-numpy` drop-in, structs/enums copied by field name, `lto = "thin"`) → optional `uv run verleank bench <dir> [--compare] [--check] [--save-baseline] [--asm] [--json]` & `uv run verleank prompt <dir> --optimize` (verified-optimization loop with `SIGKILL` watchdog, wrapper vs raw `_NATIVE` split, lockable `pbt/bench.py`, and release ASM inspection) → `uv run verleank audit <dir>`.
  * `verleank audit` runs every step that elaborates, builds or executes agent code (Lean, `cargo`, Charon, Python/FFI tests) inside `bwrap` (policy: `cli/verleank/sandbox.py`; Lean: `lean_sandbox.py`); it refuses without a working `bwrap` unless `--allow-unsandboxed` (report marked TAINTED). Gate: `uv run pytest -v tests/test_sandbox.py tests/test_lean_sandbox.py`.
  * Gates: `uv run pytest -v tests/test_bench.py tests/test_hunt.py tests/test_rust_python_spec.py tests/test_time_m.py tests/test_rust_ffi.py tests/test_rust_types.py tests/test_rust_aeneas.py` (offline unit tests always run; E2E tests skip without `cargo` + `lake` + `bwrap` + Aeneas), `uv run verleank audit projects/rust_isqrt`, and `uv run verleank audit projects/numpy_verified`.

### Lean 4.36.0 Toolchain Notes
* **Do not switch toolchains with `elan`.** Pin `core/lean/lean-toolchain` and `examples/lean/lean-toolchain` to `leanprover/lean4:v4.36.0` and use the system-installed Lean 4.36.0.
* **`Plausible` dependency:** Pin `leanprover-community/plausible` in `core/lean/lakefile.toml` to a `v4.36.0`-compatible tag/revision and verify it builds in the initial smoke test. Keep `Plausible` properties to at most 4–5 top-level quantified variables (or bundle inputs into a `structure`/tuple) to avoid the Lean 4.36 LCNF specialization regression (#16723).
* **`Decidable` instances:** `Decidable` is a `Bool`-backed structure in Lean 4.35+; write instances using `inferInstanceAs` or `decidable_of_iff` rather than assuming the legacy inductive definition.
* **Experimental option stability:** Only enable `experimental.vcgen` / `experimental.intrinsic` where needed, and log any 4.36.0 syntax quirks in `DECISIONS.md`.

Never mark a task complete without running `lean_verify` on new theorems and observing exit code `0` from `./scripts/verify_lean.sh`.

---

## 2. Hard Architecture & Module Boundary Rules

1. **Pure Idiomatic Lean 4 Everywhere:**
   * `SpecCore` and all generated/verified Lean specs must be 100% pure idiomatic Lean 4 using Lean stdlib (`Int.fdiv`, `Int.fmod`, `Array.extract`, `Option`) with no exception shims.
   * Standalone Lean benchmarks must build and verify importing only `SpecCore` and Lean stdlib.
2. **Keep `SpecCore` ultra-thin:**
   * Use native Lean 4.36 `do`-notation, `vcgen`, `requires`/`ensures`, `grind`, and `Plausible`.
   * Do **not** invent a custom imperative control-flow DSL or heap model inside Lean.
3. **Read-only specification trust boundary:**
   * Separate every benchmark or synthesis task into dedicated `Spec.lean`, `Impl.lean`, and `Proof.lean` files.
   * During implementation, optimization, and proof work, treat `Spec.lean` as **strictly read-only**. Never weaken a precondition, postcondition, or reference spec to make a proof pass.
4. **Python front-end discipline (Pure Total Immutable `pyspec`, TCB in `core/`):**
   * Keep the Trusted Computing Base strictly inside `core/` (`core/lean/` + `core/python/pyspec/`), separated from untrusted workflow utilities (`cli/verleank/`), example benchmarks (`examples/`), and tests (`tests/`).
   * Wrap Astral `ty` as Stage 1 (managed via root `uv`); never fork a type checker.
   * Keep Stage 2 (`core/python/pyspec/checker.py`) small, conservative, and strict matching `docs/pyspec_subset.md`: ban `Any`, `cast`, `eval`/`exec`, `dict`/`set`/`float`, mutable globals, `int`/`bool` conflation, all container mutation (`.append`/`.extend`/`xs[i] = v`/etc.), and all partial/throwing operations (`//`, `%`, `raise`, `try`/`except`, raw slicing, unguarded indexing).
   * `@oracle(for_="...")` functions (and private `_`-prefixed helpers reachable solely from them) are strictly **Python-only** (exempt from Stage 2, never transpiled to Lean, and banned from being referenced by non-oracle code/contracts).
   * Total floored division/modulo/indexing/slicing helpers (`safe_div`, `safe_mod`, `fdiv`, `fmod`, `get_opt`, `get_or`, `slice_list`) map 1-to-1 to pure Lean stdlib (`Int.fdiv`, `Int.fmod`, `xs[i.toNat]?`, `Array.extract`).

---

## 3. Lean 4 Verification Standards & Proof Anti-Patterns

### Required for Every Proof
* **Allowed axioms ONLY:** `propext`, `Classical.choice`, `Quot.sound`.
* Every benchmark theorem must pass `lean_verify` (during development) and `lake check` (via `./scripts/verify_lean.sh`, plus `lake comparator` where available).
* Every finite `SpecCore` predicate must ship with:
  1. A `Decidable` instance (so `Plausible` PBT works automatically), and
  2. `@[grind]` / `@[simp]` / `@[spec]` lemmas validated against real benchmark proofs—do not add speculative, unused lemmas.
* Run `Plausible` PBT checks on decidable specs and executable refinements before investing in long proofs.

### Strictly Banned Anti-Patterns
* **No `sorry`, `admit`, or custom `axiom`s** anywhere in committed code.
* **No `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by]`, `unsafe`, or `set_option debug.*` smuggling** in theorems.
* **No weakening `Spec.lean`** or sneaking extra preconditions into `Impl.lean` to dodge proof obligations.
* **No 200-line brittle tactic scripts** working around an awkward `SpecCore` definition. If a lemma fights `vcgen` or `grind`, simplify the `SpecCore` abstraction and log the reason in `DECISIONS.md`.
* **No silent performance regressions in `Impl.lean`:** Prefer single-owner `Array` updates (refcount = 1), `UInt64`/`USize` where appropriate, and tail recursion.

---

## 4. Multi-Agent Handoff Protocol

* **Check state first:** Read `STATUS.md` and `DECISIONS.md` before writing code so you do not duplicate work or undo an intentional design choice.
* **Log decisions:** Whenever you change architecture, work around a Lean 4.36.0 quirk, or change a `SpecCore` API, append a concise ADR to `DECISIONS.md` (Context, Decision, Consequence).
* **Atomic commits:** Commit logical milestones with clear messages (e.g., `feat(SpecCore): add Order predicates with Decidable and grind lemmas`). Leave zero untracked scratch files, debug `#eval` noise, or dead code.
* **Before stopping:**
  1. Run `lean_verify` on every benchmark theorem and run `./scripts/verify_lean.sh` (and Python tests once Phase 2 exists) to confirm 100% pass.
  2. Update `STATUS.md` with completed items, exact verification outputs, known issues, and the concrete starting task for the next agent.
  3. Update Section 1 of `AGENTS.md` if any verified option or command changed.
