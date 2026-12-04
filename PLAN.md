# Antigravity — Project Context & Plan
**Verified Specification, Property-Based Testing & Refinement Pipeline (Native Lean 4 + Strict Python Front End)**

---

## 1. Project Vision

Build an end-to-end formal specification, property-based testing (PBT), and verified optimization pipeline with **two first-class entry points** sharing one ultra-thin Lean 4 verification core:

1. **Pure Lean 4 Workflow (Standalone):** Lean developers write readable naive implementations and/or non-executable `Prop` contracts directly in Lean 4 using native `do`-notation, `requires`/`ensures`, `vcgen`, `grind`, and a curated spec vocabulary (`SpecCore`). Decidable specs and refinements are automatically fuzz-tested with `Plausible`, then verified into fast Lean implementations (`Array` in-place mutation, `UInt64`/`USize`, tail recursion) and optionally exported via C FFI—with **zero Python dependencies or Pythonisms**.
2. **Python-to-Lean Workflow (Domain-Expert Front End):** Domain experts write strictly type-checked Python (`spec.py`) using executable naive reference code, declarative contracts (`@requires`/`@ensures`), or both, backed by a 1-to-1 Python counterpart (`pyspec`) to `SpecCore`. `Hypothesis` validates executable specs immediately in Python; a two-stage checker + deterministic `py2lean` transpiler emits Lean targeting `SpecCore + PyCompat`; AI agents synthesize and prove fast Lean 4 implementations; and the Lean kernel verifies correctness before compiling a native shared library (`.so`/`.dylib`) drop-in that is re-verified against the Python PBT suite.

```text
PATH A (Pure Lean 4)                          PATH B (Domain Expert Python)
────────────────────                          ─────────────────────────────
[Native Spec.lean]                            [Domain Expert: spec.py]
 (Naive Lean, Prop, inductive, SpecCore)       (Naive Python, @requires/@ensures, pyspec)
       │                                             ├──► [Python PBT (Hypothesis)]
       │                                             │     Checks naive Python vs. executable contracts
       │                                             ▼
       │                                      [Stage 1: pyright / mypy --strict]
       │                                             ▼
       │                                      [Stage 2: PySpec AST Checker]
       │                                       (No-aliasing, bans Any/dynamic, positivity)
       │                                             ▼
       │                                      [py2lean Transpiler] ──► (SpecCore + PyCompat)
       └──────────────────────┬──────────────────────┘
                              ▼
                 [Read-Only Spec.lean]
                              ├──► [Lean PBT (Plausible)] (Decidable spec & uniqueness checks)
                              ▼
                 [AI Agent / Human Optimization Loop in Lean 4]
                  (Writes fast Impl.lean + Proof.lean using native do/vcgen/grind)
                              ▼
                 [Lean Kernel + Verifier Gate]
                  (lake build, #print axioms, lake comparator, Plausible, benchmarks)
                              ▼
                 [C FFI Export + Optional Python Wrapper (.so/.dylib)]
                              │
                              └──► [Python PBT (Hypothesis)]
                                    Checks compiled binary vs. executable contracts & naive spec
```

---

## 2. Core Architectural Decisions & Rationale

* **Option B — Ultra-Thin Lean Core Over Native Lean 4.35+ (No Custom Imperative DSL):**
  * Lean 4.35+ already provides native `do`-notation, `vcgen` (`Std.WP` + `SymM`, ~200x faster than legacy `mvcgen`), intrinsic `requires`/`ensures`/`invariant`/`decreasing`/`assert` (`experimental.intrinsic`), `grind`, `Plausible`, and `lake comparator`.
  * Do **not** invent a custom Dafny-like imperative language inside Lean. Keep the Lean layer razor-thin: native Lean syntax + a curated spec standard library (`SpecCore`) + `Plausible` testing glue + refinement/FFI utilities.
  * *Toolchain pinning:* Because `experimental.vcgen` and `experimental.intrinsic` evolve across minor releases, pin `lean-toolchain` to a single tested Lean 4.35+ release.
* **Two-Layer Separation (`SpecCore` vs. `PyCompat`):**
  * **`SpecCore`** is 100% idiomatic Lean 4 with zero Python semantics. Standalone Lean users import *only* `SpecCore`.
  * **`PyCompat`** isolates Python-specific quirks (`pyDiv`/`pyMod` floored division, negative indexing, `PyError`). Only `py2lean`-generated files import `PyCompat`.
* **Pure Lean 4 Implementations (No Rust / Aeneas):**
  * Optimized implementations are written directly in Lean 4, eliminating Charon/Aeneas extraction limits (`unsafe`, external crates, MIR artifacts, `Result`-monad translation overhead).
  * Lean 4 compiles to native C/LLVM and uses Perceus reference counting for $O(1)$ in-place `Array`/`ByteArray` mutation whenever refcount equals 1 (typically 10x–100x faster than pure Python).
  * Specs and implementations live in the same language, unlocking `vcgen`, `grind`, `simp`, and `omega` directly.
* **Untrusted AI, Read-Only Spec Trust Boundary:**
  * Intrinsic `requires`/`ensures` on `def` are ideal for standalone Lean users, helper functions inside `Impl.lean`, and executable specs.
  * For AI synthesis tasks, keep the trusted specification in a **read-only `Spec.lean`** (executable `foo_spec` and/or `foo_pre` + `foo_post` + theorem signature) and require the AI to write `Impl.lean` + `Proof.lean` against it. This prevents the AI from weakening a contract while editing `Impl.lean`.
* **Strictly Type-Checked Python Subset (Not "All of Python"):**
  * Reject untyped/dynamic Python up front instead of boxing values into a dynamic `PyAny` union or modeling a heap.
  * Wrap existing type checkers (`pyright` or `mypy --strict`) as Stage 1, followed by a small, conservative, auditable AST checker as Stage 2.

---

## 3. Standalone Lean 4 Layer (`SpecCore` + `PyCompat`)

### 3.1 `SpecCore` — Usable on Its Own Without Python
Native Lean users get all three specification styles—**executable naive Lean functions (for refinement)**, **decidable contracts (with automatic `Plausible` PBT)**, and **non-executable mathematical specs (`Prop`, unbounded `∀`/`∃`, arbitrary `inductive` predicates, Mathlib)**—using ordinary Lean 4 syntax (`do`, `requires`/`ensures`, `vcgen`, `grind`).

Instead of inventing new control-flow syntax, `SpecCore` provides a **curated, high-leverage spec vocabulary** where every predicate delivers three things at once:
1. Clean, off-by-one-resistant specs (with 1-to-1 Python counterparts in `pyspec`).
2. Pre-tuned `@[grind]` / `@[simp]` / `@[spec]` lemmas so `vcgen ... with try finish` discharges goals automatically.
3. `Decidable` instances (where finite) so `Plausible` automatically fuzz-tests specs and refinements before proof search.

| Category | Core Lean Predicates / Helpers | Why It Pays Off |
|---|---|---|
| **Ordering & Slices** | `Sorted a`, `SortedRange a lo hi`, `StrictlySorted a`, `Partitioned a lo mid hi` | Eliminates off-by-one errors in search, sort, and partition specs. |
| **Multisets & Sets** | `Perm a b` (`a.toList.Perm b.toList`), `BagEq`, `AllUnique` (`Nodup`), `SameElems` | One-line permutation/dedup specs with `grind` lemmas for `swap`/`push`. |
| **Framing (Mutation)** | `EqOutside a b lo hi` (arrays agree outside `[lo, hi)`), `SameSize a b` | Essential for verifying in-place `Array` loops and helper functions cleanly. |
| **Aggregations & Extrema** | `SumRange a lo hi`, `MinRange`, `MaxRange`, `CountP p a lo hi` | Concise, induction-friendly specs for prefix sums, sliding windows, and DP. |
| **Search & Witnesses** | `ExistsInRange a lo hi p`, `ForallInRange a lo hi p`, `FirstIndexOf` | Bridges bounded `all(...)`/`any(...)` directly to `Decidable` Lean predicates. |
| **Refinement & FFI Glue** | `Refines pre impl spec`, `@[spec]` bounds lemmas for `UInt8`–`UInt64`/`USize` <-> `Int`, `@[export]` helpers | Clean workflow from slow Lean spec -> fast native Lean impl -> C library. |

Anything domain-specific beyond these (graph reachability, valid BSTs, protocol invariants) stays ordinary Lean `inductive` / `def` rather than bloating `SpecCore`.

### 3.2 Native Lean PBT (`SpecCore.PBT` via `Plausible`)
* Automatically tests any `Decidable` contract or executable refinement (`∀ x, pre x → impl x = spec x`) using `Plausible` before spending time on proofs.
* Supports **spec-sanity / weakness checks** (sampling mutated/wrong outputs against `foo_post`) to catch underspecified contracts early.
* Non-executable `Prop` clauses (unbounded `∀`/`∃`, arbitrary `inductive` predicates) are cleanly separated from `Decidable` clauses so partial PBT still runs on mixed specs.

### 3.3 `PyCompat` — Thin Python Compatibility Shim
Imported *only* by files emitted by `py2lean` (never required for native Lean usage):
* `PyError` inductive type (`IndexError`, `ZeroDivisionError`, `ValueError`, `KeyError`).
* `pyDiv` / `pyMod`: Python-faithful **floored** division and modulo (`Int.fdiv`, `Int.fmod`) with explicit zero-divisor checks (`ZeroDivisionError`).
* `pyGet` / `pySet` / `pySlice`: Python list indexing on `Array T` supporting negative indices (`xs[-1]`) and `IndexError` bounds checks.
* `@[spec]` lemmas on every `PyCompat` primitive so `vcgen` dissolves error/bounds checks automatically.

---

## 4. Python Specification Language (`pyspec`) & Front End

### 4.1 Two Composable Authoring Modes
Domain experts can mix both modes in the same `.py` file:
1. **Executable Specification (Refinement Mode):** Write the simplest, clearest, possibly slow Python implementation. Transpiles to `def foo_spec ...` in `Spec.lean`; proof obligation is `∀ x, Pre x → foo_impl x = foo_spec x` (conditional refinement when fast implementations use fixed-width integers).
2. **Contract-Only Specification (Synthesis Mode):** Leave the body empty (`...`) and specify behavior via `@requires` / `@ensures` decorators plus docstrings/comments (preserved as Lean doc comments to guide the AI informally). Transpiles to `foo_pre`, `foo_post`, and `theorem foo_correct`.
   * *Modularity:* When an executable function calls a contract-only function, the caller depends only on the callee's abstract contract theorem (`foo_correct`).

### 4.2 Layered Python Spec DSL (`pyspec.logic` + `pyspec.predicates`)
100% compatible with `pyright` / `mypy --strict`, mirroring `SpecCore` 1-to-1:

1. **1-to-1 `SpecCore` Predicates (`pyspec.predicates`):**
   * Python implementations of `sorted_list`, `sorted_range`, `strictly_sorted`, `partitioned`, `perm`, `all_unique`, `same_elems`, `eq_outside`, `sum_range`, `min_range`, `max_range`, `count_p`, `Multiset`, `MathSet`, `Seq`.
   * All finite predicates are **directly executable in Python** (returning `bool` for Hypothesis PBT) and transpile 1-to-1 to their `SpecCore` Lean definitions.
2. **Standard Executable Boolean Specs (`bool`):**
   * Standard Python expressions, comparisons, arithmetic, and bounded `all(...)` / `any(...)` generator expressions (transpiled to `ForallInRange` / `ExistsInRange` or bounded `∀` / `∃` in Lean).
3. **Unbounded Quantifiers & Logical Connectives (`Prop`):**
   * Define `Prop` and `PropLike = bool | Prop`.
   * Type-parameterized `forall`, `exists`, `implies`, `iff` (overloaded for 1–5 bound variables so `pyright`/`mypy` infer lambda parameter types automatically):
     ```python
     from pyspec.logic import Prop, forall, exists, implies, iff

     @ensures(lambda xs, res:
         forall(int, lambda v:
             iff(exists(int, lambda i: 0 <= i < len(res) and res[i] == v),
                 exists(int, lambda j: 0 <= j < len(xs) and xs[j] == v))
         )
     )
     def dedup(xs: list[int]) -> list[int]: ...
     ```
   * Transpiles 1-to-1 to Lean `∀ (v : Int), (∃ i : Int, ...) ↔ (∃ j : Int, ...)`.
4. **Pure Ghost Functions (`@spec`):**
   * Marks pure mathematical helper functions usable only in specs/contracts (never compiled into runtime production code). Transpiles to Lean `def`s.
5. **Inductive Predicates (Two Tiers):**
   * **Tier A — Horn-clause inductive predicates in Python (`@inductive` / `@rule`):**
     ```python
     @inductive
     def reachable(g: Graph, u: int, v: int) -> Prop:
         @rule
         def refl(g: Graph, u: int) -> Prop:
             return reachable(g, u, u)

         @rule
         def step(g: Graph, u: int, w: int, v: int) -> Prop:
             return implies(has_edge(g, u, w) & reachable(g, w, v), reachable(g, u, v))
     ```
     Stage 2 checks strict positivity; `py2lean` emits a standard Lean `inductive ... : ... → Prop`.
   * **Tier B — Lean Escape Hatch (`@lean_spec`):** For complex dependent inductive predicates or Mathlib definitions, write the predicate in Lean and expose a typed Python stub:
     ```python
     @lean_spec("Mathlib.Data.Nat.Prime.Prime")
     def is_prime(n: int) -> Prop: ...
     ```

### 4.3 Executable vs. Non-Executable Spec Boundary (Unified Across Python & Lean)

| Spec Construct | Python Type | Lean Target | Auto-Tested via PBT (Hypothesis / Plausible)? |
|---|---|---|---|
| Arithmetic, comparisons, bounded `all`/`any`, `SpecCore` finite predicates (`Perm`, `SortedRange`, `Multiset`, etc.) | `bool` | `Bool` / `Decidable` `Prop` | **Yes** |
| Unbounded `forall`/`exists`, `@inductive`, `@lean_spec` | `Prop` | `Prop` | **No** (erased/skipped at runtime; statically verified in Lean) |

Functions may stack multiple `@requires`/`@ensures` clauses. PBT runners execute all executable (`bool` / `Decidable`) clauses and explicitly report any proof-only (`Prop`) clauses that were skipped.

### 4.4 Strict Python Subset & Two-Stage Static Checker
* **Allowed Types:** `int`, `bool`, `str`, `list[T]`, `dict[K, V]`, `tuple[...]`, `Optional[T]`, `@dataclass(frozen=True)`.
* **Allowed Control Flow:** `if`/`elif`/`else`, `for i in range(...)`, `for x in xs`, `while` (with optional `@invariant`/`@variant` hints), `return`, `raise`.
* **Stage 1:** Run `pyright` or `mypy --strict` to resolve types and reject untyped/ill-typed code.
* **Stage 2 (Small, Conservative AST Checker):**
  * **No-Aliasing / Single Ownership (Critical Soundness Rule):** Assigning a mutable `list`/`dict` (`b = a`) either moves ownership (invalidating subsequent use of `a`) or requires `.copy()`. Passing the same mutable container twice to a mutating call (`f(a, a)`) is rejected. This makes mapping `list[T]` -> value-typed Lean `Array T` sound without a heap model.
  * **Soundness Lockdown:** Bans `Any`, `cast()`, `eval`/`exec`, `setattr`/`getattr`, mutable globals, dynamic monkey-patching, and `int`/`bool` conflation (`1 == True`).
  * **Positivity Check:** Ensures `@inductive` rules are strictly positive.
  * **Effect Inference:** Pure non-failing functions transpile to plain Lean `A → B`; fallible functions wrap return types in `Except PyError α`.

---

## 5. Property-Based Testing (PBT) Strategy

### 5.1 Python PBT (`pyspec.pbt` via `Hypothesis`)
Whenever a Python spec uses executable specs/contracts (or for the executable clauses of a mixed spec), `pyspec.pbt` automatically generates Hypothesis strategies from type annotations (with optional `@strategy(...)` overrides for tight preconditions) and runs **three checks**:

1. **Pre-Verification Naive Spec Check:** If a function has an executable naive Python body and executable `@requires`/`@ensures` contracts, Hypothesis filters inputs via `@requires` (`assume`), runs the naive Python body, and asserts `@ensures`. Catches spec bugs before invoking Lean or AI compute.
2. **Transpiler Differential Check:** Fuzzes CPython execution against Lean `#eval` / compiled spec execution across edge cases (negative divisors, negative indices, empty lists, zero division, boundary slices) to guarantee `py2lean` semantic fidelity.
3. **Post-Compilation Linked Binary Check:** Runs the exact same Hypothesis suite directly against the compiled & linked `.so`/`.dylib` via the generated Python wrapper:
   * Asserts every executable `@ensures` clause holds on the compiled binary's output (catches weak contracts, FFI marshaling bugs, integer truncation, or memory issues).
   * When a naive Python implementation exists, differentially compares `compiled_lean_fn(*args)` against `naive_py_fn(*args)` for identical outputs and matching exception types.

### 5.2 Lean PBT (`SpecCore.PBT` via `Plausible`)
* Available standalone for pure Lean users (and inside the AI loop before proof search) to test `Decidable` contracts, executable Lean-to-Lean refinements, and spec-uniqueness checks directly in Lean.

---

## 6. Verifier Gate (Anti-Cheating Checks for AI Agents)

Every AI-synthesized implementation (`Impl.lean` + `Proof.lean`) must pass all checks before acceptance:
1. **Spec Integrity:** `Spec.lean` is untouched (read-only hash check).
2. **Compilation:** `lake build` succeeds with zero errors.
3. **Axiom & Multi-Kernel Audit:** `#print axioms foo_correct` reports *only* standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)—zero `sorryAx` or custom axioms—and passes `lake check` / `lake comparator` independent verification.
4. **PBT Validation:** Passes Lean `Plausible` checks (for pure Lean specs) and post-compilation Python `Hypothesis` PBT + user unit tests against the compiled `.so`/`.dylib` (for Python-sourced specs).
5. **Performance Check:** Microbenchmark confirms compiled Lean outperforms the naive baseline and flags unintended refcount-greater-than-1 `Array` copies.

---

## 7. Proposed Repository Structure

```text
antigravity/
├── lean/
│   ├── lakefile.toml
│   ├── lean-toolchain               # Pinned Lean 4.35+ release
│   ├── SpecCore/                    # Standalone Lean 4 core (ZERO Pythonisms)
│   │   ├── Order.lean               # Sorted, SortedRange, StrictlySorted, Partitioned + grind/Decidable
│   │   ├── Bag.lean                 # Perm, BagEq, AllUnique, SameElems + grind/Decidable
│   │   ├── Frame.lean               # EqOutside, SameSize + grind/Decidable
│   │   ├── Aggregate.lean           # SumRange, MinRange, MaxRange, CountP + grind/Decidable
│   │   ├── Search.lean              # ExistsInRange, ForallInRange, FirstIndexOf
│   │   ├── Refine.lean              # Refines helpers, UInt64/USize <-> Int @[spec] lemmas
│   │   └── PBT.lean                 # Plausible test & spec-weakness check helpers
│   ├── PyCompat/                    # Thin Python semantic shim (imported only by py2lean output)
│   │   ├── Error.lean               # PyError inductive type
│   │   ├── Ops.lean                 # pyDiv, pyMod, pyGet, pySet, pySlice
│   │   └── Specs.lean               # @[spec] lemmas dissolving PyCompat under vcgen
│   ├── Benchmarks/                  # Phase 1 standalone Lean + hand-translated Python benchmarks
│   └── FFI/                         # C runtime shim & @[export] wrappers (Phase 4)
├── python/
│   ├── pyspec/
│   │   ├── predicates.py            # 1-to-1 executable Python mirror of SpecCore predicates
│   │   ├── logic.py                 # Prop, forall, exists, implies, iff, Multiset, MathSet, Seq
│   │   ├── decorators.py            # @requires, @ensures, @spec, @inductive, @rule, @lean_spec, @strategy
│   │   ├── checker.py               # Stage 1 (pyright/mypy) + Stage 2 AST no-aliasing/soundness/positivity
│   │   ├── transpiler.py            # Deterministic AST -> Lean 4 generator (py2lean)
│   │   ├── pbt.py                   # Hypothesis PBT runner (naive spec, differential, compiled binary)
│   │   └── ffi_gen.py               # Generates Lean @[export], C shim, and Python ctypes/cffi wrapper
│   └── tests/
│       ├── test_checker.py          # Stage 2 aliasing, soundness & positivity rejection tests
│       ├── test_pbt.py              # PBT checks on naive Python specs & compiled binaries
│       └── test_differential.py     # Hypothesis differential fuzzing: CPython vs. Lean #eval
└── agent/                           # Phase 3 automated Lean synthesis & verification harness
```

---

## 8. Phased Implementation Plan

### Phase 1: Ultra-Thin Lean Core (`SpecCore` + `PyCompat`)
* **Deliverables:**
  * Initialize Lake project pinned to Lean 4.35+ with `Plausible` dependency, `experimental.vcgen`, and `experimental.intrinsic`.
  * Build standalone `SpecCore` modules (`Order`, `Bag`, `Frame`, `Aggregate`, `Search`, `Refine`, `PBT`) with `Decidable` instances and `@[grind]`/`@[spec]` lemmas.
  * Build thin `PyCompat` (`Error`, `Ops`, `Specs`) with Python-faithful `pyDiv`, `pyMod`, `pyGet`, `pySet`, `pySlice`.
  * Implement and prove 6 representative benchmarks covering pure Lean usage and Python-style specs:
    1. `isqrt` (non-executable/decidable contract -> binary search impl in `do` + `vcgen`).
    2. `binary_search` (naive linear scan Lean/Py spec -> $O(\log n)$ binary search refinement).
    3. `sort` (contract using `Sorted` + `Perm` -> fast in-place `Array` sort using `EqOutside`).
    4. `prefix_sums` / sliding-window max (naive nested loops -> $O(n)$ scan using `SumRange`/`MaxRange`).
    5. Safe floored division & negative-indexing array transform (tests `PyCompat` + `UInt64` conditional refinement).
    6. Graph reachability (non-executable `inductive` predicate -> BFS/DFS impl).
* **Exit Gate:** All 6 benchmarks compile, pass `Plausible` PBT on decidable clauses, pass `#print axioms` + `lake comparator` with zero `sorry`, and `SpecCore` feels natural for pure Lean users with zero `PyCompat` imports.

### Phase 2: Strict Python Front End, `pyspec` Counterpart & Hypothesis PBT
* **Deliverables:**
  * Implement `pyspec.predicates` (1-to-1 mirror of `SpecCore`), `pyspec.logic` (`Prop`, typed `forall`/`exists`/`implies`/`iff`, `Multiset`, `MathSet`), and `pyspec.decorators`.
  * Implement `pyspec.pbt` using `Hypothesis` to automatically test naive Python specs against executable `bool` contracts (reporting any proof-only `Prop` clauses).
  * Build two-stage checker (`pyright`/`mypy --strict` + Stage 2 AST no-aliasing, soundness, and positivity validation).
  * Build deterministic `py2lean` transpiler targeting `SpecCore + PyCompat` (preserving docstrings, translating `all`/`any`, `forall`/`exists`, `@inductive`, `@lean_spec`).
  * Build Hypothesis differential test suite (`test_differential.py`) comparing CPython against Lean `#eval`.
* **Exit Gate:** 100% pass rate on checker rejection and differential tests; all Phase 1 benchmarks auto-generate from `.py` files, pass Python PBT on executable clauses, and re-prove against Phase 1 Lean implementations.

### Phase 2.5: Self-Hosted & Verified `TranspilerCore` (`PyIR → LeanIR`)
* **Deliverables:**
  * Extend `pyspec` (`checker.py` + `transpiler.py`) with Algebraic Data Types (tagged unions `TypeAlias = VariantA | VariantB` of `@dataclass(frozen=True)` variants -> Lean `inductive`) and exhaustive `match` / pattern matching -> Lean `match`.
  * Refactor `py2lean` cleanly into:
    1. Thin untrusted CPython AST adapter (`ast_lower.py`: `ast.Module -> PyIR`).
    2. **Self-hosted verified core (`transpiler_core.py`: `PyIR -> LeanIR`)** written 100% inside the strict `pyspec` subset (passing `ty` + Stage 2 checker and self-transpiling to `lean/GeneratedSpecs/TranspilerCore.lean`).
    3. Thin mechanical pretty-printer (`lean_printer.py`: `LeanIR -> str`).
  * Add Lean proofs (`lean/Benchmarks/TranspilerProof.lean`) verifying formal compiler properties directly on the auto-transpiled `GeneratedSpecs.TranspilerCore`:
    * `SpecCore`/`PyCompat` import-boundary soundness (pure `PyIR` never sets `imports_pycompat`).
    * Floored-division/modulo lowering soundness (`//` -> `pyDiv`, `%` -> `pyMod`).
    * Big-step semantic preservation (`evalLeanIR (transpileExpr e) = evalPyIR e` for pure and fallible `PyIR` expressions, including exact left-to-right `PyError` short-circuiting).
    * Bootstrap differential test: CPython `transpiler_core` vs. Lean `#eval GeneratedSpecs.TranspilerCore` produce identical `LeanIR`.
* **Exit Gate:** `transpiler_core.py` passes `checker.py` (`ty` + Stage 2), self-transpiles cleanly to `lean/GeneratedSpecs/TranspilerCore.lean`, all compiler soundness & semantic preservation theorems pass `lean_verify` + `./scripts/verify_lean.sh` with standard axioms only, and all 6 Phase 1/2 benchmarks + bootstrap test pass 100%.

### Phase 3: AI Optimization & Proof Loop (`agent/`)
* **Deliverables:**
  * Automated agent harness ingesting read-only `Spec.lean`, benchmark harness, and a Lean 4 performance style guide (single-owner `Array` updates, `UInt64`/`USize`, tail recursion, `vcgen ... with try finish`).
  * Automated verifier gate enforcing read-only `Spec.lean`, `lake build`, `#print axioms`, `lake comparator`, `Plausible` PBT, and microbenchmarks.
* **Exit Gate:** Agent autonomously synthesizes and proves optimized Lean 4 implementations on benchmark tasks (from both native Lean and Python-generated specs) with zero human proof edits.

### Phase 4: Native C FFI Export, Python Drop-In & Binary PBT (`ffi_gen`)
* **Deliverables:**
  * Auto-generator for `@[export]` Lean wrappers, minimal C runtime-init/marshaling shim (unboxed primitives, `Int`, `String`, `Array`), and typed Python `ctypes`/`cffi` wrapper matching `spec.py`.
  * Hook `pyspec.pbt` directly onto the compiled & linked `.so`/`.dylib` to verify executable `@ensures` contracts and run differential Hypothesis fuzzing against the naive Python spec (when present).
* **Exit Gate:** Original Python test suite + Hypothesis binary PBT pass transparently against the compiled shared library with verified correctness and measured speedup.

---

## 9. Immediate Next Step (Start Here)

Begin with **Phase 1**:
1. Check the installed Lean 4 / `lake` version in this environment (verify Lean 4.35+ support for `vcgen`, `experimental.intrinsic`, `grind`, and `Plausible`) and initialize `lean/`.
2. Implement the minimal `SpecCore` foundation (`Order.lean`, `Bag.lean`, `Frame.lean`, `Refine.lean`, `PBT.lean`) and `PyCompat` (`Error.lean`, `Ops.lean`, `Specs.lean`).
3. Implement and fully verify the first two benchmarks:
   * `isqrt` (standalone pure Lean `SpecCore` contract -> `do` + `vcgen` binary search + `Plausible` check).
   * `linear_vs_binary_search` (naive executable spec -> fast refinement proof), verified via `#print axioms` and `lake comparator`.