# verleank Spec Writing Guide

A practical reference for writing clean, auditable specifications in Python (`spec/spec.py`) or Lean (`lean/Spec.lean`).
For the complete, exact grammar and 1-to-1 Lean 4 translation rules of the Python subset, see [`docs/pyspec_subset.md`](pyspec_subset.md).

---

## 1. The Three Explicit Roles

Every public function in `spec/spec.py` declares its role with one decorator (zero guessing):

| Decorator | Meaning | Verified in `Challenge.lean`? | Used in PBT? |
|---|---|---|---|
| **`@target`** | Main entrypoint(s) to implement in Lean (`impl="lean"`, default) or verify directly from Python (`impl="python"`), and optionally export via `verleank ffi`. | **Yes** (ground truth) | Yes (see `@oracle`) |
| **`@spec`** | Pure mathematical helper/predicate used inside `@requires`/`@ensures` (e.g., `valid_cnf`, `eval_cnf`). | No (part of spec definitions) | Executed if `-> bool` |
| **`@oracle(for_="...")`** | Optional **Python-only** executable PBT/benchmark oracle for a `@target` (e.g., `brute_force_sat`). Arbitrary Python (`set`, `dict`, `.append`, `//`, `%`, stdlib) is allowed; never transpiled to Lean and cannot be called by `@target`/`@spec`/contracts. | **No** (Python-only; outside Lean TCB) | Yes (Step 0 Hypothesis PBT + FFI differential PBT + `--bench`) |

Optional `@target` arguments: `@target(impl="python")`, `@target(ffi=False)`, `@target(pbt_relation="contract_and_status")`.

---

## 2. Picking Your Spec Style (`--spec` × `--impl` × `--spec-mode`)

| Problem Shape | Recommended Pattern | Example |
|---|---|---|
| **The simple algorithm is the specification** | `@target` with `...` stub, the simple algorithm as a `@spec` function, and `@ensures(lambda xs, res: res == slow(xs))`: the fast version must return the same value. Good if the slow version is easier to read than conditions. Short form: put the algorithm into the `@target` body and leave out `@ensures`. | `kadane`, `max_window_sum` (short form) |
| **Easy-to-check output property** | `--spec python --impl lean` (or `--impl rust`) with `...` stub + executable `bool` `@ensures`. Add `@oracle` if you want Step 0 spec sanity-checking and FFI speedup baselines. | `isqrt`, `sort`, `numpy_verified` |
| **Verify a Python implementation directly** | `--spec python --impl python` (executable `@target` + `@requires`/`@ensures`) or `--spec lean --impl python` (executable `@target` in `spec/spec.py` + locked `lean/Spec.lean`). Skips `Impl.lean` and can still export to a native `.so` via `verleank ffi`. | Verified Python algorithm |
| **Extend a Python or Rust spec in Lean** | **`--spec-mode extend`**: user owns & locks **both** `spec/spec.py` (or `rust/src/spec.rs`) AND `lean/Spec.lean`. `Challenge.lean` directly imports `Spec`, `SpecEquiv.lean` proves only one-way implication (`Gen.pre → Spec.pre`, `Spec.post → Gen.post`), and `Spec.lean` may add extra Lean-only `Spec.<extra>_post` targets and standalone `Spec.<name>_prop : Prop` obligations. | Rich Lean `Prop` + Python/Rust PBT |
| **Pure Lean ground-truth spec** | `--spec lean --impl lean` or `--spec lean --impl rust` (locked `lean/Spec.lean`, optional `Spec.<name>_prop : Prop`, optional `--lock-impl`). | `rust_isqrt` |
| **Search / non-deterministic / unbounded property** | `@target` with `...` stub + `Prop` `@ensures` (`forall`/`exists`/`@inductive`) + Python-only `@oracle(for_=...)` for small-domain PBT & benchmarks. | `sat_solver`, `graph_reachability` |

**Don't combine a body with `@ensures`** (except with `--impl python`, where the body is the implementation). The theorem
would only be about `@ensures`, although the body looks like part of what is proved. Write `...` and give the slow version
its own name: `@spec` if `@ensures` compares the result with it, or `@oracle` if it should only be used for testing.
`verleank sync` prints a warning if you forget this.

---

## 3. `bool` vs. `Prop` Cheat Sheet

A contract is **`bool`** (fully executable by Hypothesis and `Plausible`) unless it uses one of **two explicit `Prop` constructs** in Python (or is extended in locked `lean/Spec.lean` under `--spec-mode extend` / `--spec lean`):

1. **`forall(T, ...)` / `exists(T, ...)`** *(unbounded quantifiers)*
2. **`@inductive`** *(inductive relations like graph reachability)*

**Rule of thumb:**
- Over a **finite range `[lo, hi)`**, use `forall_in_range(lo, hi, ...)` or `exists_in_range(lo, hi, ...)` (or `sorted_list`, `perm`, `all_unique`, `sum_range`, `count_p`) so your contract stays executable **`bool`**!
- Over an **unbounded domain** (like all assignments in SAT `Unsat`), use `forall(...)` and annotate your `@spec` helper `-> PropLike`. `ty` catches `Prop`/`bool` mismatches as you type, and `verleank sync` prints the exact line that caused `contract: prop`.

---

## 4. Strict Python Subset (`pyspec`) Rules

See [`docs/pyspec_subset.md`](pyspec_subset.md) for the exact grammar, allowed types, static bounds-guard forms, and error codes. Summary:

1. **Explicit types everywhere** — every parameter and return type must be annotated (`ty` Stage 1 runs with strict soundness rules; `# type: ignore` / `# ty: ignore` are banned). Allowed types: `int`, `bool`, `str`, `None`, `list[T]`, `tuple[...]`, `Optional[T]` / `T | None`, `@dataclass(frozen=True)`, frozen-dataclass `TypeAlias` sums, `Prop`/`PropLike` (no `dict`, `set`, `float`, `Any`).
2. **Prefer explicit frozen ADTs over `None` overloading** — use `@dataclass(frozen=True)` + `TypeAlias = A | B` + exhaustive `match`/`case`.
3. **Pure immutable containers (`list`)** — all in-place container mutation (`.append`, `.extend`, `.pop`, `.insert`, `.remove`, `.clear`, `.reverse`, `.sort`, `xs[i] = v`, container `+=`) is banned. Build lists cleanly with pure list comprehensions (`[expr for x in xs if cond]`, `[expr for i in range(len(xs))]`) and pure concatenation (`xs + [v]`).
4. **No `int`/`bool` conflation** — write `if x != 0:` instead of `if x:`, never `b + 1` or `xs[b]`.
5. **No dynamic escape hatches** — `Any`, `cast`, `eval`, `exec`, `getattr`/`setattr`, mutable globals, `*args`/`**kwargs` are rejected.
6. **Termination without `partial`** — add `variant(expr)` on recursive functions and `while` loops so Lean generates total `termination_by` / `decreasing` proofs.
7. **100% total operations (no throwing ops)** — raw `//`, `%`, `raise`, `try`/`except`, raw slicing `xs[a:b]`, and unguarded `xs[i]` are banned in executable code. Use the 7 total helpers from `pyspec.predicates` (`safe_div`, `safe_mod`, `fdiv`, `fmod`, `get_opt`, `get_or`, `slice_list`) or statically guarded indexing (`if 0 <= i < len(xs):`, `if i < 0 or i >= len(xs): return ...`, `for i in range(len(xs)):`, `[... for i in range(len(xs))]`). All generated Lean code uses pure Lean stdlib (`Int.fdiv`, `Int.fmod`, `Array.extract`, `Option`).
8. **Python-only `@oracle` escape hatch** — `@oracle(for_="...")` functions (and private `_`-prefixed helpers reachable only from them) are exempt from rules 2–7 and never transpiled to Lean, so you can write natural arbitrary Python for PBT oracles and benchmark baselines. Non-oracle code and contracts cannot call an `@oracle`.

---

## 5. Idiomatic `Spec.lean` Style (For Lean-Origin or Agent Review)

- **Default in `Spec.lean`:** Pure functional / declarative Lean (`Array.any`, `Array.all`, structural recursion, `match`, clean `Prop`s). Avoid `Id.run do` + `let mut` imperative loops in `Spec.lean`.
- **Exception:** Straight-line monadic `do` (`←` on `Option`, without `let mut` loops) is fine for sequential optional specs.
- **In `Impl.lean`:** Fast imperative `do`-notation (`let mut`, single-owner Perceus in-place `Array`, `while ... decreasing`) verified via `Std.WP` + `vcgen`.
- **Runtime FFI preconditions:** Every decidable `@requires` / `Spec.<fn>_pre` precondition is the **caller's responsibility** and assumed in the conditional kernel-checked `theorem export_<fn>_sound` audited by `verleank audit` (keeping compiled Lean and Rust kernels free of runtime `@decide` overhead). The generated Python wrapper (`dist/<pkg>_ffi.py`) does not check it by default; set `CHECK_REQUIRES = True` in that module to raise `ValueError` for calls that violate it, for example while debugging. If a function must handle bad input, say so in its postcondition (for example, return `None`) instead.
- **Optional worst-case complexity (`--spec python --impl rust` / `--spec lean --impl rust`):** Declaring `@spec def <target>_time_bound(...) -> int` (or `Spec.<target>_time_bound ... : Nat`) unlocks locked `lean/TimeM.lean` + derived `lean/TimedFuns.lean`, requiring a kernel-verified loop-iteration upper bound `<target>_time_bound` alongside functional correctness.
- **`idiomatic` (`↔`) vs. `extend` (`→`) vs. `direct`:** In `idiomatic` mode (default for `--spec python`), the agent writes `lean/Spec.lean` and proves two-way `Spec ↔` primary spec in `SpecEquiv.lean`. In `extend` mode, **you** own & SHA-256-lock `lean/Spec.lean`, `Challenge.lean` directly imports `Spec`, `SpecEquiv.lean` proves one-way Hoare-consequence implication (`primary.pre → Spec.pre`, `Spec.post → primary.post`, `Spec.time_bound ≤ primary.time_bound`), and you can add extra Lean-only `Spec.<extra>_post` targets and standalone `Spec.<name>_prop : Prop` obligations. In `direct` mode (default for `--spec rust`), proofs target the primary spec directly with no `Spec.lean`.

---

## 6. Typical Workflow

```bash
verleank init my_project --spec python --impl lean             # default; or --impl rust / --impl python
# Or extend with user-locked lean/Spec.lean:
#   verleank init my_project --spec python --impl rust --spec-mode extend
# Or pure Lean spec:
#   verleank init my_project --spec lean --impl lean           # or --impl rust / --impl python
# Edit spec/spec.py (and/or lean/Spec.lean)
verleank hunt my_project --save          # Optional: fuzz an external SUT (`pbt/sut.py`) & save counterexamples
verleank sync my_project                 # Checks spec, locks GeneratedSpec/Spec + Challenge, builds prompt & playground.py
verleank pbt my_project                  # Step 0 PBT (Python + Lean / Rust)
verleank prompt my_project --copy        # Paste into your agent to write Spec/SpecEquiv/Impl/Proof
verleank ffi my_project --bench          # Build native .so + Python drop-in + binary PBT (Lean or Rust PyO3)
verleank bench my_project --asm --check  # Optional: multi-scenario benchmarking, baselines & Rust ASM inspection
verleank audit my_project                # Zero-trust kernel replay, comparator, locks & TCB report
```

Pass `--transpiler native` to `init`, `sync`, or `audit` (or set `transpiler = "native"` in `verleank.toml`) to run the compiled Lean `TranspilerCore` `.so` binary instead of the Python lowering pass.
