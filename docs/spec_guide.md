# verleank Spec Writing Guide

A practical reference for writing clean, auditable specifications in Python (`spec/spec.py`) or Lean (`lean/Spec.lean`).
For the complete, exact grammar and 1-to-1 Lean 4 translation rules of the Python subset, see [`docs/pyspec_subset.md`](pyspec_subset.md).

---

## 1. The Three Explicit Roles

Every public function in `spec/spec.py` declares its role with one decorator (zero guessing):

| Decorator | Meaning | Verified in `Challenge.lean`? | Used in PBT? |
|---|---|---|---|
| **`@target`** | Main entrypoint(s) to implement in Lean (`impl="lean"`, default) or verify directly from Python (`impl="python"`), and optionally export via `verleank ffi`. | **Yes** (ground truth) | Yes (body acts as oracle if recursively executable) |
| **`@spec`** | Pure mathematical helper/predicate used inside `@requires`/`@ensures` (e.g., `valid_cnf`, `eval_cnf`). | No (part of spec definitions) | Executed if `-> bool` |
| **`@oracle(for_="...")`** | Optional **Python-only** executable PBT/benchmark oracle for a `@target` (e.g., `brute_force_sat`). Arbitrary Python (`set`, `dict`, `.append`, `//`, `%`, stdlib) is allowed; never transpiled to Lean and cannot be called by `@target`/`@spec`/contracts. | **No** (Python-only; outside Lean TCB) | Yes (Step 0 Hypothesis PBT + FFI differential PBT + `--bench`) |
| **`@lean_spec`** *(on `@target`)* | Marks a `@target` whose full ground-truth spec is extended/strengthened in `lean/Spec.lean` (requires `idiomatic_spec = true`). | **Yes** (`Spec` proves one-way strengthening of `GeneratedSpec`) | Python `bool` clauses / oracles still run |

Optional `@target` arguments: `@target(impl="python")`, `@target(ffi=False)`, `@target(pbt_relation="contract_and_status")`.

---

## 2. Picking Your Spec Style

| Problem Shape | Recommended Pattern | Example |
|---|---|---|
| **Simple deterministic naive algorithm** | `@target` with executable body (recursively no `...` stubs). Its own body automatically serves as the Step 0, `Plausible`, and FFI oracle. | `prefix_sums`, `max_window_sum` |
| **Easy-to-check output property** | `@target` with `...` stub + executable `bool` `@ensures`. Add `@oracle` if you want Step 0 spec sanity-checking and FFI speedup baselines. | `isqrt`, `sort` |
| **Verify a Python implementation directly** | `@target(impl="python")` with executable body + `@requires`/`@ensures` (or `@lean_spec` to write the contract purely in `lean/Spec.lean`). Skips `Impl.lean` and can still export to a native `.so` via `verleank ffi`. | Verified Python algorithm |
| **Hybrid Python executable + Lean `Prop` spec** | `@target` + `@lean_spec` with executable `bool` `@requires`/`@ensures` (or none) in Python and full Lean `Prop` contract in `lean/Spec.lean`. `SpecEquiv` proves `GeneratedSpec.pre → Spec.pre` and `Spec.post → GeneratedSpec.post`. | Rich `Prop` + Python PBT |
| **Search / non-deterministic / unbounded property** | `@target` with `...` stub + `Prop` `@ensures` (`forall`/`exists`/`@inductive`) + Python-only `@oracle(for_=...)` for small-domain PBT & benchmarks. | `sat_solver`, `graph_reachability` |
| **Mixed spec (both executable targets & stubs)** | Decorate each entrypoint with `@target`; attach `@oracle` to any stub target where you want differential PBT. | Preprocessor + solver |

---

## 3. `bool` vs. `Prop` Cheat Sheet

A contract is **`bool`** (fully executable by Hypothesis and `Plausible`) unless it uses one of **two explicit `Prop` constructs** in Python (or is extended via bare **`@lean_spec`** in `lean/Spec.lean`):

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
- **Runtime FFI preconditions:** Every decidable `@requires` / `Spec.<fn>_pre` precondition is automatically checked at runtime in `lean/FFIExports.lean` (raising Python `ValueError` on violation), backed by a kernel-checked `theorem export_<fn>_sound` audited by `verleank audit`.
- **Biconditional (`↔`) vs. `@lean_spec` strengthening (`→`):** `lean/Spec.lean` is always reported in the `verleank audit` TCB Footprint. Standard targets require two-way `Spec ↔ GeneratedSpec` in `SpecEquiv.lean`; `@lean_spec` targets require one-way Hoare-consequence strengthening (`GeneratedSpec.pre → Spec.pre`, `Spec.post → GeneratedSpec.post`).

---

## 6. Typical 5-Step Workflow

```bash
verleank init my_project --from python   # or --from lean (add --transpiler native for compiled Lean transpiler)
# Edit spec/spec.py (or lean/Spec.lean)
verleank sync my_project                 # Checks spec, locks GeneratedSpec + Challenge, builds prompt
verleank pbt my_project                  # Step 0 PBT (Python + Lean)
verleank prompt my_project --copy        # Paste into your agent to write Spec/SpecEquiv/Impl/Proof
verleank ffi my_project --bench          # Build native .so + Python drop-in + binary PBT
verleank audit my_project                # Zero-trust kernel replay, comparator, locks & TCB report
```

Pass `--transpiler native` to `init`, `sync`, or `audit` (or set `transpiler = "native"` in `verleank.toml`) to run the compiled Lean `TranspilerCore` `.so` binary instead of the Python lowering pass.
