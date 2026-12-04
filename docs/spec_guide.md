# verleank Spec Writing Guide

A practical reference for writing clean, auditable specifications in Python (`spec/spec.py`) or Lean (`lean/Spec.lean`).

For a project with an older `pyverean.toml` manifest, run `verleank sync` to write `verleank.toml`, refresh the generated scaffolding, and save the current lock state under `.verleank/`.

---

## 1. The Three Explicit Roles

Every public function in `spec/spec.py` declares its role with one decorator (zero guessing):

| Decorator | Meaning | Verified in `Challenge.lean`? | Used in PBT? |
|---|---|---|---|
| **`@target`** | Main entrypoint(s) to implement, verify, and optionally export via `verleank ffi`. Can have a `...` stub or an executable body. | **Yes** (ground truth) | Yes (body acts as oracle if recursively executable) |
| **`@spec`** | Pure mathematical helper/predicate used inside `@requires`/`@ensures` (e.g., `valid_cnf`, `eval_cnf`). | No (part of spec definitions) | Executed if `-> bool` |
| **`@oracle(for_="...")`** | Optional executable PBT oracle for a `@target` (e.g., `brute_force_sat`). | **No** (never weakens or replaces `@target`'s contract) | Yes (Step 0 check + Lean `Plausible` + FFI differential PBT) |

Optional `@target` arguments: `@target(ffi=False)` or `@target(pbt_relation="contract_and_status")`.

---

## 2. Picking Your Spec Style

| Problem Shape | Recommended Pattern | Example |
|---|---|---|
| **Simple deterministic naive algorithm** | `@target` with executable body (recursively no `...` stubs). Its own body automatically serves as the Step 0, `Plausible`, and FFI oracle. | `prefix_sums`, `max_window_sum` |
| **Easy-to-check output property** | `@target` with `...` stub + executable `bool` `@ensures`. Add `@oracle` if you want Step 0 spec sanity-checking and FFI speedup baselines. | `isqrt`, `sort` |
| **Search / non-deterministic / unbounded property** | `@target` with `...` stub + `Prop` `@ensures` (`forall`/`exists`/`@inductive`) + `@oracle(for_=...)` for small-domain PBT. | `sat_solver`, `graph_reachability` |
| **Mixed spec (both executable targets & stubs)** | Decorate each entrypoint with `@target`; attach `@oracle` to any stub target where you want differential PBT. | Preprocessor + solver |

---

## 3. `bool` vs. `Prop` Cheat Sheet

A contract is **`bool`** (fully executable by Hypothesis and `Plausible`) unless it uses one of **three explicit `Prop` constructs**:

1. **`forall(T, ...)` / `exists(T, ...)`** *(unbounded quantifiers)*
2. **`@inductive`** *(inductive relations like graph reachability)*
3. **`@lean_spec(...) -> Prop`**

**Rule of thumb:**
- Over a **finite range `[lo, hi)`**, use `forall_in_range(lo, hi, ...)` or `exists_in_range(lo, hi, ...)` (or `sorted_list`, `perm`, `all_unique`, `sum_range`, `count_p`) so your contract stays executable **`bool`**!
- Over an **unbounded domain** (like all assignments in SAT `Unsat`), use `forall(...)` and annotate your `@spec` helper `-> PropLike`. `ty` catches `Prop`/`bool` mismatches as you type, and `verleank sync` prints the exact line that caused `contract: prop`.

---

## 4. Strict Python Subset (`pyspec`) Rules

1. **Explicit types everywhere** — every parameter and return type must be annotated (`ty` Stage 1 runs with strict soundness rules; `# type: ignore` / `# ty: ignore` are banned).
2. **Prefer explicit frozen ADTs over `None` overloading** — use `@dataclass(frozen=True)` + `TypeAlias = A | B` + exhaustive `match`/`case`.
3. **Single ownership on mutable containers (`list`)** — no aliasing; call `.copy()` before storing or passing a mutated list.
4. **No `int`/`bool` conflation** — write `if x != 0:` instead of `if x:`, never `b + 1` or `xs[b]`.
5. **No dynamic escape hatches** — `Any`, `cast`, `eval`, `exec`, `getattr`/`setattr`, mutable globals, `*args`/`**kwargs` are rejected.
6. **Termination without `partial`** — add `variant(expr)` on recursive functions and `while` loops so Lean generates total `termination_by` / `decreasing` proofs.
7. **Python `//`, `%`, negative indices & slicing** are supported and automatically lower to `PyCompat` (pure functions that avoid them stay 100% `PyCompat`-free).

---

## 5. Idiomatic `Spec.lean` Style (For Lean-Origin or Agent Review)

- **Default in `Spec.lean`:** Pure functional / declarative Lean (`Array.any`, `Array.all`, structural recursion, `match`, clean `Prop`s). Avoid `Id.run do` + `let mut` imperative loops in `Spec.lean`.
- **Exception:** Straight-line monadic `do` (`←` on `Option`/`Except`, without `let mut` loops) is fine for sequential fallible specs.
- **In `Impl.lean`:** Fast imperative `do`-notation (`let mut`, single-owner Perceus in-place `Array`, `while ... decreasing`) verified via `Std.WP` + `vcgen`.
- **Biconditional equivalence (`↔`):** For Python-origin projects, `SpecEquiv.lean` must prove two-way `Spec ↔ GeneratedSpec` so you can safely audit clean `Spec.lean` directly.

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
