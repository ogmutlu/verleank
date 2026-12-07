# `pyspec` Allowed Python Subset Specification

This document is the **exact normative reference** for the Python subset accepted by `verleank`'s trusted front end (`core/python/pyspec/`). Every rule below corresponds 1-to-1 to the implementation in [`checker.py`](../core/python/pyspec/checker.py), [`ast_lower.py`](../core/python/pyspec/ast_lower.py), [`transpiler_core.py`](../core/python/pyspec/transpiler_core.py), and [`lean_printer.py`](../core/python/pyspec/lean_printer.py).

`pyspec` is intentionally a **pure, total, immutable, strictly typed** subset of Python 3.13+:
- **Pure & immutable:** No container mutation anywhere → no aliasing/borrowing bugs between CPython and Lean 4.
- **Total:** No exceptions, no partial division/modulo, no raw slicing, no unguarded indexing → every accepted Python function lowers directly to pure Lean 4 stdlib.
- **Python-only `@oracle` escape hatch:** Reference/brute-force PBT oracles decorated with `@oracle(for_="...")` (and their private `_`-prefixed helpers) are **exempt from Stage 2 and never transpiled to Lean**, so arbitrary Python is allowed in oracles without enlarging the Lean TCB.

---

## 1. Two-Stage Enforcement Pipeline

Every `spec/spec.py` file passes through two mandatory static checks before lowering to Lean:

1. **Stage 1 — Astral `ty` (`run_stage1_typecheck`)**
   - Runs `ty check --error-on-warning` with `analysis.respect-type-ignore-comments=false` (`# type: ignore` and `# ty: ignore` are disabled).
   - Enforces strict soundness rules as errors: `missing-type-argument`, `unsound-assignment`, `unsound-return`, `possibly-unresolved-reference`, `possibly-missing-attribute`, `blanket-ignore-comment`, `truthiness-test-of-none-union`.
   - Allows `...` stub bodies only on contract-only `@target`/`def` declarations and `@inductive` predicates.
2. **Stage 2 — Conservative AST Checker (`core/python/pyspec/checker.py`)**
   - Enforces the exact type, purity, totality, decorator, positivity, and `@oracle` isolation rules documented in Sections 2–10.
   - Rejects any construct outside the subset with a structured diagnostic code (Section 11).

---

## 2. Allowed Top-Level Module Structure

A `pyspec` module may contain **only** the following top-level statements:

| Top-Level Construct | Rules |
|---|---|
| Module docstring | Plain string literal |
| `import mod` / `from mod import name` | `Any` and `cast` are banned (`E_SOUNDNESS`) |
| `@dataclass(frozen=True)` class | Must have `frozen=True`, no base classes, no methods — typed field declarations (`field: T` or `field: T = default`), docstrings, and `pass` only. Allowed field defaults: scalar literal constants or `field(default_factory=list)`. |
| Tagged sum type `Alias: TypeAlias = A \| B` | Right-hand side must be a `\|` (or `Union[...]`) of distinct `@dataclass(frozen=True)` classes defined in the module. Each variant class may belong to **at most one** sum type. |
| Scalar global constant `NAME: T = expr` or `NAME = expr` | Must be immutable scalar (`int`, `bool`, `str`); container globals (`list`, `dict`, `set`) and global reassignments are banned (`E_SOUNDNESS`). |
| Top-level `def f(...) -> R:` | All parameters and return type must be explicitly annotated (except Python-only `@oracle` functions; see Section 10). Positional parameters only: no `*args`, `**kwargs`, keyword-only parameters, parameter defaults, or `async def`. |

Any other top-level statement (`if`, `for`, `while`, `class` without `@dataclass(frozen=True)`, non-trivial assignments, etc.) is rejected (`E_SOUNDNESS`).

---

## 3. Allowed Types & 1-to-1 Lean 4 Translation

| Python Type Annotation | Lean 4 Type | Notes |
|---|---|---|
| `int` | `Int` | Arbitrary-precision signed integer |
| `bool` | `Bool` | Strict boolean; never conflated with `int` |
| `str` | `String` | UTF-8 string (preserves embedded NUL bytes across FFI) |
| `None` | `Unit` | Unit return type |
| `list[T]` / `Sequence[T]` | `Array (T)` | Strictly immutable in `pyspec` |
| `Optional[T]` / `T \| None` / `None \| T` | `Option (T)` | Only `T \| None` unions are allowed in type annotations |
| `tuple[T1, ..., Tn]` | `T1 × (T2 × ... × Tn)` | Right-nested Lean `Prod`; `tuple[T]` → `T × Unit`; empty `tuple[()]` → `Unit` |
| Frozen `@dataclass(frozen=True)` `Rec` | `structure Rec` | Standalone record (`deriving Repr, DecidableEq, Inhabited` / `BEq`) |
| `Sum: TypeAlias = V1 \| V2` | `inductive Sum` | Constructors `Sum.V1`, `Sum.V2` |
| `Prop` / `PropLike` | `Prop` | Allowed only in `@spec`, `@inductive`, `@requires`, `@ensures` |
| `Callable[[...], R]` | Function type | Allowed for higher-order `SpecCore` predicate signatures |

**Strictly banned types (`E_TYPE`):**
- `Any`, `object`, `float`, `set`, `frozenset`, `bytearray`, `dict`
- Bare unparameterized generics (`list`, `tuple`, `Optional`, `Sequence`, `Callable`)
- Non-`None` inline unions (`int | str`, `int | bool`) outside a top-level frozen-dataclass `TypeAlias`

---

## 4. Allowed Decorators

Only the following decorators from `pyspec` are accepted on non-oracle functions (`E_SOUNDNESS` on unknown decorators):

| Decorator | Allowed On | Meaning |
|---|---|---|
| `@target` / `@target(impl="lean"\|"python", ffi=bool, pbt_relation=...)` | Top-level `def` | Verification entrypoint (`Challenge.lean`). `impl="python"` verifies the transpiled Python body directly (`requires` executable body + `@ensures` or `@lean_spec`). |
| `@spec` | Top-level `def` | Pure mathematical specification helper (`-> bool`, `-> Prop`, `-> PropLike`, or value type). |
| `@requires(lambda ...: ..., label="...")` | `@target` / `def` | Precondition clause (`bool` or `Prop`). |
| `@ensures(lambda ..., res: ..., label="...")` | `@target` / `def` | Postcondition clause (`bool` or `Prop`). |
| `@inductive` | Top-level `def (...) -> Prop` | Inductive predicate whose body contains only `@rule` nested functions (must satisfy strict positivity, `E_POSITIVITY`). |
| `@rule` | Nested `def` inside `@inductive` | Single `return <Horn clause>` introduction rule. |
| `@lean_spec` *(bare, no args)* | `@target` | Extends/strengthens ground-truth contract in `lean/Spec.lean` (`GeneratedSpec.pre → Spec.pre`, `Spec.post → GeneratedSpec.post`; requires `idiomatic_spec = true`). |
| `@strategy(param=...)` | `@target` | Hypothesis PBT generator override; ignored by transpiler. |
| `@oracle(for_="target")` | Top-level `def` | **Python-only** PBT/benchmark oracle (Section 10). Never transpiled to Lean. |

---

## 5. Allowed Statements (Executable Functions)

| Statement | Rules & Lean Lowering |
|---|---|
| `pass`, string docstring | No-op / doc comment |
| `variant(expr)` | Leading `int` termination measure inside a recursive `def` (→ `termination_by expr.toNat`) or `while` loop body (→ `decreasing`). Required as the first statement of every `while` loop. |
| `x: T = expr` / `x = expr` | Local immutable or scalar rebinding (`let` / `let mut` in `Id.run do`). |
| `x += e`, `x -= e`, `x *= e` | Scalar `int` augmented assignment only (desugars to `x = x op e`). Container `+=` is **banned** (`E_MUTATION`). |
| `a, b = expr` | Plain-variable tuple unpacking (no starred targets `*rest`, no nested destructuring). |
| `return expr` / `return` | Returns value (auto-wraps into `Option.some` when return type is `Option T` and `expr` has type `T`). |
| `if cond: ... elif ...: ... else: ...` | Condition must have type `bool` (never `int`). Supports static index bounds guards and `Option` narrowing (Section 8). |
| `for i in range(hi):` / `for i in range(lo, hi):` | 1- or 2-argument `range` only (no 3-arg step, no `for ... else`). `for i in range(len(xs)):` and `for i in range(0, len(xs)):` automatically establish bounds proof for `xs[i]`. |
| `for x in xs:` | Iterates over `xs: list[T]`. Loop variable `x` cannot shadow `xs`. No `for ... else`. |
| `while cond:` | **Must** start with `variant(measure)` where `measure: int`. No `while ... else`. |
| `match subject:` | Exhaustive structural pattern match. Allowed patterns: `_`, `x`, `None`, `True`/`False`, integer literal (`0`, `-1`), string literal, `p1 \| p2`, `pat as x`, `ClassName(p1, field=p2)`. **Case guards (`case p if g:`) are not supported.** |

**Strictly banned statements (`E_CONTROL_FLOW`, `E_PARTIAL`, `E_MUTATION`, `E_SOUNDNESS`):**
- `raise`, `try`/`except`/`finally` (`E_PARTIAL`)
- `xs[i] = v`, `xs.append(...)`, `xs.extend(...)`, `xs.pop(...)`, `xs.insert(...)`, `xs.remove(...)`, `xs.clear()`, `xs.reverse()`, `xs.sort()`, `xs += [...]` (`E_MUTATION`)
- `obj.field = v` (attribute assignment on frozen dataclasses or objects, `E_SOUNDNESS`)
- `with`, `async for`, `async with`, `yield`, `yield from`, `break`, `continue`, `assert` (in executable code), `for ... else`, `while ... else`, `del`, `global`, `nonlocal` (`E_CONTROL_FLOW` / `E_SOUNDNESS`)
- Nested `def` or `class` inside functions (except `@rule` inside `@inductive`)

---

## 6. Allowed Expressions & Operators

### 6.1 Literals & Constructors
- Scalar literals: `int`, `bool` (`True`/`False`), `str`, `None` (`float` literals are banned: `E_TYPE`)
- Containers: list literals `[e1, ...]`, tuple literals `(e1, ...)` (`dict` literals `{k: v}`, `set` literals `{x}`, `DictComp`, `SetComp` are banned: `E_TYPE`)
- Frozen dataclass construction: `Cls(pos_arg, field=kw_arg)` (missing fields filled from literal defaults or `default_factory=list`)
- Field access: `obj.field` on frozen dataclasses

### 6.2 Operators
- **Integer arithmetic (`int → int → int`):** `+`, `-`, `*`, unary `+`, `-`.
  - **Banned:** `/` (`E_TYPE`), `//` (`E_PARTIAL`), `%` (`E_PARTIAL`), `**` / bitwise ops on `bool`, any arithmetic on `bool` (`E_BOOL_INT`).
- **Concatenation (`+`):** `str + str` → `String.append`, `list[T] + list[T]` → `Array.append`.
- **Boolean logic (`bool → bool`):** `and`, `or`, `not`.
  - **Banned:** `not n` where `n: int`, `if n:` where `n: int` (`E_BOOL_INT`).
- **Comparisons:** `==`, `!=`, `is`, `is not`, `<`, `<=`, `>`, `>=` (including chained comparisons `a <= b < c` desugared to conjunctions).
  - **Banned:** comparing `int` and `bool` for equality (`E_BOOL_INT`).
  - `in` / `not in` are supported in logical/contract expressions (`@spec`, `@requires`, `@ensures`).
- **Conditional expression (`IfExp`):** `then_expr if cond else else_expr` (bounds-aware; `cond` must be `bool`).
- **Pure list comprehensions (single `for` clause, plain variable target, optional `if` filters):**
  - `[elt for x in xs]` / `[elt for x in xs if p1 if p2]`
  - `[elt for i in range(hi)]` / `[elt for i in range(lo, hi) if p]`
  - `[elt for i in range(len(xs))]` automatically establishes bounds proof for `xs[i]`.

### 6.3 Allowed Builtins & Methods (Executable Code)
- `len(xs)` → `(xs.size : Int)` (or `xs.length` for `str`)
- `min(a, b)`, `max(a, b)` (2-argument `int`)
- `abs(x)` → `(Int.natAbs x : Int)`
- `str(x)` for `x` of type `int`, `bool`, or `str`
- `xs.copy()` → identity no-op (lists are immutable)
- Calls to top-level non-oracle functions in the module (positional arguments only; no keyword arguments on function calls; no `*args`/`**kwargs`)

### 6.4 Reserved Identifiers
User identifiers matching `_t[0-9]+` or starting with `__pyspec_` are reserved for compiler temporaries and rejected by `ast_lower.py`.

---

## 7. The 7 Total Helpers (`pyspec.predicates`)

All division, modulo, unchecked indexing, and slicing in executable `pyspec` use the 7 total helpers from `pyspec.predicates`, which map 1-to-1 to pure Lean 4 stdlib:

| Python Helper | Type | Exact Total Semantics | Lean 4 Translation |
|---|---|---|---|
| `safe_div(a, b)` | `(int, int) -> int \| None` | `None` if `b == 0`, else floored `a // b` | `if b == 0 then none else some (Int.fdiv a b)` |
| `safe_mod(a, b)` | `(int, int) -> int \| None` | `None` if `b == 0`, else floored `a % b` | `if b == 0 then none else some (Int.fmod a b)` |
| `fdiv(a, b)` | `(int, int) -> int` | `0` if `b == 0`, else floored `a // b` | `Int.fdiv a b` |
| `fmod(a, b)` | `(int, int) -> int` | `a` if `b == 0`, else floored `a % b` | `Int.fmod a b` |
| `get_opt(xs, i)` | `(Sequence[T], int) -> T \| None` | `xs[i]` if `0 <= i < len(xs)`, else `None` (no negative wrap) | `if i < 0 then none else xs[i.toNat]?` |
| `get_or(xs, i, default)` | `(Sequence[T], int, T) -> T` | `xs[i]` if `0 <= i < len(xs)`, else `default` | `if i < 0 then default else xs.getD i.toNat default` |
| `slice_list(xs, lo, hi)` | `(Sequence[T], int, int) -> list[T]` | `xs[max(lo, 0) : max(hi, 0)]` clamped to `[0, len(xs)]` (no negative wrap) | `xs.extract (Int.toNat lo) (Int.toNat hi)` |

Note: Python's `//` and `%` are floored division/modulo (toward $-\infty$), which matches Lean's `Int.fdiv` and `Int.fmod` identically for all signed integers, including the `b = 0` conventions `Int.fdiv a 0 = 0` and `Int.fmod a 0 = a`.

---

## 8. Static Index-Bounds Guards & `Option` Narrowing

### 8.1 Statically Proven Total Indexing (`xs[i]`)
Raw `xs[i]` is banned by default (`E_PARTIAL`), **except** in these statically proven total contexts:

1. **Positive `if` guard:**
   - `if 0 <= i < len(xs): ... xs[i] ...`
   - `if 0 <= i and i < len(xs): ...` (and equivalent orderings `i >= 0`, `len(xs) > i`, swapped `and` arms)
2. **Negative early-exit or `else` guard:**
   - `if i < 0 or i >= len(xs): return ...` followed by `... xs[i] ...`
   - `if i < 0 or i >= len(xs): ... else: ... xs[i] ...` (and equivalent orderings `0 > i`, `len(xs) <= i`, swapped `or` arms)
3. **Conditional expression (`IfExp`):**
   - `xs[i] if 0 <= i < len(xs) else fallback`
   - `fallback if i < 0 or i >= len(xs) else xs[i]`
4. **Bounded `range` loop / comprehension:**
   - `for i in range(len(xs)): ... xs[i] ...`
   - `for i in range(0, len(xs)): ... xs[i] ...`
   - `[... xs[i] ... for i in range(len(xs))]`
5. **Constant fixed-arity tuple indexing:** `pair[0]`, `triple[2]` where `0 <= k < arity`.
6. **Constant literal list indexing:** `[a, b, c][1]` where `0 <= k < len(literal)`.

**Scope preservation requirement:** Neither the array variable (`xs`) nor the index variable (`i`) may be rebound inside the guarded block; otherwise the guard is invalidated and `xs[i]` is rejected.

### 8.2 `Option` Narrowing (`T | None` → `T`)
To use an `Optional[T]` / `T | None` value cleanly without unwrapping panics:
- `if x is None: return ...` (subsequent statements see `x : T` via `match x with | none => ... | some x' => ...`)
- `if x is None: ... else: ...` (`else` branch sees `x : T`)
- `if x is not None: ...` (`then` branch sees `x : T`)
- Multi-variable forms: `if x is None or y is None: return ...` and `if x is not None and y is not None: ...`
- Structural `match`:
  ```python
  match opt:
      case None:
          return 0
      case v:
          return v + 1  # narrowed to T (some v) after case None
  ```
*(Requirement: narrowed variables are not reassigned or re-compared against `None` inside the narrowed scope.)*

---

## 9. Contracts, Logic, `SpecCore` Predicates, & `@inductive`

### 9.1 Logical Connectives & Quantifiers (in `@requires`, `@ensures`, `@spec -> Prop/PropLike`, `@inductive`)
- `implies(p, q)` → `p → q`
- `iff(p, q)` → `p ↔ q`
- `forall(T1, ..., Tk, lambda x1, ..., xk: body)` (1–5 bound variables) → `∀ (x1 : T1) ..., body` *(non-executable `Prop`)*
- `exists(T1, ..., Tk, lambda x1, ..., xk: body)` (1–5 bound variables) → `∃ (x1 : T1) ..., body` *(non-executable `Prop`)*
- `&`, `|`, `~` on `Prop` / `PropLike` → `∧`, `∨`, `¬`
- `all(pred for i in range(lo, hi))`, `any(pred for x in xs)` (single-generator bounded quantification)
- `x in xs`, `x not in xs` → array membership
- Lambdas are allowed **only** inside contracts (`@requires`/`@ensures`) and higher-order predicates (`forall`, `exists`, `count_p`, `exists_in_range`, `forall_in_range`).

### 9.2 Built-in `SpecCore` Predicates & Aggregates (`pyspec.predicates`)
All 18 helpers are executable in Python Hypothesis PBT and lower directly to `SpecCore`:

| Python Helper | Lean 4 `SpecCore` Target | Return Type |
|---|---|---|
| `sorted_list(a)` | `SpecCore.Sorted a` | `bool` / `Prop` |
| `sorted_range(a, lo, hi)` | `SpecCore.SortedRange a lo.toNat hi.toNat` | `bool` / `Prop` |
| `strictly_sorted(a)` | `SpecCore.StrictlySorted a` | `bool` / `Prop` |
| `strictly_sorted_range(a, lo, hi)` | `SpecCore.StrictlySortedRange a lo.toNat hi.toNat` | `bool` / `Prop` |
| `partitioned(a, lo, mid, hi)` | `SpecCore.Partitioned a lo.toNat mid.toNat hi.toNat` | `bool` / `Prop` |
| `perm(a, b)` | `SpecCore.Perm a b` | `bool` / `Prop` |
| `bag_eq(a, b)` | `SpecCore.BagEq a b` | `bool` / `Prop` |
| `all_unique(a)` | `SpecCore.AllUnique a` | `bool` / `Prop` |
| `same_elems(a, b)` | `SpecCore.SameElems a b` | `bool` / `Prop` |
| `same_size(a, b)` | `SpecCore.SameSize a b` | `bool` / `Prop` |
| `eq_outside(a, b, lo, hi)` | `SpecCore.EqOutside a b lo.toNat hi.toNat` | `bool` / `Prop` |
| `sum_range(a, lo, hi)` | `SpecCore.SumRange a lo.toNat hi.toNat` | `int` |
| `min_range(a, lo, hi)` | `SpecCore.MinRange a lo.toNat hi.toNat` | `int \| None` |
| `max_range(a, lo, hi)` | `SpecCore.MaxRange a lo.toNat hi.toNat` | `int \| None` |
| `count_p(a, pred, lo, hi)` | `(SpecCore.CountP a pred lo.toNat hi.toNat : Int)` | `int` |
| `first_index_of(a, x)` | `(SpecCore.FirstIndexOf a x).map Int.ofNat` | `int \| None` |
| `forall_in_range(a, lo, hi, pred)` | `SpecCore.ForallInRange a lo.toNat hi.toNat pred` | `bool` / `Prop` |
| `exists_in_range(a, lo, hi, pred)` | `SpecCore.ExistsInRange a lo.toNat hi.toNat pred` | `bool` / `Prop` |

### 9.3 `@inductive` Predicates
- Return annotation must be `-> Prop`.
- Body contains **only** `@rule`-decorated nested functions (and optional docstring), at least one rule.
- Each `@rule` body must be a single `return <Horn clause>` whose conclusion is a direct application `pred(...)` and whose premises use `pred` **only in strictly positive positions** (never under `not`, `~`, `iff`, left of `implies`, or inside arguments to another function; enforced by `E_POSITIVITY`).

---

## 10. Python-Only `@oracle` Boundary

Functions decorated with `@oracle(for_="target")`—and private (`_`-prefixed) helper functions reachable **solely** from `@oracle` functions—are **strictly Python-only**:

1. **Exempt from Stage 2:** Inside `@oracle` and oracle-only `_` helpers, you may write **arbitrary Python**: `set`, `dict`, `.append()`, `.sort()`, `//`, `%`, raw slicing `xs[1:-1]`, unguarded indexing `xs[i]`, `try`/`except`, `raise`, `itertools`, `collections`, local closures, etc.
2. **Never transpiled to Lean:** `ast_lower.py` and `transpiler.py` skip all oracle-only functions completely. They never appear in `GeneratedSpec.lean` or `Challenge.lean` and are outside the Lean verification TCB.
3. **Used for Python testing & benchmarking:** `@oracle` powers Step 0 Hypothesis PBT (`verleank pbt --python`), FFI binary differential PBT (`verleank pbt --ffi`), `sandbox.py`, and native speedup benchmarks (`verleank ffi --bench`).
4. **Strict soundness boundary (`E_SOUNDNESS`):**
   - No `@target`, `@spec`, `@inductive`, contract (`@requires`/`@ensures`), top-level constant, or public non-oracle function may call or reference an `@oracle` function.
   - `@oracle` may **not** be combined with `@target`, `@spec`, `@inductive`, or `@lean_spec`.
   - A helper called by **both** a `@target`/`@spec` and an `@oracle` is **not** oracle-only: it is checked as pure `pyspec` and transpiled to Lean.
   - Stage 1 (`ty`) still type-checks the entire `spec/spec.py` file so Python type bugs inside `@oracle` functions are caught early.

---

## 11. Summary of Checker Diagnostic Codes

| Code | Meaning | Typical Triggers |
|---|---|---|
| `E_SYNTAX` | Python syntax error | Invalid Python syntax |
| `E_STAGE1_TYPE` | Stage 1 `ty` static type error | Type mismatch, missing generic argument (`list`), `# type: ignore`, missing return |
| `E_TYPE` | Disallowed type or literal | `Any`, `float`, `set`, `dict`, `{...}`, `a / b`, `int \| str`, unannotated parameter/return |
| `E_SOUNDNESS` | Dynamic/escape hatch or isolation violation | `cast`, `eval`/`exec`, `getattr`/`setattr`, `open`, `*args`/`**kwargs`, mutable/container global, non-frozen class, dynamic attribute write, non-oracle calling `@oracle`, unknown decorator |
| `E_MUTATION` | Container mutation | `.append`, `.extend`, `.pop`, `.insert`, `.remove`, `.clear`, `.reverse`, `.sort`, `.update`, `xs[i] = v`, container `+=` |
| `E_PARTIAL` | Partial/throwing operation | `//`, `%`, `raise`, `try`/`except`, raw slicing `xs[a:b]`, unguarded `xs[i]`, negative indexing `xs[-1]` |
| `E_CONTROL_FLOW` | Unsupported control flow | `async`, `with`, `yield`, `break`, `continue`, `assert`, `for ... else`, `while ... else`, nested `def`/`class` |
| `E_BOOL_INT` | `int`/`bool` conflation | `b + 1`, `if n:`, `not n`, `n == True`, `xs[b]` |
| `E_POSITIVITY` | Invalid `@inductive` predicate | Non-`Prop` return, non-Horn conclusion, negative recursive occurrence |
