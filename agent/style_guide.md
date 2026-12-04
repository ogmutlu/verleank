# Antigravity Lean 4.36.0 Performance & Verification Style Guide

This guide governs every AI-synthesized implementation (`Impl.lean`) and verification proof
(`Proof.lean`) targeting Lean `v4.36.0` (`SpecCore` + optional `PyCompat`).

---

## 1. Trust Boundary & Strictly Banned Constructs

* **`Spec.lean` is strictly read-only.** Never modify, shadow, or weaken any specification
  precondition, postcondition, or reference function.
* **Allowed axioms ONLY:** `propext`, `Classical.choice`, `Quot.sound`.
* **Never emit:** `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`,
  `@[implemented_by]`, `@[extern]`, `set_option debug.*`, `Lean.ofReduceBool`,
  `Lean.trustCompiler`, or `partial def` on verified functions.
* Every target definition and theorem must be **total** (proved terminating via structural
  recursion, `termination_by`, or `while ... decreasing ... do`).

---

## 2. Writing Fast Native Lean 4.36.0 Implementations (`Impl.lean`)

1. **Single-Owner `Array` Updates (Perceus Refcount = 1):**
   * Lean 4 compiles `Array` mutation (`arr := arr.set i v`, `arr := arr.swap i j`,
     `arr := arr.push x`) to **O(1) in-place mutation** whenever `arr` has reference count `1`.
   * Keep mutable arrays owned by a single `let mut arr := ...` binding; do **not** retain
     extra references to `arr` across loop iterations (e.g., avoid capturing `arr` in closures
     or keeping an old copy alive while mutating).
   * Pre-allocate when output size is known (`Array.mkEmpty n` or `Array.replicate n v`).
2. **Unboxed Fixed-Width Arithmetic (`UInt64` / `USize`):**
   * When the precondition bounds values (e.g., `SpecCore.FitsUInt64`), use unboxed `UInt64`
     or `USize` arithmetic inside hot loops and lift back to `Int`/`Nat` at the boundary.
   * For `Nat` indices in array loops, use bounded indexing `a[i]` with explicit bounds proofs
     (`if h : i < a.size then ...`) instead of panicked `a[i]!` or optional `a[i]?`.
3. **Imperative `do`-Loops with `decreasing` (ADR-005):**
   * Enable `set_option experimental.intrinsic true` and import `Std.WP`.
   * Write imperative loops in `Id α` (or `Except PyError α` for fallible specs) and expose
     a pure entry point `def fooImpl (...) : α := (fooImplM ...).run`.
   * Annotate `while` loops in `Impl.lean` with **`decreasing <measure>` ONLY** (do **not**
     put inline `invariant` clauses inside `Impl.lean` when proving in a separate `Proof.lean`,
     to avoid Lean 4.36 multi-`mut` `vcgen` let-zeta elaborator issues).
   * Example pattern:
     ```lean
     import Std.WP
     set_option experimental.intrinsic true

     def binarySearchImplM (a : Array Int) (target : Int) : Id (Option Nat) := do
       let mut lo := 0
       let mut hi := a.size
       while lo < hi
         decreasing hi - lo
       do
         let mid := lo + (hi - lo) / 2
         if h : mid < a.size then
           if a[mid] < target then lo := mid + 1 else hi := mid
         else
           hi := mid
       ...
     ```
4. **Tail Recursion:**
   * For recursive helpers (e.g., accumulator loops, DFS/BFS worklists), make recursive calls
     tail-recursive with explicit `termination_by` so Lean compiles them to flat C loops.
5. **Preserve Module Boundary:**
   * Do **not** import `PyCompat` unless the read-only `Spec.lean` itself uses `PyCompat`
     (`PyError`, `pyDiv`, `pyMod`, `pyGet`, `pySet`, `pySlice`).

---

## 3. Writing Clean, Fast Verification Proofs (`Proof.lean`)

1. **Standard Imports & Options:**
   * `import Std.WP`, `open Std.WP`, `set_option experimental.vcgen true`.
   * Import the read-only `Spec` module and the candidate `Impl` module.
2. **Hoare Triples & `vcgen invariants`:**
   * State the monadic specification as `⦃ Pre ⦄ fooImplM ... ⦃ fun r => Post r ⦄` (or
     `⦃ Pre ⦄ fooImplM ... ⦃ fun r => Post r; fun e => ErrPost e ⦄` for `Except PyError`).
   * Unfold `fooImplM` and supply loop invariants externally in `Proof.lean`:
     ```lean
     vcgen invariants
     · fun exit (v1, v2) =>
         <loop invariant over v1, v2> ∧ (exit = true → <loop exit condition>)
     ```
   * Extract the pure correctness theorem via `SpecCore.id_run_of_triple` or
     `(fooImplM_spec ...).le_wp h` (and `PyCompat.except_ok_of_triple` for `Except PyError`).
3. **Lean 4.36.0 `vcgen` + `grind` Tactics (ADR-006):**
   * Discharge routine arithmetic/array VCs with `grind`, `omega`, or `vcgen ... with (try finish)`.
   * Inside `decreasing` loop-body VCs where `hinv` has head `Lean.Order.meet`, normalize with:
     `simp only [Lean.Order.meet_prop_eq_and] at hinv ⊢`
     and let `grind` close `Variant.ofMeasure` goals (do **not** manually unfold `Variant.ofMeasure`).
4. **High-Leverage `SpecCore` & `PyCompat` Lemmas:**
   * **Ordering (`SpecCore.Order`):** `Sorted`, `SortedRange`, `StrictlySorted`, `Partitioned`,
     `Sorted.le_of_lt`.
   * **Multisets (`SpecCore.Bag`):** `Perm` (`Array.Perm`), `Perm.refl`, `Perm.trans`,
     `Perm.swap`, `AllUnique`, `SameElems`.
   * **Framing (`SpecCore.Frame`):** `EqOutside`, `SameSize`, `eqOutside_set`, `eqOutside_swap`.
   * **Aggregates (`SpecCore.Aggregate`):** `SumRange`, `SumRange_succ`, `SumRange_split`,
     `MaxRange`, `MinRange`, `CountP`, `IsMaxInRange`, `IsMinInRange`.
   * **Search (`SpecCore.Search`):** `ExistsInRange`, `ForallInRange`, `FirstIndexOf`.
   * **Refinement (`SpecCore.Refine`):** `Refines`, `RefinesId`, `FitsUInt64`.
   * **Python Compat (`PyCompat.Specs`):** `@[spec]` Hoare triples for `pyDiv`, `pyMod`,
     `pyGet`, `pySet`, `pySlice` dissolve bounds and zero-divisor checks automatically under `vcgen`.

---

## 4. Repair Loop Discipline

When a verification attempt fails, read the structured feedback carefully:
* **`Plausible` counterexample:** Fix the algorithmic bug in `Impl.lean` first before tuning proof tactics.
* **`vcgen` unsolved VC goal:** Strengthen the loop invariant (add missing bounds, framing `EqOutside`, or `(exit = true → ...)` exit condition) rather than writing brittle 100-line tactic hacks.
* **Termination failure:** Adjust the `decreasing` expression or `termination_by` measure so every loop/recursive path strictly decreases.
* **Axiom or comparator failure:** Remove any accidental `sorry`, non-standard axiom, or signature mismatch against `Spec.lean`.
