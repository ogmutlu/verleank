# DECISIONS.md — Antigravity Architecture Decision Records (ADRs)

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

---

<!-- Template for new entries:
## ADR-NNN: Short Title
* **Context:** What problem, quirk, or trade-off came up?
* **Decision:** What was chosen?
* **Consequence:** What changes for downstream modules or later phases?
-->