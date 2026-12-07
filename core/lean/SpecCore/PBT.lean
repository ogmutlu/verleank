import Plausible

/-!
# SpecCore.PBT — Native Lean Property-Based Testing Helpers via `Plausible`

Provides lightweight `IO` runners for `Plausible` property checks, contract checks,
refinement checks, and spec-weakness (mutant-rejection) checks so every decidable
specification can be fuzz-tested via `lake test` before and alongside formal proofs.
-/

namespace SpecCore.PBT

open Plausible Plausible.Decorations

/-- Default `Plausible` configuration for `SpecCore` PBT suites. -/
def defaultConfig : Configuration :=
  { numInst := 100, maxSize := 40, randomSeed := some 42, quiet := true }

/--
Run a `Plausible` property check in `IO`. Returns `true` if no counterexample was found,
and prints a concise status line. Fails if a counterexample is found or if all attempts
gave up without testing a single valid input.
-/
def checkPropIO (label : String) (p : Prop) (cfg : Configuration := defaultConfig)
    (p' : Decorations.DecorationsOf p := by mk_decorations)
    [Testable p'] : IO Bool := do
  match ← Testable.checkIO p' cfg with
  | .success _ =>
    IO.println s!"[PASS] {label}"
    return true
  | .gaveUp n =>
    IO.eprintln s!"[FAIL] {label}: gave up after {n} discarded inputs (precondition too tight)"
    return false
  | .failure _ xs shrinks =>
    IO.eprintln s!"[FAIL] {label}: {Testable.formatFailure "Counterexample found" xs shrinks}"
    return false

/--
Spec-sanity / weakness check: verifies that a mutated/wrong property `p` actually FAILS
under `Plausible` (i.e., `Plausible` finds a counterexample). Returns `true` when the
mutant is successfully caught.
-/
def expectFailsIO (label : String) (p : Prop) (cfg : Configuration := defaultConfig)
    (p' : Decorations.DecorationsOf p := by mk_decorations)
    [Testable p'] : IO Bool := do
  match ← Testable.checkIO p' cfg with
  | .failure _ _ _ =>
    IO.println s!"[PASS] {label} (mutant rejected)"
    return true
  | .success _ =>
    IO.eprintln s!"[FAIL] {label}: weak spec! Mutant was NOT rejected."
    return false
  | .gaveUp n =>
    IO.eprintln s!"[FAIL] {label}: gave up after {n} discarded inputs"
    return false

/-- Execute a list of `IO Bool` checks, summarize results, and exit non-zero on any failure. -/
def runSuite (tests : List (IO Bool)) : IO Unit := do
  let mut passed := 0
  let mut failed := 0
  for t in tests do
    if ← t then
      passed := passed + 1
    else
      failed := failed + 1
  IO.println s!"\nPBT Summary: {passed} passed, {failed} failed."
  if failed > 0 then
    IO.Process.exit 1

end SpecCore.PBT
