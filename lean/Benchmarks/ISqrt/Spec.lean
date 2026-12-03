import SpecCore

/-!
# Benchmark 1: Integer Square Root — Read-Only Specification

Pure Lean 4 contract specification for floor integer square root (`isqrt`),
importing only `SpecCore` (zero `PyCompat`).
-/

namespace Benchmarks.ISqrt

/-- Precondition for integer square root (total on `Nat`). -/
def isqrtPre (_n : Nat) : Prop :=
  True

/-- Postcondition: `r` is the exact floor of `√n`. -/
def isqrtPost (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)

instance instDecidableIsqrtPre (n : Nat) : Decidable (isqrtPre n) :=
  inferInstanceAs (Decidable True)

instance instDecidableIsqrtPost (n r : Nat) : Decidable (isqrtPost n r) :=
  inferInstanceAs (Decidable (r * r ≤ n ∧ n < (r + 1) * (r + 1)))

end Benchmarks.ISqrt
