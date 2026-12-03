/-!
# PyCompat.Error — Python Exception Taxonomy

Models the core CPython runtime exceptions raised by checked arithmetic and sequence operations.
Imported only by `py2lean`-generated specs and Python-style benchmarks (never by `SpecCore`).
-/

namespace PyCompat

/-- Core Python runtime exceptions modeled in `Except PyError α`. -/
inductive PyError where
  | indexError
  | zeroDivisionError
  | valueError
  | keyError
  deriving DecidableEq, Repr, BEq

instance instDecidableEqExceptPyError {α : Type} [DecidableEq α] : DecidableEq (Except PyError α)
  | .error e₁, .error e₂ =>
    if h : e₁ = e₂ then isTrue (congrArg Except.error h)
    else isFalse (fun hEq => h (Except.error.inj hEq))
  | .ok a₁, .ok a₂ =>
    if h : a₁ = a₂ then isTrue (congrArg Except.ok h)
    else isFalse (fun hEq => h (Except.ok.inj hEq))
  | .error _, .ok _ => isFalse (fun h => nomatch h)
  | .ok _, .error _ => isFalse (fun h => nomatch h)

end PyCompat
