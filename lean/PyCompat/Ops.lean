import PyCompat.Error

/-!
# PyCompat.Ops — Python-Faithful Floored Arithmetic and Indexing Primitives

Implements CPython-faithful floored division (`pyDiv`, `pyMod` via `Int.fdiv`/`Int.fmod`),
checked sequence indexing with negative index support (`pyGet`, `pySet`), and clamping
slicing (`pySlice`).
-/

namespace PyCompat

/-- Python `//` (floored division) with explicit `ZeroDivisionError` check. -/
def pyDiv (a b : Int) : Except PyError Int :=
  if b == 0 then
    throw .zeroDivisionError
  else
    pure (a.fdiv b)

/-- Python `%` (floored modulo) with explicit `ZeroDivisionError` check. -/
def pyMod (a b : Int) : Except PyError Int :=
  if b == 0 then
    throw .zeroDivisionError
  else
    pure (a.fmod b)

/-- Normalize a Python signed index against sequence length `len`. -/
def pyNormIdx (len : Nat) (idx : Int) : Int :=
  if idx < 0 then idx + (len : Int) else idx

/-- Python list read `a[idx]` supporting negative indices (`-len ≤ idx < len`). -/
def pyGet {α : Type} (a : Array α) (idx : Int) : Except PyError α :=
  let i := pyNormIdx a.size idx
  if h : 0 ≤ i ∧ i < (a.size : Int) then
    pure (a[i.toNat]'(by omega))
  else
    throw .indexError

/-- Python list write `a[idx] = v` supporting negative indices (`-len ≤ idx < len`). -/
def pySet {α : Type} (a : Array α) (idx : Int) (v : α) : Except PyError (Array α) :=
  let i := pyNormIdx a.size idx
  if h : 0 ≤ i ∧ i < (a.size : Int) then
    pure (a.set i.toNat v (by omega))
  else
    throw .indexError

/-- Clamp a Python slice endpoint against `len`, resolving negative offsets first. -/
def clampSliceBound (len : Nat) (idx : Int) : Nat :=
  let i := pyNormIdx len idx
  if i ≤ 0 then 0
  else if i ≥ (len : Int) then len
  else i.toNat

/-- Python slice `a[start?:stop?]` (never raises `IndexError`; clamps out-of-range bounds). -/
def pySlice {α : Type} (a : Array α) (start? stop? : Option Int) : Array α :=
  let lo := match start? with | none => 0 | some s => clampSliceBound a.size s
  let hi := match stop? with | none => a.size | some e => clampSliceBound a.size e
  a.extract lo hi

end PyCompat
