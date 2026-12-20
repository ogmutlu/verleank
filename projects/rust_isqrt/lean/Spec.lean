import Aeneas
import RustIsqrt.Types

/-!
Ground-truth Lean 4 specification for `rust_isqrt` (LOCKED by `verleank sync`).

Conventions for a target `pub fn <t>(args...) -> T` implemented in `rust/src/lib.rs`
(translated to `RustIsqrt.<t> : args... → Result T`):
- `def <t>_post (args...) (res : T) : Prop` : postcondition (required);
- `def <t>_pre (args...) : Prop`            : optional precondition.
Use `Aeneas.Std` machine types (`U64`, `I32`, `Usize`, `Slice T`, `alloc.vec.Vec T`, ...) exactly as
they appear in `lean/RustIsqrt/Funs.lean`; shared `struct`s / `enum`s belong in locked `rust/src/types.rs`.
-/

open Aeneas Aeneas.Std Result

namespace Spec

/-- `r` is the integer square root of `n` (over unbounded naturals). -/
def IsIsqrt (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)

/-- `isqrt n` returns the integer square root of `n`. -/
def isqrt_post (n : U64) (res : U64) : Prop :=
  IsIsqrt n.val res.val

/-- `isqrt_in_place(&mut x)` leaves the integer square root of the old `*x` in `*x`
(Aeneas returns the updated value of a `&mut` argument). -/
def isqrt_in_place_post (x : U64) (res : U64) : Prop :=
  IsIsqrt x.val res.val

/-- `isqrt_rem n` returns the integer square root and the exact remainder. -/
def isqrt_rem_post (n : U64) (res : RustIsqrt.types.SqrtRem) : Prop :=
  IsIsqrt n.val res.root.val ∧ res.root.val * res.root.val + res.rem.val = n.val

end Spec
