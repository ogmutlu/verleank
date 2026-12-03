import Std.WP

/-!
# Benchmark 5: Safe Floored Division & Negative-Indexing Array Transform — Fast `UInt64` Implementation

Unboxed machine-word `UInt64` inner loop with zero `Except` overhead and direct array indexing.
-/

set_option experimental.intrinsic true

namespace Benchmarks.PyDivIndexing

/-- Fast unboxed `UInt64` core: computes `(xs[i] / d) + (xs[xs.size - 1] % d)` for each `i`. -/
def fastTransformU64M (xs : Array UInt64) (d : UInt64) : Id (Array UInt64) := do
  if h0 : 0 < xs.size then
    let tail := xs[xs.size - 1]
    let rem := tail % d
    let mut out := Array.mkEmpty xs.size
    let mut i := 0
    while i < xs.size
      decreasing xs.size - i
    do
      if hi : i < xs.size then
        out := out.push (xs[i] / d + rem)
      i := i + 1
    return out
  else
    return #[]

/-- Pure `Array UInt64` entry point. -/
def fastTransformU64 (xs : Array UInt64) (d : UInt64) : Array UInt64 :=
  (fastTransformU64M xs d).run

/-- `Int`-level wrapper delegating arithmetic to the unboxed `UInt64` kernel. -/
def fastTransformImpl (xs : Array Int) (d : Int) : Array Int :=
  let uxs := xs.map (fun x => UInt64.ofNat x.toNat)
  let du := UInt64.ofNat d.toNat
  (fastTransformU64 uxs du).map (fun u => (u.toNat : Int))

end Benchmarks.PyDivIndexing
