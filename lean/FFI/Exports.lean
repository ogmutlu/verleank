import PyCompat
import Benchmarks.ISqrt.Impl
import Benchmarks.BinarySearch.Impl
import Benchmarks.Sort.Impl
import Benchmarks.PrefixSums.Impl
import Benchmarks.PyDivIndexing.Spec
import Benchmarks.PyDivIndexing.Impl
import Benchmarks.PyDivIndexing.Proof
import Benchmarks.GraphReachability.Spec
import Benchmarks.GraphReachability.Impl

/-!
# FFI.Exports — Verified `@[export]` C-ABI Wrappers for All 6 Phase 1 Benchmarks

Exposes the kernel-verified implementations from `Benchmarks.*` via Lean `@[export]`
symbols so `python/pyspec/ffi_gen.py` can link them into a native `.so` shared library
with a typed Python drop-in wrapper and run Hypothesis binary PBT directly on the binary.
-/

namespace FFI.Exports

open PyCompat

@[export verleank_isqrt]
def verleankIsqrt (n : Nat) : Nat :=
  Benchmarks.ISqrt.isqrtImpl n

@[export verleank_binary_search]
def verleankBinarySearch (a : Array Int) (target : Int) : Option Nat :=
  Benchmarks.BinarySearch.binarySearchImpl a target

@[export verleank_sort]
def verleankSort (a : Array Int) : Array Int :=
  Benchmarks.Sort.sortImpl a

@[export verleank_prefix_sums]
def verleankPrefixSums (a : Array Int) : Array Int :=
  Benchmarks.PrefixSums.prefixSumsImpl a

@[export verleank_max_window_sum]
def verleankMaxWindowSum (a : Array Int) (k : Nat) : Option Int :=
  Benchmarks.PrefixSums.maxWindowSumImpl a k

/-- Fast-path wrapper for `PyDivIndexing`: dispatches to the verified unboxed `UInt64` kernel
whenever `pyTransformPre` holds, and preserves exact `PyCompat` error/floored-division semantics
on all remaining inputs (negative values, empty list -> `IndexError`, `d = 0` -> `ZeroDivisionError`). -/
@[export verleank_py_transform]
def verleankPyTransform (xs : Array Int) (d : Int) : Except PyError (Array Int) :=
  if Benchmarks.PyDivIndexing.pyTransformPre xs d then
    Except.ok (Benchmarks.PyDivIndexing.fastTransformImpl xs d)
  else
    Benchmarks.PyDivIndexing.pyTransformSpec xs d

/-- Soundness check: `verleankPyTransform` matches `pyTransformSpec` on ALL inputs unconditionally. -/
theorem verleankPyTransform_eq_spec (xs : Array Int) (d : Int) :
    verleankPyTransform xs d = Benchmarks.PyDivIndexing.pyTransformSpec xs d := by
  unfold verleankPyTransform
  split
  · rename_i hpre
    exact Benchmarks.PyDivIndexing.pyTransform_correct xs d hpre
  · rfl

@[export verleank_reach]
def verleankReach (adj : Array (Array Nat)) (src dst : Nat) : Bool :=
  Benchmarks.GraphReachability.reachImpl ⟨adj⟩ src dst

end FFI.Exports
