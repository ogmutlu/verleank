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

@[export ag_isqrt]
def agIsqrt (n : Nat) : Nat :=
  Benchmarks.ISqrt.isqrtImpl n

@[export ag_binary_search]
def agBinarySearch (a : Array Int) (target : Int) : Option Nat :=
  Benchmarks.BinarySearch.binarySearchImpl a target

@[export ag_sort]
def agSort (a : Array Int) : Array Int :=
  Benchmarks.Sort.sortImpl a

@[export ag_prefix_sums]
def agPrefixSums (a : Array Int) : Array Int :=
  Benchmarks.PrefixSums.prefixSumsImpl a

@[export ag_max_window_sum]
def agMaxWindowSum (a : Array Int) (k : Nat) : Option Int :=
  Benchmarks.PrefixSums.maxWindowSumImpl a k

/-- Fast-path wrapper for `PyDivIndexing`: dispatches to the verified unboxed `UInt64` kernel
whenever `pyTransformPre` holds, and preserves exact `PyCompat` error/floored-division semantics
on all remaining inputs (negative values, empty list -> `IndexError`, `d = 0` -> `ZeroDivisionError`). -/
@[export ag_py_transform]
def agPyTransform (xs : Array Int) (d : Int) : Except PyError (Array Int) :=
  if Benchmarks.PyDivIndexing.pyTransformPre xs d then
    Except.ok (Benchmarks.PyDivIndexing.fastTransformImpl xs d)
  else
    Benchmarks.PyDivIndexing.pyTransformSpec xs d

/-- Soundness check: `agPyTransform` matches `pyTransformSpec` on ALL inputs unconditionally. -/
theorem agPyTransform_eq_spec (xs : Array Int) (d : Int) :
    agPyTransform xs d = Benchmarks.PyDivIndexing.pyTransformSpec xs d := by
  unfold agPyTransform
  split
  · rename_i hpre
    exact Benchmarks.PyDivIndexing.pyTransform_correct xs d hpre
  · rfl

@[export ag_reach]
def agReach (adj : Array (Array Nat)) (src dst : Nat) : Bool :=
  Benchmarks.GraphReachability.reachImpl ⟨adj⟩ src dst

end FFI.Exports
