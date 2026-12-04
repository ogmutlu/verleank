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

@[export pyverean_isqrt]
def pyvereanIsqrt (n : Nat) : Nat :=
  Benchmarks.ISqrt.isqrtImpl n

@[export pyverean_binary_search]
def pyvereanBinarySearch (a : Array Int) (target : Int) : Option Nat :=
  Benchmarks.BinarySearch.binarySearchImpl a target

@[export pyverean_sort]
def pyvereanSort (a : Array Int) : Array Int :=
  Benchmarks.Sort.sortImpl a

@[export pyverean_prefix_sums]
def pyvereanPrefixSums (a : Array Int) : Array Int :=
  Benchmarks.PrefixSums.prefixSumsImpl a

@[export pyverean_max_window_sum]
def pyvereanMaxWindowSum (a : Array Int) (k : Nat) : Option Int :=
  Benchmarks.PrefixSums.maxWindowSumImpl a k

/-- Fast-path wrapper for `PyDivIndexing`: dispatches to the verified unboxed `UInt64` kernel
whenever `pyTransformPre` holds, and preserves exact `PyCompat` error/floored-division semantics
on all remaining inputs (negative values, empty list -> `IndexError`, `d = 0` -> `ZeroDivisionError`). -/
@[export pyverean_py_transform]
def pyvereanPyTransform (xs : Array Int) (d : Int) : Except PyError (Array Int) :=
  if Benchmarks.PyDivIndexing.pyTransformPre xs d then
    Except.ok (Benchmarks.PyDivIndexing.fastTransformImpl xs d)
  else
    Benchmarks.PyDivIndexing.pyTransformSpec xs d

/-- Soundness check: `pyvereanPyTransform` matches `pyTransformSpec` on ALL inputs unconditionally. -/
theorem pyvereanPyTransform_eq_spec (xs : Array Int) (d : Int) :
    pyvereanPyTransform xs d = Benchmarks.PyDivIndexing.pyTransformSpec xs d := by
  unfold pyvereanPyTransform
  split
  · rename_i hpre
    exact Benchmarks.PyDivIndexing.pyTransform_correct xs d hpre
  · rfl

@[export pyverean_reach]
def pyvereanReach (adj : Array (Array Nat)) (src dst : Nat) : Bool :=
  Benchmarks.GraphReachability.reachImpl ⟨adj⟩ src dst

end FFI.Exports
