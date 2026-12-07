import FFI.Codec
import SpecCore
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
# Benchmarks.FFIExports — Verified `@[export]` Single-`bytes` Wrappers for All 6 Example Benchmarks

Exposes the kernel-verified implementations from `Benchmarks.*` via Lean `@[export]`
`ByteArray -> ByteArray` symbols backed by `FFI.Codec` so `pyspec.ffi_gen` can link them
through the minimal single-`bytes` `<Python.h>` C runtime.
-/

namespace Benchmarks.FFIExports

/-- Fast-path wrapper for `PyDivIndexing`: dispatches to the verified unboxed `UInt64` kernel
whenever `pyTransformPre` holds, and preserves exact total `pyTransformSpec` semantics on all
remaining inputs (negative values, empty list -> `none`, `d = 0` -> `none`). -/
def verleankPyTransform (xs : Array Int) (d : Int) : Option (Array Int) :=
  if Benchmarks.PyDivIndexing.pyTransformPre xs d then
    some (Benchmarks.PyDivIndexing.fastTransformImpl xs d)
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

@[export verleank_isqrt]
def verleankIsqrt (req : ByteArray) : ByteArray :=
  FFI.Codec.dispatch req (fun c => do
    let (n, c) ← FFI.Codec.decNat c
    FFI.Codec.ensureEOF c
    pure (FFI.Codec.encOk (FFI.Codec.encNat ByteArray.empty (Benchmarks.ISqrt.isqrtImpl n))))

@[export verleank_binary_search]
def verleankBinarySearch (req : ByteArray) : ByteArray :=
  FFI.Codec.dispatch req (fun c => do
    let (a, c) ← FFI.Codec.decArrayInt c
    let (target, c) ← FFI.Codec.decInt c
    FFI.Codec.ensureEOF c
    if SpecCore.Sorted a then
      pure (FFI.Codec.encOk
        (FFI.Codec.encOption FFI.Codec.encNat ByteArray.empty
          (Benchmarks.BinarySearch.binarySearchImpl a target)))
    else
      pure (FFI.Codec.encErr 3))

@[export verleank_sort]
def verleankSort (req : ByteArray) : ByteArray :=
  FFI.Codec.dispatch req (fun c => do
    let (a, c) ← FFI.Codec.decArrayInt c
    FFI.Codec.ensureEOF c
    pure (FFI.Codec.encOk (FFI.Codec.encArrayInt ByteArray.empty (Benchmarks.Sort.sortImpl a))))

@[export verleank_prefix_sums]
def verleankPrefixSums (req : ByteArray) : ByteArray :=
  FFI.Codec.dispatch req (fun c => do
    let (a, c) ← FFI.Codec.decArrayInt c
    FFI.Codec.ensureEOF c
    pure (FFI.Codec.encOk
      (FFI.Codec.encArrayInt ByteArray.empty (Benchmarks.PrefixSums.prefixSumsImpl a))))

@[export verleank_max_window_sum]
def verleankMaxWindowSum (req : ByteArray) : ByteArray :=
  FFI.Codec.dispatch req (fun c => do
    let (a, c) ← FFI.Codec.decArrayInt c
    let (k, c) ← FFI.Codec.decNat c
    FFI.Codec.ensureEOF c
    pure (FFI.Codec.encOk
      (FFI.Codec.encOption FFI.Codec.encInt ByteArray.empty
        (Benchmarks.PrefixSums.maxWindowSumImpl a k))))

@[export verleank_py_transform]
def verleankPyTransformExport (req : ByteArray) : ByteArray :=
  FFI.Codec.dispatch req (fun c => do
    let (xs, c) ← FFI.Codec.decArrayInt c
    let (d, c) ← FFI.Codec.decInt c
    FFI.Codec.ensureEOF c
    pure (FFI.Codec.encOk
      (FFI.Codec.encOption FFI.Codec.encArrayInt ByteArray.empty
        (verleankPyTransform xs d))))

@[export verleank_reach]
def verleankReach (req : ByteArray) : ByteArray :=
  FFI.Codec.dispatch req (fun c => do
    let (adj, c) ← FFI.Codec.decGraph c
    let (src, c) ← FFI.Codec.decNat c
    let (dst, c) ← FFI.Codec.decNat c
    FFI.Codec.ensureEOF c
    pure (FFI.Codec.encOk
      (FFI.Codec.encBool ByteArray.empty (Benchmarks.GraphReachability.reachImpl ⟨adj⟩ src dst))))

end Benchmarks.FFIExports
