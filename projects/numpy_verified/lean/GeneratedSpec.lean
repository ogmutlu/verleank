import SpecCore

/-!
Pure mathematical specifications for verified NumPy `int64` drop-ins (`take_wrap`, `arange_i64`).

Zero NumPy or external imports — this file is the single source of truth for:
1. `verleank hunt` (bug-hunting real NumPy in `pbt/sut.py`)
2. `verleank sync` (transpiled to locked `lean/GeneratedSpec.lean` + `lean/RustBridge.lean` + `lean/TimeM.lean`)
3. `verleank ffi` (runtime precondition enforcement + Hypothesis binary PBT + counterexample replay)
4. `verleank audit` (zero-trust Lean kernel verification + `bwrap` `lake comparator` + complexity anti-cheat)
-/

set_option autoImplicit false

namespace GeneratedSpec

open SpecCore

/-- Exact worst-case loop iteration bound: O(len(indices)), defeating NumPy's O(|idx|/len(a)) hang. -/
def take_wrap_time_bound (a : Array (Int)) (indices : Array (Int)) : Int :=
  ((indices).size : Int)

def take_wrap_pre (a : Array (Int)) (_indices : Array (Int)) : Prop :=
  ((((a).size : Int)) > ((0 : Int)))

def take_wrap_post (a : Array (Int)) (indices : Array (Int)) (res : Array (Int)) : Prop :=
  ((((((res).size : Int)) = (((indices).size : Int)))) ∧ ((∀ (k : Int), (((((0 : Int)) ≤ (k))) → (((k) < (((indices).size : Int)))) → (((((if (k) < 0 then none else (res)[Int.toNat (k)]?).getD ((0 : Int)))) = (((if ((Int.fmod (((if (k) < 0 then none else (indices)[Int.toNat (k)]?).getD ((0 : Int)))) (((a).size : Int)))) < 0 then none else (a)[Int.toNat ((Int.fmod (((if (k) < 0 then none else (indices)[Int.toNat (k)]?).getD ((0 : Int)))) (((a).size : Int))))]?).getD ((0 : Int))))))))))

/-- Exact integer length of half-open arithmetic progression `[start, stop)` with non-zero `step`. -/
def arange_len (start : Int) (stop : Int) (step : Int) : Int := Id.run do
  if (decide ((step) > ((0 : Int)))) then
    if (decide ((start) ≥ (stop))) then
      return (0 : Int)
    return ((1 : Int) + (Int.fdiv (((stop - start) - (1 : Int))) (step)))
  if (decide ((step) < ((0 : Int)))) then
    if (decide ((start) ≤ (stop))) then
      return (0 : Int)
    return ((1 : Int) + (Int.fdiv (((start - stop) - (1 : Int))) ((-(step)))))
  return (0 : Int)

/-- Exact worst-case loop iteration bound: O(arange_len(start, stop, step)). -/
def arange_i64_time_bound (start : Int) (stop : Int) (step : Int) (max_len : Int) : Int :=
  (arange_len (start) (stop) (step))

def arange_i64_pre (start : Int) (stop : Int) (step : Int) (max_len : Int) : Prop :=
  ((((step) ≠ ((0 : Int)))) ∧ (((max_len) ≥ ((0 : Int)))) ∧ ((((arange_len (start) (stop) (step))) ≤ (max_len))))

def arange_i64_post (start : Int) (stop : Int) (step : Int) (_max_len : Int) (res : Array (Int)) : Prop :=
  ((((((res).size : Int)) = ((arange_len (start) (stop) (step))))) ∧ ((∀ (k : Int), (((((0 : Int)) ≤ (k))) → (((k) < (((res).size : Int)))) → (((((if (k) < 0 then none else (res)[Int.toNat (k)]?).getD ((0 : Int)))) = (((start) + (((k) * (step)))))))))))

end GeneratedSpec
