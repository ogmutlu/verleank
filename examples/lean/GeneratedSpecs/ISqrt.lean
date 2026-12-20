import SpecCore

/-!
Benchmark 1 (Python spec): Floor integer square root contract.
-/

set_option autoImplicit false

namespace GeneratedSpecs.ISqrt

open SpecCore

def isqrt_pre (n : Int) : Prop :=
  ((n) ≥ ((0 : Int)))

/-- Floor integer square root contract: r^2 <= n < (r + 1)^2. -/
def isqrt_post (n : Int) (res : Int) : Prop :=
  ((((((res) * (res))) ≤ (n))) ∧ (((n) < (((((res) + ((1 : Int)))) * (((res) + ((1 : Int)))))))))

end GeneratedSpecs.ISqrt
