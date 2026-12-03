import Std.WP

/-!
# Benchmark 4: Prefix Sums & Sliding-Window Max Sum — Fast `O(n)` Implementations

Linear-time running-sum prefix scan and `O(n)` sliding-window max sum using native
`do`-notation and single-owner `Array` updates.
-/

set_option experimental.intrinsic true

namespace Benchmarks.PrefixSums

/-- `O(n)` running-sum implementation of prefix sums. -/
def prefixSumsImplM (a : Array Int) : Id (Array Int) := do
  let mut out := Array.mkEmpty (a.size + 1)
  let mut acc : Int := 0
  out := out.push 0
  let mut i := 0
  while i < a.size
    decreasing a.size - i
  do
    if h : i < a.size then
      acc := acc + a[i]
      out := out.push acc
    i := i + 1
  return out

/-- Pure entry point for `O(n)` prefix sums. -/
def prefixSumsImpl (a : Array Int) : Array Int :=
  (prefixSumsImplM a).run

/-- Compute the initial window sum `a[0] + ... + a[k - 1]` in `O(k)` time. -/
def initWindowSumM (a : Array Int) (k : Nat) : Id Int := do
  let mut s : Int := 0
  let mut j := 0
  while j < k
    decreasing k - j
  do
    if h : j < a.size then
      s := s + a[j]
    j := j + 1
  return s

/-- `O(n)` sliding-window max sum over all contiguous subarrays of length `k`. -/
def maxWindowSumImplM (a : Array Int) (k : Nat) : Id (Option Int) := do
  if k == 0 || a.size < k then
    return none
  let mut win ← initWindowSumM a k
  let mut best := win
  let numWin := a.size - k + 1
  let mut i := 1
  while i < numWin
    decreasing numWin - i
  do
    if h : i - 1 < a.size ∧ i + k - 1 < a.size then
      win := win + a[i + k - 1] - a[i - 1]
      best := max best win
    i := i + 1
  return some best

/-- Pure entry point for `O(n)` sliding-window max sum. -/
def maxWindowSumImpl (a : Array Int) (k : Nat) : Option Int :=
  (maxWindowSumImplM a k).run

end Benchmarks.PrefixSums
