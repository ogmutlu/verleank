# Verified Optimization Task — `numpy_verified` (`verleank`)

You are optimizing the verified implementation in `/home/oguz/mx/code/logicode/pyverean/projects/numpy_verified` while **preserving 100% of formal proofs**.
- **Editable implementation:** `rust/src/lib.rs`
- **Editable proof:** `lean/Proof.lean`
- **Locked specifications & benchmarks:** DO NOT weaken specs, `TimeM` bounds, or locked benchmark suites.

## 1. Performance Goals

- **`arange_i64`**: geomean >= `1.10x` vs SUT (must preserve `<target>_time_bound` & loop-free O(1) body!)
- **`take_wrap`**: geomean >= `0.70x` vs SUT (must preserve `<target>_time_bound` & loop-free O(1) body!)

## 2. Iterative Verified-Optimization Loop

1. **Inspect current baseline & assembly:**
   ```bash
   verleank bench /home/oguz/mx/code/logicode/pyverean/projects/numpy_verified --compare --json --asm
   ```
   Check `verified (raw)` vs `verified (wrap)` vs `SUT` to see whether time is in the kernel or Python glue.
2. **Fast hypothesis-testing cycle (safe Rust only, zero `unsafe`):**
   - Look for avoidable 64-bit `DIV`/`REM` in `--asm` (add branch fast-paths for common ranges like `[-n, n)`).
   - Look for `Vec::push` reallocation checks or branches inside hot loops (prefer pre-sized `vec![0; count]` + slice indexing so LLVM auto-vectorizes).
   - Keep loop bodies loop-free if `<target>_time_bound` is active (`time_complexity_policy`).
   - Test rapidly:
     ```bash
     verleank pbt /home/oguz/mx/code/logicode/pyverean/projects/numpy_verified
     verleank ffi /home/oguz/mx/code/logicode/pyverean/projects/numpy_verified --allow-unverified --no-pbt --native-cpu
     verleank bench /home/oguz/mx/code/logicode/pyverean/projects/numpy_verified --allow-unverified --compare --asm
     ```
3. **Lock in the winning implementation with full formal proofs:**
   ```bash
   verleank translate /home/oguz/mx/code/logicode/pyverean/projects/numpy_verified
   # Update lean/Proof.lean so all Challenge.lean theorems (and TimeM bounds) hold
   verleank ffi /home/oguz/mx/code/logicode/pyverean/projects/numpy_verified --native-cpu
   verleank audit /home/oguz/mx/code/logicode/pyverean/projects/numpy_verified
   verleank bench /home/oguz/mx/code/logicode/pyverean/projects/numpy_verified --check --save-baseline
   ```

An optimization only counts when `verleank audit` exits `0` and `verleank bench --check` exits `0` with `[VERIFIED]`.
