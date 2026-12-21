//! Verified safe-Rust drop-in replacements for buggy `numpy.take(..., mode="wrap")`
//! and `numpy.arange(..., dtype=np.int64)`.
//!
//! Zero `unsafe`, zero dependencies, single-pass O(n) loops with no hidden inner loops,
//! zero signed/unsigned overflow or float64 precision loss, and LLVM-friendly fast paths
//! (division-free `[-n, n)` wrap fast path + branch-free pre-allocated SIMD-vectorizable fill).

pub mod types;

/// Exact `u % n` via Barrett 64×64→128 reciprocal (`inv = floor(2^64 / n)` for `n >= 2`).
/// Compiles to a single `mulq` + `imulq` + `subq` + `cmov` (zero hardware `DIV` inside loops!).
#[inline(always)]
fn fast_rem_u64(u: u64, n: u64, inv: u64) -> u64 {
    if n == 1 {
        0
    } else {
        let q: u64 = (((u as u128) * (inv as u128)) / 18446744073709551616u128) as u64;
        let r: u64 = u - q * n;
        if r >= n {
            r - n
        } else {
            r
        }
    }
}

/// Verified O(indices.len()) replacement for `numpy.take(a, indices, mode="wrap")`.
///
/// Precondition (`spec/spec.py`): `a.len() > 0`.
/// Precomputes the 128-bit Barrett reciprocal `floor(2^64 / n)` once before the loop so
/// EVERY index (in-bounds, negative, wide wrap, or `i64::MIN`) wraps with ZERO hardware
/// `DIV` instructions inside the hot loop, in strictly O(indices.len()) iterations.
pub fn take_wrap(a: &[i64], indices: &[i64]) -> Vec<i64> {
    let n: usize = a.len();
    let n64: u64 = n as u64;
    let inv: u64 = if n64 > 1 {
        (18446744073709551616u128 / (n64 as u128)) as u64
    } else {
        0
    };
    let m: usize = indices.len();
    let mut out: Vec<i64> = vec![0i64; m];
    let mut k: usize = 0;
    while k < m {
        let idx: i64 = indices[k];
        let wrapped: usize = if idx >= 0 {
            let u: u64 = idx as u64;
            if u < n64 {
                u as usize
            } else {
                fast_rem_u64(u, n64, inv) as usize
            }
        } else {
            // `-(idx + 1)` never overflows even for `idx == i64::MIN` (-2^63).
            let mag: u64 = (-(idx + 1)) as u64 + 1;
            if mag <= n64 {
                (n64 - mag) as usize
            } else {
                let rem: u64 = fast_rem_u64(mag, n64, inv);
                if rem == 0 {
                    0
                } else {
                    (n64 - rem) as usize
                }
            }
        };
        out[k] = if wrapped < n { a[wrapped] } else { 0 };
        k += 1;
    }
    out
}

/// Order-preserving bijection `i64 -> u64` mapping `x` to `x + 2^63` with zero overflow.
fn i64_to_ordered_u64(x: i64) -> u64 {
    if x >= 0 {
        (x as u64) + 9223372036854775808u64
    } else {
        9223372036854775808u64 - ((-(x + 1)) as u64 + 1)
    }
}

/// Verified exact integer replacement for `numpy.arange(start, stop, step, dtype=np.int64)`.
///
/// Precondition (`spec/spec.py`): `step != 0 && arange_len(start, stop, step) <= max_len`.
/// Fixes both NumPy's `2^53 + 1` float64 precision drop AND `arange(i64::MIN, 0, i64::MIN)`
/// signed subtraction overflow, using a branch-free pre-allocated loop (`wrapping_add` is
/// provably exact for every stored element and dead on the final exit iteration) so LLVM
/// auto-vectorizes with SIMD (`vpaddq` / `vmovdqu`).
pub fn arange_i64(start: i64, stop: i64, step: i64, _max_len: usize) -> Vec<i64> {
    let count_u64: u64 = if step > 0 {
        if start >= stop {
            0
        } else {
            let dist: u64 = i64_to_ordered_u64(stop) - i64_to_ordered_u64(start);
            let abs_step: u64 = step as u64;
            1 + (dist - 1) / abs_step
        }
    } else if start <= stop {
        0
    } else {
        let dist: u64 = i64_to_ordered_u64(start) - i64_to_ordered_u64(stop);
        let abs_step: u64 = (-(step + 1)) as u64 + 1;
        1 + (dist - 1) / abs_step
    };

    let count: usize = count_u64 as usize;
    let mut out: Vec<i64> = vec![0i64; count];
    let mut cur: i64 = start;
    let mut k: usize = 0;
    while k < count {
        out[k] = cur;
        cur = cur.wrapping_add(step);
        k += 1;
    }
    out
}
