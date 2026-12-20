//! Safe-Rust implementation of `rust_isqrt`, verified with Charon + Aeneas (`verleank`).
//!
//! Allowed: safe Rust inside the Aeneas subset (no `unsafe`, FFI, `build.rs`, proc-macros, or `cfg`
//! tricks). Run `verleank translate` after every edit to refresh the Lean model in `lean/RustIsqrt/`.

pub mod types;

use crate::types::SqrtRem;

/// Integer square root: the largest `r` with `r * r <= n` (overflow-free binary search).
pub fn isqrt(n: u64) -> u64 {
    let mut lo: u64 = 0;
    let mut hi: u64 = 4294967296;
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if mid * mid <= n {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Replace `*x` by its integer square root (exercises `&mut` translation).
pub fn isqrt_in_place(x: &mut u64) {
    *x = isqrt(*x);
}

/// Integer square root with remainder (exercises a locked `struct` from `types.rs`).
pub fn isqrt_rem(n: u64) -> SqrtRem {
    let root = isqrt(n);
    SqrtRem {
        root,
        rem: n - root * root,
    }
}
