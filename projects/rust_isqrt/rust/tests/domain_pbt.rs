//! Domain-specific property tests for `rust_isqrt` (user/agent-owned; never overwritten by `verleank`).
//!
//! Add hand-written properties, edge cases, and mutant-rejection tests here. Implement
//! `common::Arbitrary` for your own types in `tests/common/mod.rs`. `verleank pbt` and
//! `verleank audit` run every test under `rust/tests/` with `cargo test`.

mod common;

use common::{Arbitrary, Rng};
use rust_isqrt::types::SqrtRem;

fn is_isqrt(n: u64, r: u64) -> bool {
    let (n, r) = (n as u128, r as u128);
    r * r <= n && n < (r + 1) * (r + 1)
}

#[test]
fn isqrt_is_floor_sqrt() {
    let mut rng = Rng::new(common::SEED);
    for _ in 0..common::CASES {
        let n = u64::arbitrary(&mut rng);
        let r = rust_isqrt::isqrt(n);
        assert!(is_isqrt(n, r), "isqrt({n}) = {r}");
    }
}

#[test]
fn isqrt_boundaries() {
    for (n, expected) in [
        (0u64, 0u64),
        (1, 1),
        (3, 1),
        (4, 2),
        (u64::MAX, 4294967295),
        (4294967295 * 4294967295, 4294967295),
        (4294967295 * 4294967295 - 1, 4294967294),
    ] {
        assert_eq!(rust_isqrt::isqrt(n), expected, "isqrt({n})");
    }
}

#[test]
fn isqrt_in_place_matches_isqrt() {
    let mut rng = Rng::new(common::SEED ^ 1);
    for _ in 0..common::CASES {
        let n = u64::arbitrary(&mut rng);
        let mut x = n;
        rust_isqrt::isqrt_in_place(&mut x);
        assert_eq!(x, rust_isqrt::isqrt(n));
    }
}

#[test]
fn isqrt_rem_is_exact() {
    let mut rng = Rng::new(common::SEED ^ 2);
    for _ in 0..common::CASES {
        let n = u64::arbitrary(&mut rng);
        let SqrtRem { root, rem } = rust_isqrt::isqrt_rem(n);
        assert!(is_isqrt(n, root), "isqrt_rem({n}).root = {root}");
        assert_eq!(root as u128 * root as u128 + rem as u128, n as u128);
    }
}

/// Mutant rejection: an off-by-one result must violate the property.
#[test]
fn off_by_one_mutant_is_rejected() {
    assert!(!is_isqrt(16, 3));
    assert!(!is_isqrt(15, 4));
}
