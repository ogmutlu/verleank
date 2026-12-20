//! Shared data types for `rust_isqrt` (LOCKED by `verleank sync`).
//!
//! Every `struct` / `enum` a specification mentions must live here (or in `spec.rs`), never in
//! agent-editable `lib.rs`.

/// Integer square root together with its remainder: `root * root + rem == n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SqrtRem {
    pub root: u64,
    pub rem: u64,
}
