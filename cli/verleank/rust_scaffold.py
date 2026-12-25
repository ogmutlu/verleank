"""Scaffolding (`init`), synchronization (`sync`), and re-translation (`translate`) for Rust + Aeneas projects.

Workflows (`verleank init --impl rust`):
- `--spec lean`  : locked `lean/Spec.lean` (`Spec.<t>_post` / `Spec.<t>_pre` / `Spec.<name>_prop`
  over `Aeneas.Std` types) + safe Rust in `rust/src/lib.rs` (or a pre-existing crate with `--lock-impl`).
- `--spec rust`  : locked executable `rust/src/spec.rs` (`<t>_post` / `<t>_spec` / `<t>_pre`),
  with `--spec-mode direct` (default), `idiomatic`, or `extend`.
- `--spec python`: locked `spec/spec.py` bridged via `RustBridge`, with `--spec-mode idiomatic`
  (default), `extend`, or `direct`.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

from pyspec.transpiler import transpile_file_split
from verleank.aeneas import (
    LOCKED_RUST_SOURCES,
    AeneasError,
    AeneasToolchain,
    RustSignature,
    TranslationReport,
    compare_translation,
    diff_locked_decls,
    extract_decl_sources,
    extract_locked_decl_hashes,
    lean_type_to_rust_type,
    pascal_case,
    project_rust_bridge_lean,
    resolve_aeneas_toolchain,
    rust_bridge_expr,
    rust_crate_name,
    translate_rust_crate,
    write_aeneas_lake_config,
)
from verleank.analyze import (
    AnalysisError,
    AnalysisResult,
    analyze_python_spec,
    analyze_rust_project,
    check_locked_spec_closure,
    inspect_rust_lean_env,
)
from verleank.manifest import (
    LockState,
    ProjectManifest,
    SpecLang,
    SpecMode,
    TargetSpec,
    TranspilerMode,
    load_locks,
    load_manifest,
    manifest_path,
    save_locks,
    save_manifest,
    sha256_file,
    validate_project_config,
)
from verleank.prompt_gen import write_agent_prompt
from verleank.rust_types import RustAdt, RustAdts, RustCtor, RustType, RustTypeError, parse_rust_type
from verleank.scaffold import (
    _STARTER_PYTHON_SPEC,
    AUTOGEN_PY_HEADER,
    PLACEHOLDER_MARKER,
    SyncReport,
    _lean_args,
    _lean_binders,
    _render_python_pbt,
    _set_writable,
    _write_if_missing_or_marker,
    _write_locked,
    has_scaffold_marker,
    render_playground_py,
    resolve_transpiler_backend,
)
from verleank.scanner import strip_rust_comments_and_strings, validate_rust_crate_policy
from verleank.time_spec import generate_timed_funs_lean, render_time_m_lean

RUST_AUTOGEN_HEADER = "// verleank:autogen (remove this line to preserve manual edits on `verleank sync`)"
RUST_STUB_MARKER = "todo!()"

# Lean library / module names a translated crate namespace must not collide with.
_RESERVED_NAMESPACES: frozenset[str] = frozenset(
    {
        "Spec",
        "Challenge",
        "Proof",
        "Aeneas",
        "Lean",
        "Std",
        "Init",
        "Mathlib",
        "Batteries",
        "Qq",
        "Aesop",
        "Plausible",
        "ProofWidgets",
        "ImportGraph",
        "LeanSearchClient",
        "Cli",
    }
)


def rust_namespace_for(crate_name: str) -> str:
    """Lean namespace / module directory for a crate (`rust_isqrt` -> `RustIsqrt`)."""
    ns = pascal_case(crate_name)
    return f"{ns}Crate" if ns in _RESERVED_NAMESPACES else ns


# ---------------------------------------------------------------------------
# Starter templates
# ---------------------------------------------------------------------------

_STARTER_CARGO_TOML = """[package]
name = "{crate}"
version = "0.1.0"
edition = "2021"

[lib]
path = "src/lib.rs"

[dependencies]
"""

_STARTER_TYPES_RS = """//! Shared data types for `{name}` (LOCKED by `verleank sync`).
//!
//! Every `struct` / `enum` a specification mentions must live here (or in `spec.rs`), never in
//! agent-editable `lib.rs`.
"""

_STARTER_ISQRT_IMPL = """    let mut lo: u64 = 0;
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
"""

_STARTER_ISQRT_STUB = """    let _ = n;
    todo!()
"""

_STARTER_LIB_RS = """//! Safe-Rust implementation of `{name}`, verified with Charon + Aeneas (`verleank`).
//!
//! Allowed: safe Rust inside the Aeneas subset (no `unsafe`, FFI, `build.rs`, proc-macros, or `cfg`
//! tricks). Run `verleank translate` after every edit to refresh the Lean model in `lean/{ns}/`.

{mods}
/// Integer square root: the largest `r` with `r * r <= n`.
pub fn isqrt(n: u64) -> u64 {{
{body}}}
"""

_STARTER_SPEC_RS = """//! Executable Rust specification for `{name}` (LOCKED by `verleank sync`).
//!
//! Conventions for a target `pub fn <t>(args...) -> T` implemented in `lib.rs`:
//! - `pub fn <t>_post(args..., res: &T) -> bool` : postcondition every result must satisfy;
//! - `pub fn <t>_spec(args...) -> T`             : reference implementation (`<t>` must agree with it);
//! - `pub fn <t>_pre(args...) -> bool`           : optional precondition.
//! Specifications are translated by Charon + Aeneas too, so they must stay inside safe Rust and
//! must not panic or overflow wherever the precondition holds.

/// `res` is the integer square root of `n` (overflow-free formulation).
pub fn isqrt_post(n: u64, res: &u64) -> bool {{
    let r = *res;
    r <= 4294967295 && r * r <= n && (r == 4294967295 || (r + 1) * (r + 1) > n)
}}
"""

_STARTER_LEAN_SPEC = """import Aeneas
import {ns}.Types

/-!
Ground-truth Lean 4 specification for `{name}` (LOCKED by `verleank sync`).

Conventions for a target `pub fn <t>(args...) -> T` implemented in `rust/src/lib.rs`
(translated to `{ns}.<t> : args... → Result T`):
- `def <t>_post (args...) (res : T) : Prop` : postcondition (required);
- `def <t>_pre (args...) : Prop`            : optional precondition.
Use `Aeneas.Std` machine types (`U64`, `I32`, `Usize`, `Slice T`, `alloc.vec.Vec T`, ...) exactly as
they appear in `lean/{ns}/Funs.lean`; shared `struct`s / `enum`s belong in locked `rust/src/types.rs`.
-/

open Aeneas Aeneas.Std Result

namespace Spec

{body}

end Spec
"""

_STARTER_LEAN_SPEC_ISQRT = """/-- `res` is the integer square root of `n`. -/
def isqrt_post (n : U64) (res : U64) : Prop :=
  res.val * res.val ≤ n.val ∧ n.val < (res.val + 1) * (res.val + 1)"""

_STARTER_LEAN_SPEC_ISQRT_WITH_PRE = """/-- Every `U64` is non-negative (satisfies Python's `n >= 0` precondition). -/
def isqrt_pre (_n : U64) : Prop := True

/-- `res` is the integer square root of `n`. -/
def isqrt_post (n : U64) (res : U64) : Prop :=
  res.val * res.val ≤ n.val ∧ n.val < (res.val + 1) * (res.val + 1)"""

_STARTER_LEAN_SPEC_EMPTY = """-- Declare `def <target>_post (args...) (res : T) : Prop := ...` for every crate-root
-- function of `rust/src/lib.rs` you want verified, then run `verleank sync`."""

_PBT_COMMON_RS = """//! Dependency-free property-testing support for `verleank` Rust projects (user-owned; edit freely).
//!
//! `Rng` is a deterministic SplitMix64 generator and `Arbitrary` produces boundary-biased values,
//! so `cargo test` needs no external crates and no network access.
#![allow(dead_code)]

/// Number of random cases each property checks.
pub const CASES: usize = 512;
/// Fixed seed: failures are reproducible bit-for-bit.
pub const SEED: u64 = 0x5EED_CAFE_F00D_D00D;

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform value in `0..bound` (`0` when `bound == 0`).
    pub fn below(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            0
        } else {
            self.next_u64() % bound
        }
    }

    fn next_u128(&mut self) -> u128 {
        ((self.next_u64() as u128) << 64) | (self.next_u64() as u128)
    }
}

pub trait Arbitrary: Sized {
    fn arbitrary(rng: &mut Rng) -> Self;
}

macro_rules! arbitrary_int {
    ($($t:ty),* $(,)?) => {$(
        impl Arbitrary for $t {
            fn arbitrary(rng: &mut Rng) -> Self {
                match rng.below(10) {
                    0 => 0,
                    1 => 1,
                    2 => <$t>::MAX,
                    3 => <$t>::MIN,
                    4 => <$t>::MAX - 1,
                    5 | 6 | 7 => rng.below(64) as $t,
                    _ => rng.next_u128() as $t,
                }
            }
        }
    )*};
}

arbitrary_int!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

impl Arbitrary for bool {
    fn arbitrary(rng: &mut Rng) -> Self {
        rng.below(2) == 1
    }
}

impl Arbitrary for () {
    fn arbitrary(_rng: &mut Rng) -> Self {}
}

impl Arbitrary for char {
    fn arbitrary(rng: &mut Rng) -> Self {
        char::from_u32(rng.below(0x80) as u32).unwrap_or('a')
    }
}

impl Arbitrary for String {
    fn arbitrary(rng: &mut Rng) -> Self {
        let len = rng.below(9) as usize;
        (0..len).map(|_| char::arbitrary(rng)).collect()
    }
}

impl<T: Arbitrary> Arbitrary for Vec<T> {
    fn arbitrary(rng: &mut Rng) -> Self {
        let len = rng.below(9) as usize;
        (0..len).map(|_| T::arbitrary(rng)).collect()
    }
}

impl<T: Arbitrary> Arbitrary for Option<T> {
    fn arbitrary(rng: &mut Rng) -> Self {
        if rng.below(4) == 0 {
            None
        } else {
            Some(T::arbitrary(rng))
        }
    }
}

impl<T: Arbitrary, const N: usize> Arbitrary for [T; N] {
    fn arbitrary(rng: &mut Rng) -> Self {
        core::array::from_fn(|_| T::arbitrary(rng))
    }
}

macro_rules! arbitrary_tuple {
    ($($name:ident),+) => {
        impl<$($name: Arbitrary),+> Arbitrary for ($($name,)+) {
            fn arbitrary(rng: &mut Rng) -> Self {
                ($($name::arbitrary(rng),)+)
            }
        }
    };
}

arbitrary_tuple!(A);
arbitrary_tuple!(A, B);
arbitrary_tuple!(A, B, C);
arbitrary_tuple!(A, B, C, D);
"""

_DOMAIN_PBT_HEADER = """//! Domain-specific property tests for `{name}` (user/agent-owned; never overwritten by `verleank`).
//!
//! Add hand-written properties, edge cases, and mutant-rejection tests here. Implement
//! `common::Arbitrary` for your own types in `tests/common/mod.rs`. `verleank pbt` and
//! `verleank audit` run every test under `rust/tests/` with `cargo test`.

mod common;

use common::{{Arbitrary, Rng}};
"""

_DOMAIN_PBT_ISQRT = """
#[test]
fn isqrt_is_floor_sqrt() {{
    let mut rng = Rng::new(common::SEED);
    for _ in 0..common::CASES {{
        let n = u64::arbitrary(&mut rng);
        let r = {crate}::isqrt(n) as u128;
        assert!(r * r <= n as u128 && (n as u128) < (r + 1) * (r + 1), "isqrt({{n}}) = {{r}}");
    }}
}}
"""

_DOMAIN_PBT_EMPTY = """
#[test]
fn rng_is_deterministic() {
    let mut a = Rng::new(common::SEED);
    let mut b = Rng::new(common::SEED);
    for _ in 0..16 {
        assert_eq!(u64::arbitrary(&mut a), u64::arbitrary(&mut b));
    }
}
"""


# ---------------------------------------------------------------------------
# Theorem statements shared by `Challenge.lean`, the `Proof.lean` starter, and the prompt
# ---------------------------------------------------------------------------


def _spec_prefix(manifest: ProjectManifest) -> str:
    if manifest.uses_spec_lean:
        return "Spec."
    if manifest.spec_lang == "python":
        return "GeneratedSpec."
    return f"{manifest.rust_namespace}.spec."


def _app(head: str, args: list[str]) -> str:
    return " ".join([head, *args])


def _python_spec_bridged_args(t: TargetSpec) -> list[str]:
    return [
        rust_bridge_expr(r_ty, s_ty, name)
        for (name, r_ty), (_, s_ty) in zip(t.lean_params, t.spec_lean_params, strict=True)
    ]


def _python_spec_bridged_res(t: TargetSpec, expr: str = "res") -> str:
    return rust_bridge_expr(t.lean_ret_type, t.spec_lean_ret_type, expr)


def rust_theorem_binders(manifest: ProjectManifest, t: TargetSpec) -> str:
    """Binder list of `<t>_correct` (arguments + optional precondition hypothesis)."""
    use_bridged = manifest.spec_lang == "python" and manifest.is_direct
    use_rust_spec_pre = manifest.spec_lang == "rust" and manifest.is_direct
    args = _python_spec_bridged_args(t) if use_bridged else [n for n, _ in t.lean_params]
    binders = _lean_binders(t.lean_params)
    if t.has_pre:
        pre_call = _app(f"{_spec_prefix(manifest)}{t.name}_pre", args)
        hyp = f"(h_pre : {pre_call} = ok true)" if use_rust_spec_pre else f"(h_pre : {pre_call})"
        binders = f"{binders} {hyp}".strip()
    return binders


def rust_theorem_statement(manifest: ProjectManifest, t: TargetSpec) -> str:
    """Conclusion of `<t>_correct` as an Aeneas total-correctness triple."""
    ns = manifest.rust_namespace
    prefix = _spec_prefix(manifest)
    raw_args = [n for n, _ in t.lean_params]
    impl_call = _app(f"{ns}.{t.name}", raw_args)
    if manifest.uses_spec_lean:
        return f"{impl_call} ⦃ res => {_app(f'Spec.{t.name}_post', [*raw_args, 'res'])} ⦄"
    if manifest.spec_lang == "python":
        b_args = _python_spec_bridged_args(t)
        b_res = _python_spec_bridged_res(t, "res")
        if t.has_post:
            return f"{impl_call} ⦃ res => {_app(f'{prefix}{t.name}_post', [*b_args, b_res])} ⦄"
        return f"{impl_call} ⦃ res => {b_res} = {_app(f'{prefix}{t.name}_spec', b_args)} ⦄"
    if t.has_post:
        post_call = _app(f"{prefix}{t.name}_post", [*raw_args, "res"])
        return f"{impl_call} ⦃ res => {post_call} ⦃ holds => holds = true ⦄ ⦄"
    spec_call = _app(f"{prefix}{t.name}_spec", raw_args)
    return f"{spec_call} ⦃ expected => {impl_call} ⦃ res => res = expected ⦄ ⦄"


def rust_time_theorem_statement(manifest: ProjectManifest, t: TargetSpec) -> str:
    """Conclusion of `<t>_time_bound` as an Aeneas WP triple over `TimedFuns` + `TimeM`."""
    ns = manifest.rust_namespace
    raw_args = [n for n, _ in t.lean_params]
    if manifest.spec_lang == "python" and manifest.is_direct:
        b_args = _python_spec_bridged_args(t)
        bound = f"({_app(f'GeneratedSpec.{t.name}_time_bound', b_args)}).toNat"
    else:
        bound = _app(f"Spec.{t.name}_time_bound", raw_args)
    call = _app(f"{ns}.Timed.{t.name}", [f"({bound} + 1)", *raw_args])
    return f"{call} ⦃ tm => tm.time ≤ {bound} ⦄"


def _lean_imports(manifest: ProjectManifest) -> list[str]:
    ns = manifest.rust_namespace
    imports = ["import Aeneas", f"import {ns}.Types", f"import {ns}.Funs"]
    if manifest.has_user_locked_spec_lean:
        imports.append("import Spec")
    if manifest.spec_lang == "python":
        if manifest.has_types:
            imports.append("import GeneratedTypes")
        imports.extend(["import GeneratedSpec", "import RustBridge"])
    if manifest.has_time_bounds:
        imports.extend(["import TimeM", "import TimedFuns"])
    return imports


def _render_theorem(manifest: ProjectManifest, t: TargetSpec) -> list[str]:
    binders = rust_theorem_binders(manifest, t)
    head = f"theorem {t.name}_correct {binders}".rstrip()
    return [f"{head} :", f"    {rust_theorem_statement(manifest, t)} := by", "  sorry"]


def _render_time_theorem(manifest: ProjectManifest, t: TargetSpec) -> list[str]:
    binders = rust_theorem_binders(manifest, t)
    head = f"theorem {t.name}_time_bound {binders}".rstrip()
    return [f"{head} :", f"    {rust_time_theorem_statement(manifest, t)} := by", "  sorry"]


def rust_challenge_def_names(manifest: ProjectManifest) -> list[str]:
    """Definition names checked by `lake comparator` (only when `Spec.lean` is agent-authored `idiomatic`)."""
    if not manifest.is_idiomatic:
        return []
    defs: list[str] = []
    for t in manifest.targets:
        if t.has_pre:
            defs.append(f"Spec.{t.name}_pre")
        if t.has_post or t.body == "executable":
            defs.append(f"Spec.{t.name}_post")
        if t.has_time_bound:
            defs.append(f"Spec.{t.name}_time_bound")
    return defs


def rust_spec_equiv_obligations(manifest: ProjectManifest) -> list[tuple[str, str, str, str]]:
    """Return `(thm_name, binders, statement, apply_args)` for `SpecEquiv.*` (`idiomatic` or `extend`)."""
    mode = manifest.effective_spec_mode
    if mode not in ("idiomatic", "extend"):
        return []
    ns = manifest.rust_namespace
    out: list[tuple[str, str, str, str]] = []
    for t in manifest.targets:
        if not t.has_spec_equiv_for(mode):
            continue
        raw_params = t.lean_params
        raw_ret = t.lean_ret_type
        binders = _lean_binders(raw_params)
        raw_args_list = [n for n, _ in raw_params]
        raw_args = _lean_args(raw_params)

        if manifest.spec_lang == "python":
            b_args = _python_spec_bridged_args(t)
            b_res = _python_spec_bridged_res(t, "res")
            if mode == "extend":
                if t.source_has_pre:
                    out.append(
                        (
                            f"{t.name}_pre_implies",
                            binders,
                            f"{_app(f'GeneratedSpec.{t.name}_pre', b_args)} → {_app(f'Spec.{t.name}_pre', raw_args_list)}",
                            raw_args,
                        )
                    )
                if t.source_has_pre:
                    pre_hyp = f" (h_pre : {_app(f'GeneratedSpec.{t.name}_pre', b_args)})"
                    pre_arg = " h_pre"
                elif t.has_pre:
                    pre_hyp = f" (h_pre : {_app(f'Spec.{t.name}_pre', raw_args_list)})"
                    pre_arg = " h_pre"
                else:
                    pre_hyp = ""
                    pre_arg = ""
                if t.source_has_post:
                    out.append(
                        (
                            f"{t.name}_post_implies",
                            f"{binders} (res : {raw_ret}){pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_post', [*raw_args_list, 'res'])} → "
                            f"{_app(f'GeneratedSpec.{t.name}_post', [*b_args, b_res])}",
                            f"{raw_args} res{pre_arg}".strip(),
                        )
                    )
                elif t.body == "executable":
                    out.append(
                        (
                            f"{t.name}_post_implies",
                            f"{binders} (res : {raw_ret}){pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_post', [*raw_args_list, 'res'])} → "
                            f"{b_res} = {_app(f'GeneratedSpec.{t.name}_spec', b_args)}",
                            f"{raw_args} res{pre_arg}".strip(),
                        )
                    )
                if t.source_has_time_bound:
                    out.append(
                        (
                            f"{t.name}_time_bound_implies",
                            f"{binders}{pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_time_bound', raw_args_list)} ≤ "
                            f"({_app(f'GeneratedSpec.{t.name}_time_bound', b_args)}).toNat",
                            f"{raw_args}{pre_arg}".strip(),
                        )
                    )
            else:
                pre_hyp = f" (h_pre : {_app(f'Spec.{t.name}_pre', raw_args_list)})" if t.has_pre else ""
                pre_arg = " h_pre" if t.has_pre else ""
                if t.has_pre:
                    out.append(
                        (
                            f"{t.name}_pre_equiv",
                            binders,
                            f"{_app(f'Spec.{t.name}_pre', raw_args_list)} ↔ {_app(f'GeneratedSpec.{t.name}_pre', b_args)}",
                            raw_args,
                        )
                    )
                if t.has_post:
                    out.append(
                        (
                            f"{t.name}_post_equiv",
                            f"{binders} (res : {raw_ret}){pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_post', [*raw_args_list, 'res'])} ↔ "
                            f"{_app(f'GeneratedSpec.{t.name}_post', [*b_args, b_res])}",
                            f"{raw_args} res{pre_arg}".strip(),
                        )
                    )
                elif t.body == "executable":
                    out.append(
                        (
                            f"{t.name}_post_equiv",
                            f"{binders} (res : {raw_ret}){pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_post', [*raw_args_list, 'res'])} ↔ "
                            f"{b_res} = {_app(f'GeneratedSpec.{t.name}_spec', b_args)}",
                            f"{raw_args} res{pre_arg}".strip(),
                        )
                    )
                if t.has_time_bound:
                    out.append(
                        (
                            f"{t.name}_time_bound_equiv",
                            f"{binders}{pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_time_bound', raw_args_list)} = "
                            f"({_app(f'GeneratedSpec.{t.name}_time_bound', b_args)}).toNat",
                            f"{raw_args}{pre_arg}".strip(),
                        )
                    )
        elif manifest.spec_lang == "rust":
            rs_prefix = f"{ns}.spec."
            if mode == "extend":
                if t.source_has_pre:
                    out.append(
                        (
                            f"{t.name}_pre_implies",
                            binders,
                            f"{_app(f'{rs_prefix}{t.name}_pre', raw_args_list)} = ok true → "
                            f"{_app(f'Spec.{t.name}_pre', raw_args_list)}",
                            raw_args,
                        )
                    )
                if t.source_has_pre:
                    pre_hyp = f" (h_pre : {_app(f'{rs_prefix}{t.name}_pre', raw_args_list)} = ok true)"
                    pre_arg = " h_pre"
                elif t.has_pre:
                    pre_hyp = f" (h_pre : {_app(f'Spec.{t.name}_pre', raw_args_list)})"
                    pre_arg = " h_pre"
                else:
                    pre_hyp = ""
                    pre_arg = ""
                if t.source_has_post:
                    out.append(
                        (
                            f"{t.name}_post_implies",
                            f"{binders} (res : {raw_ret}){pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_post', [*raw_args_list, 'res'])} → "
                            f"{_app(f'{rs_prefix}{t.name}_post', [*raw_args_list, 'res'])} ⦃ holds => holds = true ⦄",
                            f"{raw_args} res{pre_arg}".strip(),
                        )
                    )
                elif t.body == "executable":
                    out.append(
                        (
                            f"{t.name}_post_implies",
                            f"{binders} (res : {raw_ret}){pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_post', [*raw_args_list, 'res'])} → "
                            f"{_app(f'{rs_prefix}{t.name}_spec', raw_args_list)} ⦃ expected => res = expected ⦄",
                            f"{raw_args} res{pre_arg}".strip(),
                        )
                    )
            else:
                pre_hyp = f" (h_pre : {_app(f'Spec.{t.name}_pre', raw_args_list)})" if t.has_pre else ""
                pre_arg = " h_pre" if t.has_pre else ""
                if t.has_pre:
                    out.append(
                        (
                            f"{t.name}_pre_equiv",
                            binders,
                            f"{_app(f'Spec.{t.name}_pre', raw_args_list)} ↔ "
                            f"{_app(f'{rs_prefix}{t.name}_pre', raw_args_list)} = ok true",
                            raw_args,
                        )
                    )
                if t.has_post:
                    out.append(
                        (
                            f"{t.name}_post_equiv",
                            f"{binders} (res : {raw_ret}){pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_post', [*raw_args_list, 'res'])} ↔ "
                            f"{_app(f'{rs_prefix}{t.name}_post', [*raw_args_list, 'res'])} ⦃ holds => holds = true ⦄",
                            f"{raw_args} res{pre_arg}".strip(),
                        )
                    )
                elif t.body == "executable":
                    out.append(
                        (
                            f"{t.name}_post_equiv",
                            f"{binders} (res : {raw_ret}){pre_hyp}".strip(),
                            f"{_app(f'Spec.{t.name}_post', [*raw_args_list, 'res'])} ↔ "
                            f"{_app(f'{rs_prefix}{t.name}_spec', raw_args_list)} ⦃ expected => res = expected ⦄",
                            f"{raw_args} res{pre_arg}".strip(),
                        )
                    )
    return out


def render_rust_idiomatic_spec_stub(manifest: ProjectManifest) -> str:
    """Starter `lean/Spec.lean` in Aeneas types for `--impl rust --spec-mode idiomatic`."""
    ns = manifest.rust_namespace
    imports = ["import Aeneas", f"import {ns}.Types"]
    if manifest.spec_lang == "python" and manifest.has_types:
        imports.append("import GeneratedTypes")
    equiv_target = (
        "`Spec.* ↔ GeneratedSpec.*` via `RustBridge`"
        if manifest.spec_lang == "python"
        else f"`Spec.* ↔ {ns}.spec.*`"
    )
    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "-- Add minimal `SpecCore.*` imports (e.g. `import SpecCore.Order`) only when needed.",
        "",
        "/-!",
        "Idiomatic, human-auditable Lean 4 specification in Aeneas types (AGENT-OWNED).",
        f"Do NOT import `GeneratedSpec`, `RustBridge`, `{ns}.Funs`, `TimedFuns`, `TimeM`, `SpecEquiv`, or `Proof`.",
        f"Put equivalence proofs ({equiv_target}) in `SpecEquiv.lean`.",
        "Remove the `-- verleank:placeholder` header once completed.",
        "-/",
        "",
        "open Aeneas Aeneas.Std",
        "",
        "namespace Spec",
        "",
    ]
    if manifest.spec_lang == "python" and manifest.has_types:
        lines.append("open GeneratedTypes")
        lines.append("")
    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        ret_ty = t.lean_ret_type
        if t.has_pre:
            sig = f"{binders} : Prop" if binders else ": Prop"
            lines.append(f"def {t.name}_pre {sig} := sorry")
            lines.append("")
        if t.has_post or t.body == "executable":
            post_binders = f"{binders} (res : {ret_ty})".strip()
            lines.append(f"def {t.name}_post {post_binders} : Prop := sorry")
            lines.append("")
        if t.has_time_bound:
            sig = f"{binders} : Nat" if binders else ": Nat"
            lines.append(f"def {t.name}_time_bound {sig} := sorry")
            lines.append("")
    lines.append("end Spec")
    lines.append("")
    return "\n".join(lines)


def render_rust_spec_equiv_stub(manifest: ProjectManifest) -> str:
    """Starter `lean/SpecEquiv.lean` proving `Spec.* ↔ / →` primary spec."""
    ns = manifest.rust_namespace
    imports = ["import Aeneas", f"import {ns}.Types"]
    if manifest.spec_lang == "rust":
        imports.append(f"import {ns}.Funs")
    elif manifest.spec_lang == "python":
        if manifest.has_types:
            imports.append("import GeneratedTypes")
        imports.extend(["import GeneratedSpec", "import RustBridge"])
    imports.append("import Spec")
    if manifest.is_extend:
        doc = (
            "One-way Hoare-consequence implications (`→` / `≤`) bridging user-locked Aeneas `Spec` "
            + ("and locked `GeneratedSpec` via `RustBridge`." if manifest.spec_lang == "python" else f"and locked `{ns}.spec`.")
        )
    else:
        doc = (
            "Biconditional (`↔`) / equality (`=`) adapter proofs bridging idiomatic Aeneas `Spec` "
            + ("and locked `GeneratedSpec` via `RustBridge`." if manifest.spec_lang == "python" else f"and locked `{ns}.spec`.")
        )
    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "",
        "/-!",
        doc,
        "Remove `-- verleank:placeholder` once completed.",
        "-/",
        "",
        "open Aeneas Aeneas.Std Result",
        "",
        "namespace SpecEquiv",
        "",
    ]
    if manifest.spec_lang == "python" and manifest.has_types:
        lines.append("open GeneratedTypes")
        lines.append("")
    for thm, binders, stmt, _apply_args in rust_spec_equiv_obligations(manifest):
        head = f"theorem {thm} {binders}".rstrip()
        lines.append(f"{head} :")
        lines.append(f"    {stmt} := by")
        lines.append("  sorry")
        lines.append("")
    lines.append("end SpecEquiv")
    lines.append("")
    return "\n".join(lines)


def render_rust_challenge(manifest: ProjectManifest) -> tuple[str, list[str]]:
    """Generate locked `lean/Challenge.lean`, returning `(source, theorem_names)`."""
    lines: list[str] = [
        *_lean_imports(manifest),
        "",
        "/-! LOCKED Challenge obligations generated by `verleank sync`. Do NOT edit. -/",
        "",
        "open Aeneas Aeneas.Std Result",
    ]
    names: list[str] = []
    if manifest.spec_lang == "python" and manifest.has_types and (manifest.is_idiomatic or manifest.needs_spec_equiv):
        lines.extend(["", "open GeneratedTypes"])

    if manifest.is_idiomatic:
        # Agent-authored `Spec.lean`: declare `Spec.* := sorry` holes instead of importing `Spec`.
        lines.extend(["", "namespace Spec", ""])
        for t in manifest.targets:
            binders = _lean_binders(t.lean_params)
            ret_ty = t.lean_ret_type
            if t.has_pre:
                sig = f"{binders} : Prop" if binders else ": Prop"
                lines.append(f"def {t.name}_pre {sig} := sorry")
            if t.has_post or t.body == "executable":
                post_binders = f"{binders} (res : {ret_ty})".strip()
                lines.append(f"def {t.name}_post {post_binders} : Prop := sorry")
            if t.has_time_bound:
                sig = f"{binders} : Nat" if binders else ": Nat"
                lines.append(f"def {t.name}_time_bound {sig} := sorry")
        lines.extend(["", "end Spec"])

    if manifest.needs_spec_equiv:
        lines.extend(["", "namespace SpecEquiv", ""])
        for thm, binders, stmt, _apply_args in rust_spec_equiv_obligations(manifest):
            names.append(f"SpecEquiv.{thm}")
            head = f"theorem {thm} {binders}".rstrip()
            lines.append(f"{head} :")
            lines.append(f"    {stmt} := by")
            lines.append("  sorry")
            lines.append("")
        lines.extend(["end SpecEquiv"])

    for t in manifest.targets:
        lines.append("")
        lines.extend(_render_theorem(manifest, t))
        names.append(f"{t.name}_correct")
        if t.has_time_bound:
            lines.append("")
            lines.extend(_render_time_theorem(manifest, t))
            names.append(f"{t.name}_time_bound")

    for p in manifest.props:
        p_binders = _lean_binders(p.lean_params)
        p_args = _lean_args(p.lean_params)
        p_goal = f"Spec.{p.name} {p_args}".strip()
        head = f"theorem {p.name} {p_binders}".rstrip()
        lines.extend(["", f"{head} :", f"    {p_goal} := by", "  sorry"])
        names.append(p.name)

    return "\n".join(lines) + "\n", names


def render_rust_comparator_config(
    theorem_names: list[str], definition_names: list[str] | None = None
) -> str:
    cfg = {
        "challenge_module": "Challenge",
        "solution_module": "Proof",
        "theorem_names": theorem_names,
        "definition_names": list(definition_names) if definition_names is not None else [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }
    return json.dumps(cfg, indent=2) + "\n"


def render_rust_proof_stub(manifest: ProjectManifest) -> str:
    """Starter `lean/Proof.lean` (agent-owned; regenerated only while it carries the placeholder)."""
    ns = manifest.rust_namespace
    if manifest.uses_spec_lean:
        imports = ["import Aeneas", f"import {ns}.Types", f"import {ns}.Funs", "import Spec"]
        if manifest.needs_spec_equiv:
            imports.append("import SpecEquiv")
        if manifest.has_time_bounds:
            imports.extend(["import TimeM", "import TimedFuns"])
    else:
        imports = list(_lean_imports(manifest))
    lines: list[str] = [
        *imports,
        "",
        "/-!",
        f"Proofs that the Aeneas translation of `rust/src/lib.rs` (`{ns}.*`) meets the locked specification.",
        "",
        "Useful Aeneas tactics: `unfold`, `step` / `step*` (symbolic execution of the `Result` monad),",
        "`step with <lemma> as ⟨x, hx⟩`, `scalar_tac` (machine-integer arithmetic), `simp_all`, and",
        "`loop.spec_decr_nat <measure> <invariant>` for `while` loops.",
        "-/",
        "",
        PLACEHOLDER_MARKER + " (delete this line once every theorem below is proved)",
        "",
        "open Aeneas Aeneas.Std Result",
    ]
    for t in manifest.targets:
        lines.append("")
        lines.extend(_render_theorem(manifest, t))
        if t.has_time_bound:
            lines.append("")
            lines.extend(_render_time_theorem(manifest, t))
    for p in manifest.props:
        p_binders = _lean_binders(p.lean_params)
        p_args = _lean_args(p.lean_params)
        p_goal = f"Spec.{p.name} {p_args}".strip()
        head = f"theorem {p.name} {p_binders}".rstrip()
        lines.extend(["", f"{head} :", f"    {p_goal} := by", "  sorry"])
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Rust PBT harness (`rust/tests/spec_pbt.rs`, `--spec rust` only)
# ---------------------------------------------------------------------------


def _harness_arg(name: str, mode: str) -> str:
    return f"&{name}" if mode == "ref" else f"{name}.clone()"


def _arbitrary_types(rust_ty: str, adts: RustAdts, user_impls: str) -> dict[str, RustAdt]:
    """User types that need a generated `Arbitrary` impl before `rust_ty` can be generated.

    `user_impls` is `tests/common/mod.rs`: types that already implement `Arbitrary` there are left alone.
    Raises `RustTypeError` for a type that needs a handwritten generator.
    """
    needed: dict[str, RustAdt] = {}

    def visit(ty: RustType, inside: tuple[str, ...]) -> None:
        if ty.head == "adt":
            name = ty.path.rsplit("::", 1)[-1]
            if re.search(rf"\bArbitrary\s+for\s+(?:\w+\s*::\s*)*{re.escape(name)}\b", user_impls):
                return
            adt = adts.get(ty.path)
            if ty.path in inside or adt is None or adt.is_generic:
                raise RustTypeError(f"`{name}` needs a handwritten `Arbitrary` in `tests/common/mod.rs`")
            for f in (f for c in adt.ctors for f in c.fields):
                visit(f.ty, (*inside, ty.path))
            needed[ty.path] = adt
        elif ty.head in ("Box", "unsupported", "slice") and inside:
            raise RustTypeError(f"`{inside[-1].rsplit('::', 1)[-1]}` needs a handwritten `Arbitrary` in `tests/common/mod.rs`")
        for arg in ty.args:
            visit(arg, inside)

    visit(parse_rust_type(rust_ty), ())
    return needed


def _render_arbitrary_impl(adt: RustAdt, crate: str) -> list[str]:
    path = crate + adt.path.removeprefix("crate")

    def build(ctor: RustCtor) -> str:
        head = f"{path}::{ctor.name}" if adt.is_enum else path
        if ctor.fields and ctor.fields[0].name is None:
            return f"{head}({', '.join('Arbitrary::arbitrary(rng)' for _ in ctor.fields)})"
        return f"{head} {{ {', '.join(f'r#{f.name}: Arbitrary::arbitrary(rng)' for f in ctor.fields)} }}"

    if adt.is_enum:
        arms = [f"            {i} => {build(c)}," for i, c in enumerate(adt.ctors[:-1])]
        body = [f"        match rng.below({len(adt.ctors)}) {{", *arms, f"            _ => {build(adt.ctors[-1])},", "        }"]
    else:
        body = [f"        {build(adt.ctors[0])}"]
    return [
        "",
        f"impl Arbitrary for {path} {{",
        "    #[allow(unused_variables)]",
        "    fn arbitrary(rng: &mut Rng) -> Self {",
        *body,
        "    }",
        "}",
    ]


def render_spec_pbt_rs(
    manifest: ProjectManifest,
    signatures: dict[str, RustSignature],
    adts: RustAdts | None = None,
    user_impls: str = "",
) -> str:
    """Auto-generated dependency-free PBT harness checking `lib.rs` against executable `spec.rs`."""
    crate = manifest.rust_crate_name
    ns = manifest.rust_namespace
    generated: dict[str, RustAdt] = {}
    lines: list[str] = [
        RUST_AUTOGEN_HEADER,
        f"//! Auto-generated spec PBT for `{manifest.name}`: fuzzes every target of `src/lib.rs` against the",
        "//! locked executable contracts in `src/spec.rs`. Put hand-written properties in `domain_pbt.rs`.",
        "",
        "mod common;",
        "",
        "#[allow(unused_imports)]",
        "use common::{Arbitrary, Rng};",
    ]

    for t in manifest.targets:
        if t.lean_only:
            continue
        fn_sig = signatures.get(f"{crate}::{t.name}")
        pre_sig = signatures.get(f"{crate}::spec::{t.name}_pre") if t.source_has_pre else None
        post_sig = signatures.get(f"{crate}::spec::{t.name}_post") if t.source_has_post else None
        ref_sig = signatures.get(f"{crate}::spec::{t.name}_spec") if t.body == "executable" else None

        skip_reason = ""
        owned_types: list[str] = []
        if fn_sig is None or (t.source_has_pre and pre_sig is None) or (t.source_has_post and post_sig is None):
            skip_reason = "signature not available from Charon"
        elif fn_sig.is_generic or "mut" in fn_sig.modes or fn_sig.returns_borrow:
            skip_reason = "target takes `&mut` arguments, returns a borrow, or is generic"
        elif any(s is not None and ("mut" in s.modes or s.returns_borrow) for s in (pre_sig, post_sig, ref_sig)):
            skip_reason = "a contract takes `&mut` arguments or returns a borrow"
        else:
            try:
                owned_types = [
                    lean_type_to_rust_type(ty, rust_namespace=ns, owned=True, crate_prefix=f"{crate}::")
                    for _, ty in t.lean_params
                ]
                if adts is not None:
                    needed: dict[str, RustAdt] = {}
                    for _, ty in t.lean_params:
                        rust_ty = lean_type_to_rust_type(ty, rust_namespace=ns, owned=True, crate_prefix="crate::")
                        if "crate::" in rust_ty:
                            needed |= _arbitrary_types(rust_ty, adts, user_impls)
                    generated |= needed
            except (AeneasError, RustTypeError) as exc:
                skip_reason = str(exc)
        lines.append("")
        if skip_reason or fn_sig is None:
            lines.append(f"// spec_pbt: skipped `{t.name}` ({skip_reason}); write this property in `domain_pbt.rs`.")
            continue

        names = [n for n, _ in t.lean_params]

        def call(path: str, sig: RustSignature, extra: list[str] | None = None) -> str:
            argv = [_harness_arg(n, m) for n, m in zip(names, sig.modes, strict=False)]
            return f"{crate}::{path}({', '.join([*argv, *(extra or [])])})"

        lines.extend(
            [
                "#[test]",
                f"fn spec_pbt_{t.name}() {{",
                "    let mut rng = Rng::new(common::SEED);",
                "    let mut checked: usize = 0;",
                "    for case in 0..common::CASES {",
            ]
        )
        if not names:
            lines.append("        let _ = &mut rng;")
        for n, ty in zip(names, owned_types, strict=True):
            lines.append(f"        let {n}: {ty} = Arbitrary::arbitrary(&mut rng);")
        if pre_sig is not None:
            lines.extend([f"        if !{call(f'spec::{t.name}_pre', pre_sig)} {{", "            continue;", "        }"])
        lines.append(f"        let res = {call(t.name, fn_sig)};")
        if post_sig is not None:
            res_mode = post_sig.modes[-1] if post_sig.modes else "value"
            res_arg = "&res" if res_mode == "ref" else "res.clone()"
            lines.extend(
                [
                    "        assert!(",
                    f"            {call(f'spec::{t.name}_post', post_sig, [res_arg])},",
                    f'            "`{t.name}` violated `spec::{t.name}_post` (case {{case}}, seed {{:#x}})",',
                    "            common::SEED",
                    "        );",
                ]
            )
            if ref_sig is not None:
                exp_arg = "&expected" if res_mode == "ref" else "expected.clone()"
                lines.extend(
                    [
                        f"        let expected = {call(f'spec::{t.name}_spec', ref_sig)};",
                        "        assert!(",
                        f"            {call(f'spec::{t.name}_post', post_sig, [exp_arg])},",
                        f'            "`spec::{t.name}_spec` violated `spec::{t.name}_post` (case {{case}}, seed {{:#x}})",',
                        "            common::SEED",
                        "        );",
                    ]
                )
        elif ref_sig is not None:
            lines.extend(
                [
                    f"        let expected = {call(f'spec::{t.name}_spec', ref_sig)};",
                    "        assert!(",
                    "            res == expected,",
                    f'            "`{t.name}` disagrees with `spec::{t.name}_spec` (case {{case}}, seed {{:#x}})",',
                    "            common::SEED",
                    "        );",
                ]
            )
        lines.extend(
            [
                "        checked += 1;",
                "    }",
                f'    eprintln!("spec_pbt_{t.name}: checked {{checked}}/{{}} generated cases", common::CASES);',
                "}",
            ]
        )
    for adt in generated.values():
        lines.extend(_render_arbitrary_impl(adt, crate))
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Implementation stubs derived from `spec.rs` signatures (`--spec rust`)
# ---------------------------------------------------------------------------

_PUB_FN_RE = re.compile(r"\bpub\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(")
_SIMPLE_IDENT_RE = re.compile(r"(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)")


def _split_top_level(text: str, sep: str = ",") -> list[str]:
    parts: list[str] = []
    depth = 0
    start = 0
    i = 0
    while i < len(text):
        ch = text[i]
        if text.startswith("->", i):
            i += 2
            continue
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth -= 1
        elif ch == sep and depth == 0:
            parts.append(text[start:i])
            start = i + 1
        i += 1
    tail = text[start:]
    if tail.strip():
        parts.append(tail)
    return [p.strip() for p in parts]


def extract_rust_fn_signatures(source: str) -> dict[str, tuple[list[tuple[str, str]], str]]:
    """Best-effort textual `pub fn name(params) -> ret` extraction (non-generic functions only)."""
    cleaned = strip_rust_comments_and_strings(source)
    sigs: dict[str, tuple[list[tuple[str, str]], str]] = {}
    for m in _PUB_FN_RE.finditer(cleaned):
        depth = 1
        i = m.end()
        while i < len(cleaned) and depth > 0:
            if cleaned[i] == "(":
                depth += 1
            elif cleaned[i] == ")":
                depth -= 1
            i += 1
        if depth != 0:
            continue
        params_text = cleaned[m.end() : i - 1]
        brace = cleaned.find("{", i)
        if brace < 0:
            continue
        tail = cleaned[i:brace].strip()
        if tail.startswith("->"):
            ret = " ".join(tail[2:].split())
        elif tail == "":
            ret = "()"
        else:
            continue  # `where` clauses etc.: let the user write the stub
        params: list[tuple[str, str]] = []
        ok = True
        for part in _split_top_level(params_text):
            if ":" not in part:
                ok = False
                break
            pat, ty = part.split(":", 1)
            pm = _SIMPLE_IDENT_RE.fullmatch(pat.strip())
            if pm is None:
                ok = False
                break
            params.append((pm.group(1), " ".join(ty.split())))
        if ok:
            sigs[m.group(1)] = (params, ret)
    return sigs


def render_missing_target_stubs(spec_source: str, lib_source: str) -> tuple[str, list[str]]:
    """Return `(rust_text_to_append, stubbed_target_names)` for contracts lacking a root function."""
    sigs = extract_rust_fn_signatures(spec_source)
    lib_clean = strip_rust_comments_and_strings(lib_source)
    wanted: dict[str, tuple[list[tuple[str, str]], str]] = {}
    for name, (params, ret) in sigs.items():
        if name.endswith("_spec") and len(name) > len("_spec"):
            wanted.setdefault(name[: -len("_spec")], (params, ret))
    for name, (params, _ret) in sigs.items():
        if name.endswith("_post") and len(name) > len("_post") and params:
            res_ty = params[-1][1]
            res_ty = re.sub(r"^&\s*(?:'[A-Za-z_][A-Za-z0-9_]*\s+)?", "", res_ty)
            wanted.setdefault(name[: -len("_post")], (params[:-1], res_ty))
    chunks: list[str] = []
    stubbed: list[str] = []
    for tname, (params, ret) in wanted.items():
        if re.search(rf"\bfn\s+{re.escape(tname)}\b", lib_clean):
            continue
        plist = ", ".join(f"{n}: {ty}" for n, ty in params)
        arrow = "" if ret == "()" else f" -> {ret}"
        names = [n for n, _ in params]
        discard = f"    let _ = {names[0]};\n" if len(names) == 1 else (f"    let _ = ({', '.join(names)});\n" if names else "")
        chunks.append(
            f"\n/// TODO(verleank): implement `{tname}` so it satisfies the locked contract in `spec.rs`.\n"
            f"pub fn {tname}({plist}){arrow} {{\n{discard}    {RUST_STUB_MARKER}\n}}\n"
        )
        stubbed.append(tname)
    return "".join(chunks), stubbed


# ---------------------------------------------------------------------------
# `verleank init --impl rust`
# ---------------------------------------------------------------------------


def _write_new(path: Path, content: str, *, force: bool) -> bool:
    if path.exists() and not force:
        return False
    _set_writable(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return True


def init_rust_project(
    project_dir: Path,
    *,
    name: str | None = None,
    spec_lang: SpecLang = "lean",
    spec_mode: SpecMode | None = None,
    transpiler: TranspilerMode = "python",
    lock_impl: bool = False,
    aeneas_dir: str | None = None,
    force: bool = False,
) -> ProjectManifest:
    """Create a Rust + Aeneas project (keeps a pre-existing `rust/` crate untouched)."""
    resolved_mode = validate_project_config(spec_lang, "rust", spec_mode)
    if transpiler != "python" and spec_lang != "python":
        raise ValueError("`--transpiler` only applies when `--spec python` is used.")
    proj_dir = project_dir.resolve()
    if manifest_path(proj_dir).exists() and not force:
        raise FileExistsError(f"Project already initialized at {proj_dir} (use `--force` to overwrite).")

    proj_name = name or proj_dir.name
    manifest = ProjectManifest(
        name=proj_name,
        spec_lang=spec_lang,
        impl_lang="rust",
        spec_mode=resolved_mode,
        transpiler=transpiler,
        lock_impl=lock_impl,
    )
    if aeneas_dir is not None and aeneas_dir != "":
        toolchain = resolve_aeneas_toolchain(aeneas_dir)
        manifest.aeneas_dir = str(toolchain.aeneas_dir)

    rust_dir = proj_dir / "rust"
    lean_dir = proj_dir / "lean"
    dirs = [proj_dir / ".verleank", proj_dir / "prompts", rust_dir / "src", rust_dir / "tests" / "common", lean_dir]
    if spec_lang == "python":
        dirs.extend([proj_dir / "spec", proj_dir / "pbt"])
    for d in dirs:
        d.mkdir(parents=True, exist_ok=True)

    existing_crate = (rust_dir / "Cargo.toml").exists()
    if existing_crate:
        crate = rust_crate_name(rust_dir)
    else:
        crate = manifest.safe_pkg_name
        (rust_dir / "Cargo.toml").write_text(_STARTER_CARGO_TOML.format(crate=crate), encoding="utf-8")
    namespace = rust_namespace_for(crate)
    manifest.rust_crate_name = crate
    manifest.rust_namespace = namespace

    starter_demo = not existing_crate
    if starter_demo:
        mods = "pub mod spec;\npub mod types;\n" if spec_lang == "rust" else "pub mod types;\n"
        body = _STARTER_ISQRT_IMPL if lock_impl else _STARTER_ISQRT_STUB
        _write_new(
            rust_dir / "src" / "lib.rs",
            _STARTER_LIB_RS.format(name=proj_name, ns=namespace, mods=mods, body=body),
            force=force,
        )
        _write_new(rust_dir / "src" / "types.rs", _STARTER_TYPES_RS.format(name=proj_name), force=force)
        if spec_lang == "rust":
            _write_new(rust_dir / "src" / "spec.rs", _STARTER_SPEC_RS.format(name=proj_name), force=force)

    if spec_lang == "python":
        _write_new(
            proj_dir / "spec" / "spec.py",
            _STARTER_PYTHON_SPEC.format(name=proj_name),
            force=force,
        )

    if manifest.has_user_locked_spec_lean:
        if starter_demo:
            spec_body = (
                _STARTER_LEAN_SPEC_ISQRT_WITH_PRE
                if spec_lang == "python"
                else _STARTER_LEAN_SPEC_ISQRT
            )
        else:
            spec_body = _STARTER_LEAN_SPEC_EMPTY
        _write_new(
            lean_dir / "Spec.lean",
            _STARTER_LEAN_SPEC.format(name=proj_name, ns=namespace, body=spec_body),
            force=force,
        )

    _write_new(rust_dir / "tests" / "common" / "mod.rs", _PBT_COMMON_RS, force=False)
    domain_body = _DOMAIN_PBT_ISQRT.format(crate=crate) if starter_demo else _DOMAIN_PBT_EMPTY
    _write_new(
        rust_dir / "tests" / "domain_pbt.rs",
        _DOMAIN_PBT_HEADER.format(name=proj_name) + domain_body,
        force=False,
    )

    save_manifest(proj_dir, manifest)
    return manifest


# ---------------------------------------------------------------------------
# `verleank sync` / `verleank translate`
# ---------------------------------------------------------------------------


def _policy_or_raise(rust_dir: Path, *, allow_todo: bool) -> None:
    violations = validate_rust_crate_policy(rust_dir, allow_todo=allow_todo)
    if violations:
        details = "\n".join(f"  {v.file}:{v.line} [{v.rule}] {v.snippet}" for v in violations)
        raise AeneasError(f"Rust crate violates the verleank safe-Rust policy:\n{details}")


def rust_locked_relpaths(project_dir: Path, manifest: ProjectManifest) -> list[str]:
    """Project-relative paths `verleank sync` SHA-256 locks for a Rust project."""
    rust_dir = project_dir / "rust"
    rels = ["rust/Cargo.toml", "lean/Challenge.lean", "lean/comparator.json"]
    if manifest.spec_lang == "rust":
        rels.append("rust/src/spec.rs")
    elif manifest.spec_lang == "python":
        rels.append("spec/spec.py")
        if manifest.has_types or (project_dir / "lean" / "GeneratedTypes.lean").exists():
            rels.append("lean/GeneratedTypes.lean")
        rels.extend(["lean/GeneratedSpec.lean", "lean/RustBridge.lean"])
    if manifest.has_user_locked_spec_lean:
        rels.append("lean/Spec.lean")
    if manifest.has_time_bounds:
        rels.append("lean/TimeM.lean")
    if (rust_dir / "src" / "types.rs").exists():
        rels.append("rust/src/types.rs")
    if manifest.lock_impl:
        for p in sorted((rust_dir / "src").rglob("*.rs")):
            rel = p.relative_to(project_dir).as_posix()
            if rel not in rels:
                rels.append(rel)
    if manifest.bench_lock:
        for brel in ("pbt/bench.py", "pbt/sut.py"):
            if (project_dir / brel).exists() and brel not in rels:
                rels.append(brel)
    return rels


def remaining_stub_targets(project_dir: Path) -> bool:
    """True while `rust/src/` still contains a `todo!()` placeholder."""
    src_dir = project_dir / "rust" / "src"
    if not src_dir.is_dir():
        return False
    return any(
        re.search(r"\btodo\s*!", strip_rust_comments_and_strings(p.read_text(encoding="utf-8"))) is not None
        for p in src_dir.rglob("*.rs")
    )


def root_function_names(report: TranslationReport) -> list[str]:
    """Short names of crate-root functions (`<Namespace>.<name>`), i.e. candidates for targets."""
    return [
        report.short_name(it)
        for it in report.user_functions()
        if "." not in report.short_name(it)
    ]


def _refresh_lake_config(
    lean_dir: Path,
    manifest: ProjectManifest,
    namespace: str,
    toolchain: AeneasToolchain,
    *,
    with_spec_equiv: bool | None = None,
) -> None:
    include_equiv = manifest.needs_spec_equiv if with_spec_equiv is None else with_spec_equiv
    write_aeneas_lake_config(
        lean_dir,
        manifest.safe_pkg_name,
        namespace,
        toolchain,
        with_spec=manifest.uses_spec_lean,
        with_python_spec=manifest.spec_lang == "python",
        with_types=manifest.has_types,
        with_spec_equiv=include_equiv,
        with_time=manifest.has_time_bounds,
    )


def sync_rust_project(
    project_dir: Path,
    *,
    aeneas_dir: str | None = None,
    run_stage1: bool = True,
    transpiler: TranspilerMode | None = None,
    spec_mode: SpecMode | None = None,
    timeout_s: float = 600.0,
) -> SyncReport:
    """Translate the crate, lock the specification, and generate `Challenge.lean` + scaffolds."""
    proj_dir = project_dir.resolve()
    existing = load_manifest(proj_dir)
    if not existing.is_rust_project:
        raise ValueError(f"`{proj_dir}` is not a Rust + Aeneas project.")
    if spec_mode is not None:
        existing.spec_mode = validate_project_config(existing.spec_lang, "rust", spec_mode)
    toolchain = resolve_aeneas_toolchain(aeneas_dir, manifest_aeneas_dir=existing.aeneas_dir)
    if aeneas_dir is not None and aeneas_dir != "":
        existing.aeneas_dir = str(toolchain.aeneas_dir)
    rust_dir = proj_dir / "rust"
    lean_dir = proj_dir / "lean"
    spec_lang = existing.spec_lang
    notes: list[str] = []

    crate = rust_crate_name(rust_dir)
    namespace = rust_namespace_for(crate)
    _policy_or_raise(rust_dir, allow_todo=True)

    lib_rs = rust_dir / "src" / "lib.rs"
    py_analysis: AnalysisResult | None = None
    if spec_lang == "rust":
        spec_rs = rust_dir / "src" / "spec.rs"
        if not spec_rs.exists():
            raise FileNotFoundError(f"Missing Rust specification: {spec_rs}")
        _set_writable(spec_rs)
        if not existing.lock_impl:
            stub_text, stubbed = render_missing_target_stubs(
                spec_rs.read_text(encoding="utf-8"), lib_rs.read_text(encoding="utf-8")
            )
            if stubbed:
                with lib_rs.open("a", encoding="utf-8") as fh:
                    fh.write(stub_text)
                notes.append(
                    "Appended `todo!()` stub(s) to `rust/src/lib.rs` for: "
                    + ", ".join(f"`{s}`" for s in stubbed)
                    + " (add `use` items if their types are not in scope)."
                )
    elif spec_lang == "python":
        spec_py = proj_dir / "spec" / "spec.py"
        if not spec_py.exists():
            raise FileNotFoundError(f"Missing Python specification: {spec_py}")
        transpiler_mode: TranspilerMode = transpiler if transpiler is not None else existing.transpiler
        existing.transpiler = transpiler_mode
        py_analysis = analyze_python_spec(
            spec_py,
            project_name=existing.name,
            spec_lang="python",
            impl_lang="rust",
            spec_mode=existing.effective_spec_mode,
            existing_manifest=existing,
            run_stage1=run_stage1,
        )
        backend = resolve_transpiler_backend(transpiler_mode)
        split_res = transpile_file_split(
            spec_py,
            types_namespace="GeneratedTypes",
            spec_namespace="GeneratedSpec",
            run_stage1=run_stage1,
            backend=backend,
        )
        if split_res.types_lean is not None:
            _write_locked(lean_dir / "GeneratedTypes.lean", split_res.types_lean)
            existing.has_types = True
            py_analysis.manifest.has_types = True
        else:
            existing.has_types = False
            py_analysis.manifest.has_types = False
            gen_types = lean_dir / "GeneratedTypes.lean"
            if gen_types.exists():
                _set_writable(gen_types)
                gen_types.unlink()
        _write_locked(lean_dir / "GeneratedSpec.lean", split_res.spec_lean)

    if existing.has_user_locked_spec_lean:
        spec_lean = lean_dir / "Spec.lean"
        if not spec_lean.exists():
            raise FileNotFoundError(
                f"Missing locked Lean specification `{spec_lean}` (required for `{existing.mode_summary}`)."
            )
        _set_writable(spec_lean)

    # Drop the generated module directory of a previous crate name.
    if existing.rust_namespace and existing.rust_namespace != namespace:
        stale = lean_dir / existing.rust_namespace
        if stale.is_dir() and (stale / "Funs.lean").exists():
            shutil.rmtree(stale)

    report = translate_rust_crate(rust_dir, lean_dir / namespace, namespace, toolchain, timeout_s=timeout_s)
    existing.rust_crate_name = crate
    existing.rust_namespace = namespace
    if py_analysis is not None:
        spec_types = [ty for t in py_analysis.manifest.targets for ty in (*(p for _, p in t.lean_params), t.lean_ret_type)]
        _write_locked(
            lean_dir / "RustBridge.lean",
            project_rust_bridge_lean(
                (proj_dir / "spec" / "spec.py").read_text(encoding="utf-8"), spec_types, report.rust_adts, namespace
            ),
        )
    # Before analysis, include `Spec` only when user-locked `Spec.lean` already exists; omit `SpecEquiv`.
    write_aeneas_lake_config(
        lean_dir,
        existing.safe_pkg_name,
        namespace,
        toolchain,
        with_spec=existing.has_user_locked_spec_lean,
        with_python_spec=spec_lang == "python",
        with_types=existing.has_types,
        with_spec_equiv=False,
        with_time=existing.has_time_bounds,
    )

    decl_sources = extract_decl_sources(report.types_lean, report.funs_lean, namespace)
    env_decls = inspect_rust_lean_env(
        lean_dir,
        namespace,
        with_spec=existing.has_user_locked_spec_lean,
        with_python_spec=spec_lang == "python",
        timeout_s=timeout_s,
    )

    def rust_type_of(lean_ty: str) -> str | None:
        try:
            return lean_type_to_rust_type(lean_ty, rust_namespace=namespace, crate_prefix="crate::")
        except AeneasError:
            return None

    analysis = analyze_rust_project(
        env_decls,
        existing,
        namespace=namespace,
        crate_name=crate,
        root_functions=root_function_names(report),
        rust_type_of=rust_type_of,
        python_analysis=py_analysis,
    )
    manifest = analysis.manifest
    notes.extend(analysis.notes)

    if spec_lang == "rust":
        for t in manifest.targets:
            if t.lean_only:
                continue
            for suffix, present in (
                ("_pre", t.source_has_pre),
                ("_post", t.source_has_post),
                ("_spec", t.body == "executable"),
            ):
                full = f"{namespace}.spec.{t.name}{suffix}"
                if present and decl_sources.get(full, ("", ""))[0] != "src/spec.rs":
                    raise AnalysisError(
                        f"`{full}` is not defined in `rust/src/spec.rs` "
                        "(the `spec` module must be the file module declared by `pub mod spec;`)."
                    )

    if not manifest.lock_impl:
        closure_errors = check_locked_spec_closure(
            env_decls,
            namespace=namespace,
            decl_sources=decl_sources,
            locked_sources=LOCKED_RUST_SOURCES,
            target_names=[t.name for t in manifest.targets],
            with_challenge=False,
        )
        if closure_errors:
            raise AnalysisError("The locked specification is not self-contained:\n  " + "\n  ".join(closure_errors))

    if manifest.has_time_bounds:
        timed_targets = [t.name for t in manifest.targets if t.has_time_bound]
        _write_locked(lean_dir / "TimeM.lean", render_time_m_lean())
        (lean_dir / "TimedFuns.lean").write_text(
            generate_timed_funs_lean(report, timed_targets), encoding="utf-8"
        )
    _refresh_lake_config(lean_dir, manifest, namespace, toolchain)

    challenge_src, theorem_names = render_rust_challenge(manifest)
    def_names = rust_challenge_def_names(manifest)
    challenge_path = lean_dir / "Challenge.lean"
    _write_locked(challenge_path, challenge_src)
    _write_locked(
        lean_dir / "comparator.json", render_rust_comparator_config(theorem_names, def_names)
    )
    if manifest.is_idiomatic:
        _write_if_missing_or_marker(
            lean_dir / "Spec.lean", render_rust_idiomatic_spec_stub(manifest), PLACEHOLDER_MARKER
        )
    if manifest.needs_spec_equiv:
        _write_if_missing_or_marker(
            lean_dir / "SpecEquiv.lean",
            render_rust_spec_equiv_stub(manifest),
            PLACEHOLDER_MARKER,
        )
    else:
        equiv_stub_path = lean_dir / "SpecEquiv.lean"
        if equiv_stub_path.exists() and has_scaffold_marker(
            equiv_stub_path.read_text(encoding="utf-8"), PLACEHOLDER_MARKER
        ):
            _set_writable(equiv_stub_path)
            equiv_stub_path.unlink()
    _write_if_missing_or_marker(lean_dir / "Proof.lean", render_rust_proof_stub(manifest), PLACEHOLDER_MARKER)

    tests_dir = rust_dir / "tests"
    _write_new(tests_dir / "common" / "mod.rs", _PBT_COMMON_RS, force=False)
    _write_new(
        tests_dir / "domain_pbt.rs",
        _DOMAIN_PBT_HEADER.format(name=manifest.name) + _DOMAIN_PBT_EMPTY,
        force=False,
    )
    if spec_lang == "rust":
        _write_if_missing_or_marker(
            tests_dir / "spec_pbt.rs",
            render_spec_pbt_rs(
                manifest,
                report.rust_signatures,
                report.rust_adts,
                (tests_dir / "common" / "mod.rs").read_text(encoding="utf-8"),
            ),
            RUST_AUTOGEN_HEADER,
        )
    elif spec_lang == "python":
        (proj_dir / "pbt").mkdir(parents=True, exist_ok=True)
        _write_if_missing_or_marker(
            proj_dir / "pbt" / "test_spec_pbt.py",
            _render_python_pbt(manifest),
            AUTOGEN_PY_HEADER,
        )
    if any(t.ffi for t in manifest.targets):
        _write_if_missing_or_marker(
            proj_dir / "playground.py",
            render_playground_py(manifest, proj_dir),
            AUTOGEN_PY_HEADER,
        )

    lake_bin = shutil.which("lake")
    if lake_bin is None:
        raise AnalysisError("`lake` executable not found on PATH (required for Rust + Aeneas projects).")
    chal_proc = subprocess.run(
        [lake_bin, "build", "Challenge"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if chal_proc.returncode != 0:
        raise AnalysisError(
            "Generated `lean/Challenge.lean` does not elaborate (unsupported signature shape?):\n"
            + (chal_proc.stdout + "\n" + chal_proc.stderr).strip()
        )

    prev_ffi_hash: str | None = None
    prev_ffi_artifacts: dict[str, str] = {}
    try:
        prev_locks = load_locks(proj_dir)
        prev_ffi_hash = prev_locks.ffi_impl_sha256
        prev_ffi_artifacts = dict(prev_locks.ffi_artifacts)
    except (FileNotFoundError, ValueError, KeyError):
        prev_ffi_hash = None
        prev_ffi_artifacts = {}

    locked_files = {rel: sha256_file(proj_dir / rel) for rel in rust_locked_relpaths(proj_dir, manifest)}
    save_manifest(proj_dir, manifest)
    save_locks(
        proj_dir,
        LockState(
            files=locked_files,
            ffi_impl_sha256=prev_ffi_hash,
            ffi_artifacts=prev_ffi_artifacts,
            rust_locked_decls=extract_locked_decl_hashes(report.types_lean, report.funs_lean, report),
        ),
    )
    prompt_path = write_agent_prompt(proj_dir, manifest)

    if remaining_stub_targets(proj_dir):
        notes.append("`rust/src/` still contains `todo!()` placeholders (rejected by `verleank audit`).")
    notes.append(
        f"Translated with Charon {report.charon_version} + Aeneas {report.aeneas_version} "
        f"into `lean/{namespace}/` (re-run `verleank translate` after editing Rust)."
    )
    return SyncReport(
        manifest=manifest,
        locked_files=locked_files,
        notes=notes,
        lean_compile_checked=True,
        prompt_path=prompt_path,
    )


@dataclass
class TranslateOutcome:
    """Result of `verleank translate` (re-running Charon + Aeneas after Rust edits)."""

    manifest: ProjectManifest
    functions: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    aeneas_version: str = ""
    charon_version: str = ""

    @property
    def passed(self) -> bool:
        return not self.errors


def check_translation_against_locks(
    manifest: ProjectManifest,
    report: TranslationReport,
    locks: LockState | None,
) -> list[str]:
    """Locked-declaration and target-presence errors for a fresh translation."""
    errors: list[str] = []
    if locks is None:
        errors.append("Missing `.verleank/locks.json` (run `verleank sync` first).")
    else:
        try:
            actual = extract_locked_decl_hashes(report.types_lean, report.funs_lean, report)
            errors.extend(diff_locked_decls(locks.rust_locked_decls, actual))
        except AeneasError as exc:
            errors.append(str(exc))
    roots = set(root_function_names(report))
    for t in manifest.targets:
        if t.name not in roots:
            errors.append(
                f"Target `{t.name}` is no longer a crate-root function of `rust/src/lib.rs` "
                f"(expected `{manifest.rust_namespace}.{t.name}`)."
            )
    return errors


def translation_drift(
    proj_dir: Path, manifest: ProjectManifest, report: TranslationReport, locks: LockState | None
) -> list[str]:
    """Differences between a fresh translation of `rust/` and the Lean files that the proof is about.

    Empty means that `lean/Proof.lean` talks about the Rust code as it is now. `verleank ffi` and
    `verleank audit` both rely on this.
    """
    lean_dir = proj_dir / "lean"
    ns = manifest.rust_namespace
    drift = compare_translation(report, lean_dir / ns)
    drift.extend(check_translation_against_locks(manifest, report, locks))
    if manifest.spec_lang == "python":
        spec_types = [
            ty for t in manifest.targets for ty in (*(p for _, p in t.spec_lean_params), t.spec_lean_ret_type)
        ]
        expected_bridge = project_rust_bridge_lean(
            (proj_dir / "spec" / "spec.py").read_text(encoding="utf-8"), spec_types, report.rust_adts, ns
        )
        bridge_path = lean_dir / "RustBridge.lean"
        if not bridge_path.exists() or bridge_path.read_text(encoding="utf-8") != expected_bridge:
            drift.append(
                "`lean/RustBridge.lean` differs from the bridge derived from `spec/spec.py` and the Rust types "
                "(manual edit or stale output; run `verleank sync`)."
            )
    if manifest.has_time_bounds:
        tm_path = lean_dir / "TimeM.lean"
        if not tm_path.exists() or tm_path.read_text(encoding="utf-8") != render_time_m_lean():
            drift.append("`lean/TimeM.lean` differs from canonical generated `TimeM` module.")
        expected_tf = generate_timed_funs_lean(report, [t.name for t in manifest.targets if t.has_time_bound])
        tf_path = lean_dir / "TimedFuns.lean"
        if not tf_path.exists() or tf_path.read_text(encoding="utf-8") != expected_tf:
            drift.append(
                "`lean/TimedFuns.lean` differs from a fresh derivation of `Funs.lean` "
                "(manual edit or stale output; run `verleank translate`)."
            )
    return drift


def translate_project(
    project_dir: Path,
    *,
    aeneas_dir: str | None = None,
    check_challenge: bool = True,
    timeout_s: float = 600.0,
) -> TranslateOutcome:
    """Re-translate `rust/` into `lean/<Namespace>/` and verify it still matches the locked spec."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)
    if not manifest.is_rust_project:
        raise ValueError("`verleank translate` only applies to Rust + Aeneas projects (`--impl rust`).")
    if not manifest.rust_namespace:
        raise ValueError("Project has not been synced yet (run `verleank sync` first).")
    toolchain = resolve_aeneas_toolchain(aeneas_dir, manifest_aeneas_dir=manifest.aeneas_dir)
    rust_dir = proj_dir / "rust"
    lean_dir = proj_dir / "lean"
    namespace = manifest.rust_namespace
    outcome = TranslateOutcome(manifest=manifest)

    crate = rust_crate_name(rust_dir)
    if rust_namespace_for(crate) != namespace:
        raise AeneasError(
            f"Crate name changed to `{crate}` since the last `verleank sync` (namespace `{namespace}`); re-run sync."
        )
    _policy_or_raise(rust_dir, allow_todo=True)
    report = translate_rust_crate(rust_dir, lean_dir / namespace, namespace, toolchain, timeout_s=timeout_s)
    if manifest.has_time_bounds:
        timed_targets = [t.name for t in manifest.targets if t.has_time_bound]
        (lean_dir / "TimedFuns.lean").write_text(
            generate_timed_funs_lean(report, timed_targets), encoding="utf-8"
        )
    _refresh_lake_config(lean_dir, manifest, namespace, toolchain)
    outcome.functions = [report.short_name(it) for it in report.user_functions()]
    outcome.aeneas_version = report.aeneas_version
    outcome.charon_version = report.charon_version

    try:
        locks: LockState | None = load_locks(proj_dir)
    except FileNotFoundError:
        locks = None
    outcome.errors.extend(check_translation_against_locks(manifest, report, locks))

    lake_bin = shutil.which("lake")
    if check_challenge and not outcome.errors and lake_bin is not None:
        proc = subprocess.run(
            [lake_bin, "build", "Challenge"],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            outcome.errors.append(
                "Locked `lean/Challenge.lean` no longer elaborates against the new translation "
                "(did a target's signature change?):\n" + (proc.stdout + "\n" + proc.stderr).strip()
            )
    if remaining_stub_targets(proj_dir):
        outcome.notes.append("`rust/src/` still contains `todo!()` placeholders.")
    proof_path = lean_dir / "Proof.lean"
    if proof_path.exists() and has_scaffold_marker(proof_path.read_text(encoding="utf-8"), PLACEHOLDER_MARKER):
        outcome.notes.append("`lean/Proof.lean` is still the generated placeholder.")
    return outcome
