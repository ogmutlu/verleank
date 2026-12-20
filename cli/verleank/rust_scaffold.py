"""Scaffolding (`init`), synchronization (`sync`), and re-translation (`translate`) for Rust + Aeneas projects.

Workflows (both `verleank init --from rust`):
- `--spec lean` (default): locked `lean/Spec.lean` (`Spec.<t>_post` / `Spec.<t>_pre` over `Aeneas.Std`
  types) + agent-written safe Rust in `rust/src/lib.rs` (or a pre-existing crate with `--lock-impl`).
- `--spec rust`: locked executable `rust/src/spec.rs` (`<t>_post` / `<t>_spec` / `<t>_pre`) translated by
  the same Charon + Aeneas pipeline as the implementation.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

from verleank.aeneas import (
    LOCKED_RUST_SOURCES,
    AeneasError,
    AeneasToolchain,
    RustSignature,
    TranslationReport,
    diff_locked_decls,
    extract_decl_sources,
    extract_locked_decl_hashes,
    lean_type_to_rust_type,
    pascal_case,
    resolve_aeneas_toolchain,
    rust_crate_name,
    translate_rust_crate,
    write_aeneas_lake_config,
)
from verleank.analyze import (
    AnalysisError,
    analyze_rust_project,
    check_locked_spec_closure,
    inspect_rust_lean_env,
)
from verleank.manifest import (
    LockState,
    ProjectManifest,
    SpecSource,
    TargetSpec,
    load_locks,
    load_manifest,
    manifest_path,
    save_locks,
    save_manifest,
    sha256_file,
)
from verleank.prompt_gen import write_agent_prompt
from verleank.scaffold import (
    PLACEHOLDER_MARKER,
    SyncReport,
    _lean_binders,
    _set_writable,
    _write_if_missing_or_marker,
    _write_locked,
    has_scaffold_marker,
)
from verleank.scanner import strip_rust_comments_and_strings, validate_rust_crate_policy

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
    return f"{manifest.rust_namespace}.spec." if manifest.effective_spec_source == "rust" else "Spec."


def _app(head: str, args: list[str]) -> str:
    return " ".join([head, *args])


def rust_theorem_binders(manifest: ProjectManifest, t: TargetSpec) -> str:
    """Binder list of `<t>_correct` (arguments + optional precondition hypothesis)."""
    args = [n for n, _ in t.lean_params]
    binders = _lean_binders(t.lean_params)
    if t.has_pre:
        pre_call = _app(f"{_spec_prefix(manifest)}{t.name}_pre", args)
        hyp = f"(h_pre : {pre_call} = ok true)" if manifest.effective_spec_source == "rust" else f"(h_pre : {pre_call})"
        binders = f"{binders} {hyp}".strip()
    return binders


def rust_theorem_statement(manifest: ProjectManifest, t: TargetSpec) -> str:
    """Conclusion of `<t>_correct` as an Aeneas total-correctness triple."""
    ns = manifest.rust_namespace
    prefix = _spec_prefix(manifest)
    args = [n for n, _ in t.lean_params]
    impl_call = _app(f"{ns}.{t.name}", args)
    if manifest.effective_spec_source == "lean":
        return f"{impl_call} ⦃ res => {_app(f'{prefix}{t.name}_post', [*args, 'res'])} ⦄"
    if t.has_post:
        post_call = _app(f"{prefix}{t.name}_post", [*args, "res"])
        return f"{impl_call} ⦃ res => {post_call} ⦃ holds => holds = true ⦄ ⦄"
    spec_call = _app(f"{prefix}{t.name}_spec", args)
    return f"{spec_call} ⦃ expected => {impl_call} ⦃ res => res = expected ⦄ ⦄"


def _lean_imports(manifest: ProjectManifest) -> list[str]:
    ns = manifest.rust_namespace
    imports = ["import Aeneas", f"import {ns}.Types", f"import {ns}.Funs"]
    if manifest.effective_spec_source == "lean":
        imports.append("import Spec")
    return imports


def _render_theorem(manifest: ProjectManifest, t: TargetSpec) -> list[str]:
    binders = rust_theorem_binders(manifest, t)
    head = f"theorem {t.name}_correct {binders}".rstrip()
    return [f"{head} :", f"    {rust_theorem_statement(manifest, t)} := by", "  sorry"]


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
    for t in manifest.targets:
        lines.append("")
        lines.extend(_render_theorem(manifest, t))
        names.append(f"{t.name}_correct")
    return "\n".join(lines) + "\n", names


def render_rust_comparator_config(theorem_names: list[str]) -> str:
    cfg = {
        "challenge_module": "Challenge",
        "solution_module": "Proof",
        "theorem_names": theorem_names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }
    return json.dumps(cfg, indent=2) + "\n"


def render_rust_proof_stub(manifest: ProjectManifest) -> str:
    """Starter `lean/Proof.lean` (agent-owned; regenerated only while it carries the placeholder)."""
    ns = manifest.rust_namespace
    lines: list[str] = [
        *_lean_imports(manifest),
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
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Rust PBT harness (`rust/tests/spec_pbt.rs`, `--spec rust` only)
# ---------------------------------------------------------------------------


def _harness_arg(name: str, mode: str) -> str:
    return f"&{name}" if mode == "ref" else f"{name}.clone()"


def render_spec_pbt_rs(manifest: ProjectManifest, signatures: dict[str, RustSignature]) -> str:
    """Auto-generated dependency-free PBT harness checking `lib.rs` against executable `spec.rs`."""
    crate = manifest.rust_crate_name
    ns = manifest.rust_namespace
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
        fn_sig = signatures.get(f"{crate}::{t.name}")
        pre_sig = signatures.get(f"{crate}::spec::{t.name}_pre") if t.has_pre else None
        post_sig = signatures.get(f"{crate}::spec::{t.name}_post") if t.has_post else None
        ref_sig = signatures.get(f"{crate}::spec::{t.name}_spec") if t.body == "executable" else None

        skip_reason = ""
        owned_types: list[str] = []
        if fn_sig is None or (t.has_pre and pre_sig is None) or (t.has_post and post_sig is None):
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
            except AeneasError as exc:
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
# `verleank init --from rust`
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
    spec_source: SpecSource = "lean",
    lock_impl: bool = False,
    aeneas_dir: str | None = None,
    force: bool = False,
) -> ProjectManifest:
    """Create a Rust + Aeneas project (keeps a pre-existing `rust/` crate untouched)."""
    if spec_source not in ("lean", "rust"):
        raise ValueError("Rust projects support `--spec lean` or `--spec rust` only.")
    proj_dir = project_dir.resolve()
    if manifest_path(proj_dir).exists() and not force:
        raise FileExistsError(f"Project already initialized at {proj_dir} (use `--force` to overwrite).")

    proj_name = name or proj_dir.name
    manifest = ProjectManifest(
        name=proj_name,
        origin="rust",
        idiomatic_spec=False,
        spec_source=spec_source,
        lock_impl=lock_impl,
    )
    if aeneas_dir is not None and aeneas_dir != "":
        toolchain = resolve_aeneas_toolchain(aeneas_dir)
        manifest.aeneas_dir = str(toolchain.aeneas_dir)

    rust_dir = proj_dir / "rust"
    lean_dir = proj_dir / "lean"
    for d in (proj_dir / ".verleank", proj_dir / "prompts", rust_dir / "src", rust_dir / "tests" / "common", lean_dir):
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
        mods = "pub mod spec;\npub mod types;\n" if spec_source == "rust" else "pub mod types;\n"
        body = _STARTER_ISQRT_IMPL if lock_impl else _STARTER_ISQRT_STUB
        _write_new(
            rust_dir / "src" / "lib.rs",
            _STARTER_LIB_RS.format(name=proj_name, ns=namespace, mods=mods, body=body),
            force=force,
        )
        _write_new(rust_dir / "src" / "types.rs", _STARTER_TYPES_RS.format(name=proj_name), force=force)
        if spec_source == "rust":
            _write_new(rust_dir / "src" / "spec.rs", _STARTER_SPEC_RS.format(name=proj_name), force=force)

    if spec_source == "lean":
        spec_body = _STARTER_LEAN_SPEC_ISQRT if starter_demo else _STARTER_LEAN_SPEC_EMPTY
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
    rels.append("rust/src/spec.rs" if manifest.effective_spec_source == "rust" else "lean/Spec.lean")
    if (rust_dir / "src" / "types.rs").exists():
        rels.append("rust/src/types.rs")
    if manifest.lock_impl:
        for p in sorted((rust_dir / "src").rglob("*.rs")):
            rel = p.relative_to(project_dir).as_posix()
            if rel not in rels:
                rels.append(rel)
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
    lean_dir: Path, manifest: ProjectManifest, namespace: str, toolchain: AeneasToolchain
) -> None:
    write_aeneas_lake_config(
        lean_dir,
        manifest.safe_pkg_name,
        namespace,
        toolchain,
        with_spec=manifest.effective_spec_source == "lean",
    )


def sync_rust_project(
    project_dir: Path,
    *,
    aeneas_dir: str | None = None,
    timeout_s: float = 600.0,
) -> SyncReport:
    """Translate the crate, lock the specification, and generate `Challenge.lean` + scaffolds."""
    proj_dir = project_dir.resolve()
    existing = load_manifest(proj_dir)
    if not existing.is_rust_project:
        raise ValueError(f"`{proj_dir}` is not a Rust + Aeneas project.")
    toolchain = resolve_aeneas_toolchain(aeneas_dir, manifest_aeneas_dir=existing.aeneas_dir)
    if aeneas_dir is not None and aeneas_dir != "":
        existing.aeneas_dir = str(toolchain.aeneas_dir)
    rust_dir = proj_dir / "rust"
    lean_dir = proj_dir / "lean"
    spec_source = existing.effective_spec_source
    notes: list[str] = []

    crate = rust_crate_name(rust_dir)
    namespace = rust_namespace_for(crate)
    _policy_or_raise(rust_dir, allow_todo=True)

    lib_rs = rust_dir / "src" / "lib.rs"
    if spec_source == "rust":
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
    else:
        spec_lean = lean_dir / "Spec.lean"
        if not spec_lean.exists():
            raise FileNotFoundError(f"Missing Lean specification: {spec_lean}")
        _set_writable(spec_lean)

    # Drop the generated module directory of a previous crate name.
    if existing.rust_namespace and existing.rust_namespace != namespace:
        stale = lean_dir / existing.rust_namespace
        if stale.is_dir() and (stale / "Funs.lean").exists():
            shutil.rmtree(stale)

    report = translate_rust_crate(rust_dir, lean_dir / namespace, namespace, toolchain, timeout_s=timeout_s)
    existing.rust_crate_name = crate
    existing.rust_namespace = namespace
    _refresh_lake_config(lean_dir, existing, namespace, toolchain)

    decl_sources = extract_decl_sources(report.types_lean, report.funs_lean, namespace)
    env_decls = inspect_rust_lean_env(
        lean_dir, namespace, with_spec=spec_source == "lean", timeout_s=timeout_s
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
    )
    manifest = analysis.manifest
    notes.extend(analysis.notes)

    if spec_source == "rust":
        for t in manifest.targets:
            for suffix, present in (("_pre", t.has_pre), ("_post", t.has_post), ("_spec", t.body == "executable")):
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

    challenge_src, theorem_names = render_rust_challenge(manifest)
    challenge_path = lean_dir / "Challenge.lean"
    _write_locked(challenge_path, challenge_src)
    _write_locked(lean_dir / "comparator.json", render_rust_comparator_config(theorem_names))
    _write_if_missing_or_marker(lean_dir / "Proof.lean", render_rust_proof_stub(manifest), PLACEHOLDER_MARKER)

    tests_dir = rust_dir / "tests"
    _write_new(tests_dir / "common" / "mod.rs", _PBT_COMMON_RS, force=False)
    _write_new(
        tests_dir / "domain_pbt.rs",
        _DOMAIN_PBT_HEADER.format(name=manifest.name) + _DOMAIN_PBT_EMPTY,
        force=False,
    )
    if spec_source == "rust":
        _write_if_missing_or_marker(
            tests_dir / "spec_pbt.rs",
            render_spec_pbt_rs(manifest, report.rust_signatures),
            RUST_AUTOGEN_HEADER,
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

    locked_files = {rel: sha256_file(proj_dir / rel) for rel in rust_locked_relpaths(proj_dir, manifest)}
    save_manifest(proj_dir, manifest)
    save_locks(
        proj_dir,
        LockState(
            files=locked_files,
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
        raise ValueError("`verleank translate` only applies to Rust + Aeneas projects (`--from rust`).")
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
