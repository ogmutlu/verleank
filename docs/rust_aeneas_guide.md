# Rust + Aeneas Guide (`verleank init --from rust`)

`verleank` can verify **safe Rust** directly: [Charon](https://github.com/AeneasVerif/charon) extracts
the crate, [Aeneas](https://github.com/AeneasVerif/aeneas) translates it into a pure Lean 4 model, and
you (or a coding agent) prove that model against a locked specification. The verified artifact is the
Rust crate itself, so there is **no FFI step** and nothing from `core/` (`SpecCore`, `pyspec`, the
Python transpiler) is involved.

```text
rust/src/spec.rs  or  lean/Spec.lean        (you write; LOCKED)
   │
   ▼  verleank sync          Charon + Aeneas → lean/<Crate>/{Types,Funs}.lean, Challenge.lean, locks
   ▼  verleank prompt --copy ──► coding agent writes rust/src/lib.rs + lean/Proof.lean
   ▼  verleank pbt           dependency-free `cargo test` property tests
   ▼  verleank translate     refresh the Lean model after every Rust edit
   ▼  verleank audit         zero-trust gate (locks, safe-Rust policy, re-translation, kernel replay)
```

---

## 1. Prerequisites

| Tool | Requirement |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` (same pin as the rest of `verleank`) |
| Aeneas | A **built** checkout whose `backends/lean/lean-toolchain` is `v4.36.0`: `bin/aeneas`, `backends/lean/.lake` (Aeneas + Mathlib build) |
| Charon | `<aeneas>/charon/bin/charon` (or `VERLEANK_CHARON_BIN`, or `charon` on `PATH`) |
| Rust | `cargo` on `PATH` (Charon drives its own pinned nightly through `rustup`) |
| `bwrap` | For the sandboxed `lake comparator` (as for every other `verleank audit`) |

The toolchain is located in this order: `--aeneas-dir PATH` → `[rust].aeneas_dir` in `verleank.toml` →
`$VERLEANK_AENEAS_DIR` / `$AENEAS_HOME` → `aeneas` on `PATH` → a sibling checkout `<verleank>/../aeneas`.
An explicitly configured location that is missing, unbuilt, or pinned to another Lean version is an
error; it is never silently skipped.

Projects reuse the prebuilt Aeneas + Mathlib packages through local `path` entries in
`lean/lake-manifest.json`. Lake never clones, never downloads a Mathlib cache, and never rebuilds
Mathlib: a first `verleank sync` takes about a minute, later ones a few seconds.

---

## 2. Two Workflows

### 2.1 Lean specification (default: `--spec lean`)

```bash
verleank init projects/my_crate --from rust
# edit lean/Spec.lean, rust/src/types.rs, and the signatures in rust/src/lib.rs
verleank sync projects/my_crate
```

`lean/Spec.lean` states contracts over the `Aeneas.Std` machine types that appear in the generated
`lean/<Crate>/Funs.lean`:

```lean
import Aeneas
import RustIsqrt.Types
open Aeneas Aeneas.Std Result

namespace Spec

def IsIsqrt (n r : Nat) : Prop := r * r ≤ n ∧ n < (r + 1) * (r + 1)

/-- Postcondition (required): arguments, then the result. -/
def isqrt_post (n : U64) (res : U64) : Prop := IsIsqrt n.val res.val

/-- Optional precondition: `def <t>_pre (args...) : Prop`. -/
end Spec
```

For every `Spec.<t>_post` there must be a crate-root function `pub fn <t>(...)` in `rust/src/lib.rs`
(a `todo!()` stub is enough to run `sync`). The obligation is

```lean
theorem <t>_correct (args...) [(h_pre : Spec.<t>_pre args)] :
    <Crate>.<t> args ⦃ res => Spec.<t>_post args res ⦄
```

`f args ⦃ res => P res ⦄` is Aeneas's **total-correctness** triple: `f args` terminates, does not
panic, does not overflow, and its result satisfies `P`.

How Rust signatures look in Lean:

| Rust | Lean (`Aeneas.Std`) |
|---|---|
| `u8 … u128`, `usize`, `i8 … isize` | `U8 … U128`, `Usize`, `I8 … Isize` (`x.val : Nat` / `Int`) |
| `bool`, `()` | `Bool`, `Unit` |
| `&T`, `T` | `T` (shared borrows are values) |
| `&mut T` argument | `T` argument **and** the updated value in the result (`fn f(x: &mut u64)` ⇒ `f (x : U64) : Result U64`; with a return value `Result (R × U64)`) |
| `&[T]`, `Vec<T>`, `[T; N]` | `Slice T`, `alloc.vec.Vec T`, `Array T N#usize` |
| `struct S { .. }` in `types.rs` | `<Crate>.types.S` (a Lean `structure`) |

**Verify existing code:** add `--lock-impl` (`verleank init <dir> --from rust --lock-impl` on a
directory that already contains `rust/`). Every file under `rust/src/` is then SHA-256 locked and only
`lean/Proof.lean` is left to write.

### 2.2 Rust specification (`--spec rust`)

```bash
verleank init projects/my_crate --from rust --spec rust
# edit rust/src/spec.rs (and rust/src/types.rs)
verleank sync projects/my_crate     # appends `todo!()` stubs to lib.rs for new targets
```

`rust/src/spec.rs` is ordinary executable Rust, translated by the same pipeline as the implementation:

```rust
/// Postcondition: arguments (by value or reference), then the result.
pub fn isqrt_post(n: u64, res: &u64) -> bool {
    let r = *res;
    r <= 4294967295 && r * r <= n && (r == 4294967295 || (r + 1) * (r + 1) > n)
}

/// Reference implementation: the target must return the same value.
pub fn gap_spec(a: u32, b: u32) -> u32 { b - a }

/// Optional precondition.
pub fn gap_pre(a: u32, b: u32) -> bool { a <= b }
```

| Declared in `spec.rs` | Obligation in `Challenge.lean` |
|---|---|
| `<t>_post` | `<Crate>.<t> args ⦃ res => <Crate>.spec.<t>_post args res ⦃ holds => holds = true ⦄ ⦄` |
| `<t>_spec` only | `<Crate>.spec.<t>_spec args ⦃ expected => <Crate>.<t> args ⦃ res => res = expected ⦄ ⦄` |
| `<t>_pre` | adds the hypothesis `(h_pre : <Crate>.spec.<t>_pre args = ok true)` |

Consequences worth knowing:

- The specification itself must be **total under the precondition**: the nested triple requires
  `<t>_post` / `<t>_spec` to terminate without panic or overflow. Write overflow-free contracts (as in
  `isqrt_post` above) or add a `<t>_pre`.
- When both `<t>_post` and `<t>_spec` exist, the postcondition is the proof obligation and the reference
  implementation is used as a PBT oracle only.
- `sync` generates `rust/tests/spec_pbt.rs`, which fuzzes every target against its executable contract.

---

## 3. Project Layout & Ownership

```text
projects/<name>/
├── verleank.toml                 # manifest (`[rust]`: spec_source, crate_name, namespace, lock_impl, aeneas_dir)
├── .verleank/locks.json          # SHA-256 locks + `rust_locked_decls` (locked Lean declaration snapshots)
├── prompts/agent_task.md         # generated agent prompt
├── rust/
│   ├── Cargo.toml                # [LOCKED]
│   ├── src/
│   │   ├── types.rs              # [USER / LOCKED] every type a specification mentions
│   │   ├── spec.rs               # [USER / LOCKED] executable contracts (`--spec rust`)
│   │   └── lib.rs                # [AGENT] implementation (LOCKED with `--lock-impl`)
│   └── tests/
│       ├── common/mod.rs         # [USER] SplitMix64 `Rng` + `Arbitrary` (no external crates)
│       ├── domain_pbt.rs         # [AGENT / USER] hand-written properties
│       └── spec_pbt.rs           # auto-generated (`--spec rust`)
└── lean/
    ├── lean-toolchain, lakefile.toml, lake-manifest.json   # derived; regenerated by sync/translate
    ├── <Crate>/Types.lean, Funs.lean, translation.json     # GENERATED by Charon + Aeneas — never edit
    ├── Spec.lean                 # [USER / LOCKED] (`--spec lean`)
    ├── Challenge.lean            # [LOCKED] exact theorem statements
    ├── comparator.json           # [LOCKED]
    └── Proof.lean                # [AGENT] one self-contained file
```

`lean/Proof.lean` must be a single file: the audit rebuilds the project from only the generated
translation, the locked files, and `Proof.lean`.

---

## 4. Writing Proofs

Start every proof file with `open Aeneas Aeneas.Std Result`.

| Tactic | Use |
|---|---|
| `unfold <Crate>.f` | expose a translated function body |
| `step` / `step*` | symbolically execute one / all monadic steps, discharging overflow side conditions |
| `step with lemma as ⟨x, hx⟩` | use a previously proved triple for a call |
| `scalar_tac` | linear arithmetic over machine integers (bounds included) |
| `split`, `simp_all` | case splits on `if` / `match` |
| `loop.spec_decr_nat measure inv` | `while` loops: termination measure + invariant |

A `while` loop becomes `<fn>_loop` (the fixpoint) and `<fn>_loop.body` (one iteration). The pattern
that works reliably is to prove the body **inline** under `loop.spec_decr_nat`:

```lean
private def IsqrtInv (n : U64) (s : U64 × U64) : Prop :=
  s.1.val < s.2.val ∧ s.2.val ≤ 4294967296 ∧
  s.1.val * s.1.val ≤ n.val ∧ n.val < s.2.val * s.2.val

private theorem isqrt_loop_spec (n lo hi : U64) (h : IsqrtInv n (lo, hi)) :
    RustIsqrt.isqrt_loop n lo hi ⦃ res => Spec.IsIsqrt n.val res.val ⦄ := by
  unfold RustIsqrt.isqrt_loop
  apply loop.spec_decr_nat
    (fun (s : U64 × U64) => s.2.val - s.1.val)   -- decreasing measure
    (fun s => IsqrtInv n s)                       -- invariant
  · intro ⟨lo, hi⟩ ⟨h_lt, h_hi, h_lo_sq, h_hi_sq⟩
    simp only [RustIsqrt.isqrt_loop.body, IsqrtInv] at *
    step*
    · -- `mid * mid` does not overflow
      have h_mid : mid.val ≤ 4294967295 := by scalar_tac
      have := Nat.mul_le_mul h_mid h_mid
      scalar_tac
    · scalar_tac
    · scalar_tac
    · have h_eq : hi.val = lo.val + 1 := by scalar_tac
      simp only [Spec.IsIsqrt]; rw [← h_eq]; exact ⟨h_lo_sq, h_hi_sq⟩
  · exact h
```

For `--spec rust` obligations, unfold both sides and step through the contract first:

```lean
theorem gap_correct (a : U32) (b : U32) (h_pre : RsDemo.spec.gap_pre a b = ok true) :
    RsDemo.spec.gap_spec a b ⦃ expected => RsDemo.gap a b ⦃ res => res = expected ⦄ ⦄ := by
  simp [RsDemo.spec.gap_pre] at h_pre
  unfold RsDemo.spec.gap_spec RsDemo.gap
  step*
  split <;> step*
```

The complete worked example is [`projects/rust_isqrt/`](../projects/rust_isqrt) (a loop, a `&mut`
function, and a function returning a locked `struct`).

Notes for this Aeneas revision: `scalar_tac` treats products of variables as opaque, so state
non-linear facts explicitly (`Nat.mul_le_mul`, `ring`); stating a separate lemma about
`<fn>_loop.body` and applying it under `loop.spec_decr_nat` fails to unify, so keep the body proof
inline; `#setup_aeneas_simps` is deprecated and unnecessary.

---

## 5. Property Tests

`verleank pbt` runs `cargo test` on the crate with `RUSTFLAGS="-F unsafe-code"`. The generated
`rust/tests/common/mod.rs` provides a deterministic SplitMix64 `Rng` and a boundary-biased `Arbitrary`
trait for integers, `bool`, `char`, `String`, `Vec`, `Option`, arrays, and tuples, so tests need no
external crates and no network. Implement `Arbitrary` for your own types in that file (it is yours and
is never overwritten).

Run properties before investing in proofs: a `todo!()` stub or a wrong implementation fails in seconds.
`spec_pbt.rs` is regenerated by `sync` while its first line is the `// verleank:autogen` marker; it
skips targets with `&mut` arguments, borrowed results, or generics (cover those in `domain_pbt.rs`).

---

## 6. What `verleank audit` Checks

| # | Check | What it rules out |
|---|---|---|
| 1 | `spec_locks` | Any edit to the spec, `types.rs`, `Cargo.toml`, `Challenge.lean`, `comparator.json` (and all of `rust/src/` with `--lock-impl`) |
| 2 | `rust_escape_scan` | `unsafe`, raw pointers, `extern`, linkage attributes, inline asm, `#[path]`, `include!*`, `env!`, every `cfg` except exactly `#[cfg(test)]`, `build.rs`, proc-macro crates, a relocated `[lib] path`, `.cargo/config*`, leftover `todo!()`; then `cargo check` with `-F unsafe-code` |
| 3 | `retranslate_determinism` | Hand-edited or stale `lean/<Crate>/` (a fresh Charon + Aeneas run must match byte-for-byte, with no extra files), and any change to the Lean text generated from locked Rust sources |
| 4 | `source_escape_scan` | `sorry`, `axiom`, `native_decide`, `unsafe`, … or the unfinished placeholder in `Proof.lean` |
| 5 | `lean_sandbox` | Agent Lean code (elaboration, `#print axioms`) touching anything outside the workspace's `.lake/`: every Lean step runs in `bwrap` with no network, `$HOME` hidden and an empty environment (`--allow-unsandboxed` marks the audit TAINTED) |
| 5 | `lake_build` | A broken workspace |
| 6 | `spec_equiv_and_axioms` | Non-standard axioms (in a workspace built from scratch), and a specification whose meaning depends on agent-editable Rust |
| 7 | `lake_comparator` | Anything short of an independent `bwrap`-sandboxed kernel replay of the exact `Challenge.lean` statements |
| 8 | `rust_cargo_pbt` | Failing property tests |
| 9 | `spec_fingerprint` | Re-locking a changed spec: `locks.json` is agent-writable, so pass the fingerprint recorded after your review as `--expect-fingerprint <sha256>` (covers locked files and the locked Rust declaration snapshots) |

Static gates run first, and a crate that fails the safe-Rust policy is never handed to cargo or
Charon. Checks 6–7 run in a throwaway stage that contains only the fresh translation, the locked
files, and `Proof.lean`; the project's own `.lake` is never trusted. The stage hardlinks the prebuilt
Aeneas + Mathlib `.olean`s (so it is created in seconds); it lives under `<project>/.verleank/` when
that is on the same filesystem as the Aeneas checkout, otherwise under `<aeneas>/backends/lean/.lake/`,
and is always removed afterwards.

### Why the specification cannot be bypassed

- **Shadowing a locked module** (replacing `pub mod spec;` by an inline `mod spec { … }`, macro tricks,
  …) leaves `spec.rs` untouched on disk, but changes what Aeneas generates. `sync` records the SHA-256
  of the exact Lean text emitted for every declaration originating from `types.rs` / `spec.rs`
  (`rust_locked_decls`); `translate` and `audit` require the same snapshot.
- **Specifications calling agent code**: `sync` and `audit` inspect Lean's elaborated `Environment` and
  require that everything a locked declaration, `Spec.lean`, or a `Challenge` theorem statement refers
  to is itself generated from a locked Rust source (the only exception is a theorem naming its own
  target). Put every type and helper a specification needs into `types.rs` / `spec.rs`.
- **Code Charon does not see**: all conditional compilation and source indirection is banned, so
  `cargo build` compiles exactly the code that was translated.

### Trusted computing base

You trust: the locked specification (`lean/Spec.lean` or `rust/src/spec.rs`, plus `types.rs`),
`Challenge.lean`, the Lean kernel, and **Charon + Aeneas** as a faithful Rust → Lean translation
(reported with their versions in the audit's TCB footprint), including the Aeneas Lean library's
models of the Rust standard library. You do not trust `lib.rs`, the generated Lean files, or
`Proof.lean`.

---

## 7. Limitations

- Only the safe-Rust subset Aeneas supports: no `unsafe`, trait objects, closures capturing mutable
  state, interior mutability, concurrency, or unmodelled `std` / external-crate APIs. An unsupported
  item makes Aeneas emit an opaque template, which `verleank` rejects with the offending names.
- Verification targets must be **monomorphic crate-root functions** (generic helpers are fine).
- No FFI and no Python packaging: `verleank ffi` rejects Rust projects.
- Lean `Plausible` and Python Hypothesis suites do not apply; properties run with `cargo test`.
- `--no-compile` has no effect on Rust projects: `sync` needs Lean to read exact signatures.

## 8. Troubleshooting

| Symptom | Fix |
|---|---|
| `Charon + Aeneas toolchain not found` | Build Aeneas next to `verleank`, or pass `--aeneas-dir` / set `VERLEANK_AENEAS_DIR` |
| `is pinned to … but verleank requires …` | Check out an Aeneas revision on Lean `v4.36.0` and rebuild `backends/lean` |
| `Charon failed to extract the Rust crate` | Run `cargo check` in `rust/`; the compiler error is included |
| `Aeneas emitted external/opaque declaration templates` | Remove the unsupported `std` / external API call |
| `Signature mismatch for target` | The contract's parameters must equal the function's parameters (plus the result for `_post`) |
| `The locked specification is not self-contained` | Move the named type / helper into `types.rs` or `spec.rs` |
| `Locked Lean declaration … changed` | The locked module was shadowed or its meaning changed; restore `lib.rs` or re-run `sync` (as the spec owner) |
| `Staged Aeneas Lean library is not up to date` | Run `lake build` in `<aeneas>/backends/lean` |
