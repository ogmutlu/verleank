# Rust + Aeneas Guide (`verleank init --impl rust`)

`verleank` can verify **safe Rust** directly: [Charon](https://github.com/AeneasVerif/charon) extracts
the crate, [Aeneas](https://github.com/AeneasVerif/aeneas) translates it into a pure Lean 4 model, and
you (or a coding agent) prove that model against a locked specification — written in Lean
(`--spec lean --impl rust`), Rust (`--spec rust --impl rust`, default `--spec-mode direct`, with
optional `idiomatic` or user-locked `extend`), or strict Python (`--spec python --impl rust`, default
`--spec-mode idiomatic`, with optional user-locked `extend` or `direct`), alongside optional `TimeM`
worst-case complexity proofs, external bug hunting via `verleank hunt`, zero-copy PyO3 + `rust-numpy`
Python drop-ins via `verleank ffi`, and verified-optimization benchmarking via `verleank bench`. All
Rust tooling lives in `cli/verleank/` without modifying `core/`.

```text
spec/spec.py  or  rust/src/spec.rs  or  lean/Spec.lean        (you write; LOCKED)
   │
   ▼  verleank hunt          (optional) fuzz external SUT (`pbt/sut.py`) with SIGKILL watchdog + coverage
   ▼  verleank sync          Charon + Aeneas → lean/<Crate>/, Challenge.lean, locks, playground.py, prompt
   ▼  verleank prompt --copy ──► coding agent writes rust/src/lib.rs + lean/Proof.lean (+ Spec/SpecEquiv)
   ▼  verleank pbt           `cargo test` (-F unsafe-code) + Python Hypothesis PBT (if --spec python)
   ▼  verleank translate     refresh the Lean model after every Rust edit
   ▼  verleank ffi           (optional) zero-copy PyO3 + rust-numpy Python drop-in + binary PBT
   ▼  verleank bench         (optional) multi-scenario benchmarks, baselines, speedup gates & release ASM
   ▼  verleank audit         zero-trust gate (locks, safe Rust, re-translation, TimeM, bwrap comparator, FFI)
```

---

## 1. Prerequisites

| Tool | Requirement |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` (same pin as the rest of `verleank`) |
| Aeneas | A **built** checkout whose `backends/lean/lean-toolchain` is `v4.36.0`: `bin/aeneas`, `backends/lean/.lake` (Aeneas + Mathlib build) |
| Charon | `<aeneas>/charon/bin/charon` (or `VERLEANK_CHARON_BIN`, or `charon` on `PATH`) |
| Rust | `cargo` on `PATH` (Charon drives its own pinned nightly through `rustup`) |
| `bwrap` | For the sandboxed `lake comparator`, `cargo`, Charon and property tests in `verleank audit` |

The toolchain is located in this order: `--aeneas-dir PATH` → `[rust].aeneas_dir` in `verleank.toml` →
`$VERLEANK_AENEAS_DIR` / `$AENEAS_HOME` → `aeneas` on `PATH` → a sibling checkout `<verleank>/../aeneas`.
An explicitly configured location that is missing, unbuilt, or pinned to another Lean version is an
error; it is never silently skipped.

Projects reuse the prebuilt Aeneas + Mathlib packages through local `path` entries in
`lean/lake-manifest.json`. Lake never clones, never downloads a Mathlib cache, and never rebuilds
Mathlib: a first `verleank sync` takes about a minute, later ones a few seconds.

---

## 2. Three Specification Modes

### 2.1 Lean specification (`--spec lean --impl rust`)

```bash
verleank init projects/my_crate --spec lean --impl rust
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
(a `todo!()` stub is enough to run `sync`). You may also declare standalone `def <name>_prop (args...) : Prop`
theorem obligations inside `namespace Spec`. The per-target obligation is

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
| `enum E { .. }` in `types.rs` | `<Crate>.types.E` (a Lean `inductive`; variant fields lose their names) |

**Verify existing code:** add `--lock-impl` (`verleank init <dir> --spec lean --impl rust --lock-impl` on a
directory that already contains `rust/`). Every file under `rust/src/` is then SHA-256 locked and only
`lean/Proof.lean` is left to write.

### 2.2 Rust specification (`--spec rust --impl rust`)

```bash
verleank init projects/my_crate --spec rust --impl rust                       # default: --spec-mode direct
verleank init projects/my_crate --spec rust --impl rust --spec-mode idiomatic # agent writes Spec.lean + ↔ SpecEquiv
verleank init projects/my_crate --spec rust --impl rust --spec-mode extend    # user owns & locks Spec.lean + → SpecEquiv
# edit rust/src/spec.rs (and rust/src/types.rs; plus lean/Spec.lean if --spec-mode extend)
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

### 2.3 Python specification (`--spec python --impl rust`)

```bash
verleank init projects/my_crate --spec python --impl rust                     # default: --spec-mode idiomatic
verleank init projects/my_crate --spec python --impl rust --spec-mode extend  # user owns & locks Spec.lean (→)
verleank init projects/my_crate --spec python --impl rust --spec-mode direct  # direct GeneratedSpec + RustBridge
# edit spec/spec.py (and lean/Spec.lean if --spec-mode extend) and signatures in rust/src/lib.rs
verleank sync projects/my_crate
```

`spec/spec.py` uses pure total immutable `pyspec` (`@target`, `@requires`, `@ensures`, `@spec`) and is
transpiled to locked `lean/GeneratedSpec.lean` alongside locked `lean/RustBridge.lean` (mapping
`Aeneas.Std` fixed-width scalars `I8`..`I128`/`U8`..`U128`/`Isize`/`Usize`, `Slice`, `alloc.vec.Vec`,
`Option`, and tuples to mathematical `Int`/`Array`/`Option`/`Prod`).

**Your own types.** A frozen dataclass in `spec.py` corresponds to the Rust struct with the same name, and a
union of dataclasses to the enum with the same name. Define them in `rust/src/types.rs`:

```python
@dataclass(frozen=True)                      # pub struct Point { pub x: i64, pub y: i64 }
class Point:                                 #
    x: int                                   # pub enum Shape {
    y: int                                   #     Empty,
                                             #     Mark(Point),   // or Mark { x: i64, y: i64 }
Shape: TypeAlias = Circle | Mark | Empty     #     Circle { center: Point, radius: u32 },
                                             # }
```

- Fields and variants are matched **by name**, in any order, and `sync` stops if a name is missing on
  either side. Fields must have names: `struct Point(i64, i64)` is rejected, because nothing would reveal
  two swapped fields of the same type. A variant that only wraps a struct uses the struct's field names.
- `sync` adds one function per type to the locked `RustBridge.lean` (`RustBridge.toSpec_Point`), and
  `audit` derives the file again from `spec.py` and a fresh Charon run.
- Direct recursion through `Box` works (`Tree = Leaf | Node`); recursion through a list, an `Option` or a
  second type does not. Generic types are not supported in specifications.
- Python integers are unbounded, so state a narrower Rust range in `@requires` (for `radius: u32`,
  `0 <= r and r < 4294967296`). Otherwise the generated FFI tests try values that Rust cannot hold.

- **`--spec-mode idiomatic` (default for `--spec python`):** The agent writes a clean, readable
  `lean/Spec.lean` directly in **Aeneas types** (`I64`, `Usize`, `Slice`, `alloc.vec.Vec`,
  `<Crate>.Types` — matching `--spec lean`, never importing `GeneratedSpec`, `RustBridge`, `<Crate>.Funs`,
  `TimedFuns`, `TimeM`, `SpecEquiv`, or `Proof`) and proves adapter equivalences in `lean/SpecEquiv.lean`
  bridging `Spec.*` and locked `GeneratedSpec.*` through `RustBridge` (`_pre_equiv`, `_post_equiv`, and
  `_time_bound_equiv`). Main theorems in `Challenge.lean` (`*_correct`, `*_time_bound`) are stated purely
  in `Spec` language with zero `RustBridge`/`GeneratedSpec` clutter, and `Proof.lean` proves directly
  against `Spec.*`.
- **`--spec-mode extend` (user-owned locked `lean/Spec.lean`):** You own and SHA-256-lock **both**
  `spec/spec.py` and `lean/Spec.lean` (or graduate later via `verleank sync <dir> --spec-mode extend`).
  `Challenge.lean` directly does `import Spec` (zero `Spec.* := sorry` holes), `SpecEquiv.lean` proves
  only **one-way Hoare-consequence implications** (`GeneratedSpec.pre → Spec.pre`,
  `Spec.post → GeneratedSpec.post`, `Spec.time_bound ≤ GeneratedSpec.time_bound`), and `Spec.lean` may
  add extra Lean-only `Spec.<extra>_post` Rust targets (no `SpecEquiv` needed) and standalone
  `Spec.<name>_prop : Prop` obligations.
- **`--spec-mode direct`:** Skips `Spec.lean` and `SpecEquiv.lean` and proves directly against
  `GeneratedSpec.lean` + `RustBridge`.
- **Optional worst-case loop complexity (`TimeM`):** Declaring `@spec def <t>_time_bound(...) -> int`
  (or `def Spec.<t>_time_bound ... : Nat` in `--spec lean`) unlocks locked `lean/TimeM.lean` +
  mechanically derived `lean/TimedFuns.lean` (rewriting `Aeneas.Std.loop` to `TimeM.loopIter` without
  modifying `lean/<Crate>/`), adds a locked `<t>_time_bound` theorem to `Challenge.lean`, and enables an
  Environment-level `time_complexity_policy` check forbidding hidden inner loops or recursion.
- **External bug hunting (`verleank hunt`):** Place an untrusted library adapter (`sut_<target>`, plus
  optional `strategy_<target>`) in `pbt/sut.py` and run `verleank hunt <dir> --with numpy --coverage --save`.
  Calls run in a warm isolated worker guarded by a `SIGKILL` watchdog timeout; shrunk counterexamples are
  persisted to `pbt/counterexamples.json` and replayed automatically against the verified FFI drop-in.
- **Zero-copy PyO3 + `rust-numpy` FFI (`verleank ffi`):** Generates an isolated `dist/py_bridge/` `cdylib`
  (`pyo3 = "0.25"`, `numpy = "0.25"`, `lto = "thin"`, optional `--native-cpu`) depending on `../../rust` by
  path so `rust/` stays dependency-free and `-F unsafe-code`. 1D C-contiguous NumPy arrays are borrowed
  zero-copy as `&[T]` and `Vec<T>` returns zero-copy via `into_pyarray`, while `dist/<pkg>_ffi.py`
  can check decidable `@requires` preconditions (`CHECK_REQUIRES = True`, off by default) and powers
  `playground.py`. Before it builds, `ffi` translates `rust/` again and compares the result with `lean/<Crate>/`,
  so Rust code that changed after the proof is refused (`--allow-unverified` skips this).
- **Verified-optimization benchmarking (`verleank bench` & `verleank prompt --optimize`):** Benchmarks
  `dist/<pkg>_ffi.py` (showing wrapper vs. raw `_NATIVE` timings) against `pbt/bench.py` / `pbt/sut.py` /
  `@oracle`, checks output equivalence, saves verified baselines (`--save-baseline` / `--compare`),
  enforces `[bench].min_speedup` (`--check`), locks `pbt/bench.py` + `pbt/sut.py` when `[bench].lock = true`,
  and inspects release assembly for `DIV/REM` vs. `SIMD` instructions (`--asm`).

---

## 3. Project Layout & Ownership

```text
projects/<name>/
├── verleank.toml                 # manifest (`[rust]`, optional `[hunt]` and `[bench]`)
├── .verleank/
│   ├── locks.json                # SHA-256 locks + `rust_locked_decls` + FFI artifact hashes
│   └── bench_baseline.json       # optional verified baseline timings (`verleank bench --save-baseline`)
├── spec/spec.py                  # [USER / LOCKED] Python spec (`--spec python`)
├── pbt/
│   ├── test_spec_pbt.py          # auto-generated Hypothesis suite (`--spec python`)
│   ├── sut.py                    # [USER] optional external SUT adapter (`verleank hunt` / `bench`)
│   ├── bench.py                  # [USER] optional multi-scenario benchmarks (lockable via `[bench].lock`)
│   └── counterexamples.json      # saved bug-hunt counterexamples replayed by FFI, PBT, playground & audit
├── prompts/
│   ├── agent_task.md             # generated verification prompt
│   └── optimize_task.md          # generated verified-optimization prompt (`verleank prompt --optimize`)
├── playground.py                 # auto-generated Python drop-in playground (for FFI targets)
├── dist/                         # optional PyO3 `py_bridge/` crate, `.so` & `<pkg>_ffi.py` wrapper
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
    ├── GeneratedSpec.lean, RustBridge.lean                 # [LOCKED] (`--spec python`)
    ├── TimeM.lean, TimedFuns.lean                          # [LOCKED] (when `<t>_time_bound` declared)
    ├── Spec.lean                 # [USER / LOCKED] (`--spec lean` / `extend`) or [AGENT] idiomatic spec (`idiomatic`)
    ├── SpecEquiv.lean            # [AGENT] `Spec ↔` (`idiomatic`) or `Spec →` (`extend`) primary spec
    ├── Challenge.lean            # [LOCKED] exact theorem statements (imports `Spec` directly in `--spec lean` & `extend`)
    ├── comparator.json           # [LOCKED]
    └── Proof.lean                # [AGENT] one self-contained file
```

`lean/Proof.lean` (plus `Spec.lean` / `SpecEquiv.lean` when enabled by `--spec-mode`)
must be self-contained: the audit rebuilds the project from scratch using only the fresh translation,
locked files, and those files.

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

Worked examples:
- [`projects/rust_isqrt/`](../projects/rust_isqrt) — `--spec lean` with a `while` loop, `&mut u64`, and locked `struct`.
- [`projects/numpy_verified/`](../projects/numpy_verified) — `--spec python` (idiomatic `Spec.lean` + `SpecEquiv.lean`) with `TimeM` complexity proofs (`TimeM.loopIter_spec_decr`), Barrett modular reduction, zero-copy PyO3/`rust-numpy` FFI, and `verleank bench` optimization.
- [`projects/yaml_verified/`](../projects/yaml_verified) — `--spec python --spec-mode direct` with a loop that appends to a `Vec`; the same contract is also proved for a Lean implementation ([comparison](yaml_case_study.md)).

Notes for this Aeneas revision: `scalar_tac` treats products of variables as opaque, so state
non-linear facts explicitly (`Nat.mul_le_mul`, `ring`); stating a separate lemma about
`<fn>_loop.body` and applying it under `loop.spec_decr_nat` fails to unify, so keep the body proof
inline; `#setup_aeneas_simps` is deprecated and unnecessary.

---

## 5. Property Tests

`verleank pbt` runs `cargo test` on the crate with `RUSTFLAGS="-F unsafe-code"`. The generated
`rust/tests/common/mod.rs` provides a deterministic SplitMix64 `Rng` and a boundary-biased `Arbitrary`
trait for integers, `bool`, `char`, `String`, `Vec`, `Option`, arrays, and tuples, so tests need no
external crates and no network. `spec_pbt.rs` also gets an `Arbitrary` for each struct and enum it needs.
Implement `Arbitrary` yourself in `common/mod.rs` (it is yours and is never overwritten) to control the
values, or for recursive types; the generated harness then uses yours.

Run properties before investing in proofs: a `todo!()` stub or a wrong implementation fails in seconds.
`spec_pbt.rs` is regenerated by `sync` while its first line is the `// verleank:autogen` marker; it
skips targets with `&mut` arguments, borrowed results, or generics (cover those in `domain_pbt.rs`).

---

## 6. What `verleank audit` Checks

| # | Check | What it rules out |
|---|---|---|
| 1 | `spec_locks` | Any edit to the spec, `types.rs`, `Cargo.toml`, `Challenge.lean`, `comparator.json`, locked `RustBridge`/`TimeM`/`TimedFuns`, locked `pbt/{bench,sut}.py` (when `[bench].lock = true`), or `rust/src/` (`--lock-impl`) |
| 2 | `retranspile_determinism` | (`--spec python`) Stale or tampered `GeneratedSpec.lean` / `GeneratedTypes.lean` |
| 3 | `rust_escape_scan` | `unsafe`, raw pointers, `extern`, linkage attributes, inline asm, `#[path]`, `include!*`, `env!`, every `cfg` except exactly `#[cfg(test)]`, `build.rs`, proc-macro crates, dependencies and any other `Cargo.toml` table that can run code at build time, a relocated `[lib] path`, `.cargo/config*`, `rust-toolchain*`, an enclosing Cargo workspace, leftover `todo!()`; then `cargo check` with `-F unsafe-code` |
| 4 | `retranslate_determinism` | Hand-edited or stale `lean/<Crate>/` (a fresh Charon + Aeneas run must match byte-for-byte, with no extra files), changed `RustBridge.lean` / `TimedFuns.lean`, and any change to the Lean text generated from locked Rust sources |
| 5 | `source_escape_scan` | `sorry`, `axiom`, `native_decide`, `unsafe`, … or unfinished placeholders in `Proof.lean` (and `Spec.lean` / `SpecEquiv.lean` under `--spec python`, also forbidding `GeneratedSpec`/`RustBridge`/`<Crate>.Funs`/`TimedFuns`/`TimeM`/`SpecEquiv`/`Proof` imports in `Spec.lean`) |
| 6 | `lean_sandbox` | Agent code reaching the host: every Lean step, `cargo`, Charon and the property tests run in `bwrap` with no network, `$HOME`, `/tmp`, `/run` and `/var` hidden, an empty environment and a read-only project (Lean may write the workspace's `.lake/`; Cargo builds a throwaway copy of `rust/`) (`--allow-unsandboxed` marks the audit TAINTED) |
| 7 | `lake_build` | A broken workspace |
| 8 | `spec_equiv_and_axioms` | Non-standard axioms (in a workspace built from scratch), weakened `SpecEquiv` signatures (`↔`), or a specification whose meaning depends on agent-editable Rust |
| 9 | `time_complexity_policy` | (When `<t>_time_bound` is used) Hidden inner loops or recursive helpers reachable from timed loop bodies or setup code |
| 10 | `lake_comparator` | Anything short of an independent `bwrap`-sandboxed kernel replay of the exact `Challenge.lean` statements |
| 11 | `rust_cargo_pbt` / `python_hypothesis_pbt` | Failing `cargo test` properties or Python Hypothesis / counterexample checks |
| 12 | `ffi_binary_integrity` | (When `dist/` was built) Stale `rust/src/` hash, modified `dist/py_bridge/{Cargo.toml,src/lib.rs}` or `dist/<pkg>_ffi.py`, handwritten `unsafe` in the PyO3 bridge, or failing FFI binary PBT / counterexample replay |
| 13 | `spec_fingerprint` | Re-locking a changed spec: `locks.json` is agent-writable, so pass the fingerprint recorded after your review as `--expect-fingerprint <sha256>` (covers locked files and the locked Rust declaration snapshots) |

Static gates run first, and a crate that fails the safe-Rust policy is never handed to cargo or
Charon. Checks 7–10 run in a throwaway stage that contains only the fresh translation, the locked
files, and the proof/spec files; the project's own `.lake` is never trusted. The stage hardlinks the
prebuilt Aeneas + Mathlib `.olean`s (so it is created in seconds); it lives under `<project>/.verleank/`
when that is on the same filesystem as the Aeneas checkout, otherwise under `<aeneas>/backends/lean/.lake/`,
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

You trust: the locked specification (`lean/Spec.lean`, `rust/src/spec.rs`, or `spec/spec.py` +
`GeneratedSpec.lean` / `RustBridge.lean` / idiomatic `Spec.lean`, plus `types.rs` and optional
`TimeM.lean` / `TimedFuns.lean`), `Challenge.lean`, the Lean kernel, **Charon + Aeneas** as a faithful
Rust → Lean translation (reported with their versions in the audit's TCB footprint, including the Aeneas
Lean library's models of the Rust standard library), and (when `verleank ffi` is used) the generated
PyO3 glue (`dist/py_bridge/` + `dist/<pkg>_ffi.py`). Preconditions are the caller's responsibility: the
wrapper's optional `@requires` check helps to catch mistakes but is not part of the guarantee.
You do not trust `lib.rs`, the generated `<Crate>/*.lean` model, `SpecEquiv.lean`, or `Proof.lean`.

---

## 7. Limitations

- Only the safe-Rust subset Aeneas supports: no `unsafe`, trait objects, closures capturing mutable
  state, interior mutability, concurrency, or unmodelled `std` / external-crate APIs. An unsupported
  item makes Aeneas emit an opaque template, which `verleank` rejects with the offending names.
- Verification targets must be **monomorphic crate-root functions** (generic helpers are fine).
- `TimeM` complexity proofs currently support at most one top-level loop per timed target (with loop-free
  O(1) body/setup).
- The Python FFI passes integer/bool scalars, 1D C-contiguous `&[T]`, `Vec<T>`, `Option<T>`, `Option<Vec<T>>`
  and `()` as before, zero-copy for NumPy arrays. Structs, enums, tuples and nested containers are
  **copied** field by field: lists inside them are Python lists, not NumPy arrays. Not supported: `&mut`
  arguments, borrowed results, generic types, unnamed fields, `Option<Option<T>>`, field names that are
  Python keywords, and two different types or variants with one name.
- The dataclasses in `dist/<pkg>_ffi.py` are keyword-only (`Point(x=1, y=2)`), since Rust and Python may
  list the fields in a different order. `use_types(module)` returns results as your own dataclasses.
- `verleank bench` shows no raw `_NATIVE` timing for targets that use such types.
- Lean `Plausible` does not apply to Rust models; properties run via `cargo test` (plus Python Hypothesis
  on `--spec python` and FFI drop-ins).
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
