# Rust + Aeneas Frontend Implementation Plan (Agent Handoff)

This document is the complete, self-contained design and implementation plan for adding an **optional Rust + Aeneas verification frontend** to `verleank`. It is ready for direct execution by the next agent session.

> **Status: IMPLEMENTED (ADR-030).** This plan is kept as the historical design record. The user-facing documentation is [`docs/rust_aeneas_guide.md`](rust_aeneas_guide.md). Where the implementation differs from the text below, ADR-030 in [`DECISIONS.md`](../DECISIONS.md) is authoritative:
>
> - **Mode 3 (`--from lean --target rust`) was dropped** at the user's request; it duplicates `--from rust --spec lean`. There is no `--target` flag, and every "Mode 3" / `--target rust` passage below is obsolete.
> - **Theorem statements are Aeneas WP triples** (`<Ns>.<t> args ⦃ res => … ⦄`), not `= .ok true` / `∃ r, … = .ok r` equations.
> - **Lake reuse uses an all-`path` `lake-manifest.json`** (no `packagesDir` override, no git entries).
> - **Code layout:** `cli/verleank/{aeneas,rust_scaffold,rust_audit}.py` plus Rust branches in `analyze.py`, `scanner.py`, `scaffold.py`, `audit.py`, `pbt_runner.py`, `prompt_gen.py`, `cli.py`.
> - **Additional anti-cheat layers** beyond this plan: locked Lean declaration snapshots (`rust_locked_decls`) and an `Environment`-level locked-spec closure check.

---

## 1. Scope & Non-Negotiable Architecture Rules

1. **Keep `core/` 100% untouched:** All Rust + Aeneas code lives strictly inside `cli/verleank/` (plus `docs/`, `tests/`, `projects/`). Do **not** modify `core/lean/` or `core/python/pyspec/`, and do **not** couple `SpecCore` to `Aeneas`/`Mathlib`.
2. **Zero FFI:** Charon + Aeneas translates safe Rust directly into pure monadic Lean 4.36 (`Aeneas.Std.Result`), so proving the generated Lean code verifies the actual Rust crate (`rust/src/lib.rs`) directly. `verleank ffi` must cleanly reject Rust projects with an explanation that verified Rust builds directly via `cargo build --release`.
3. **No Python → Rust:** `--from python --target rust` is explicitly out of scope and must raise a clear error directing users to `--from rust` or `--from lean --target rust`. Existing `--from python` and `--from lean` (target `lean`) workflows must remain 100% unchanged and backwards-compatible.
4. **Three supported Rust + Aeneas workflows (all sharing one unified manifest & audit pipeline):**
   - **Mode 1 (`verleank init <dir> --from rust`, default `--spec lean`):** Start from a Rust crate or API/types stub (`rust/src/types.rs` + `rust/src/lib.rs`) + mathematical spec in `lean/Spec.lean`. Supports both synthesizing fast Rust from `todo!()` stubs (`lock_impl = false`, default) and verifying an existing Rust crate unmodified (`--lock-impl`).
   - **Mode 2 (`verleank init <dir> --from rust --spec rust`):** User writes locked `rust/src/types.rs` + locked executable Rust spec `rust/src/spec.rs` (`<t>_spec`, optional `<t>_pre` / `<t>_post`) + `rust/src/lib.rs` stubs, fuzzes with Step 0 `cargo test`, implements fast safe Rust in `rust/src/lib.rs`, and proves equivalence/postconditions in Lean via Aeneas.
   - **Mode 3 (`verleank init <dir> --from lean --target rust`):** User writes `lean/Spec.lean` using `Aeneas.Std` types (`U32`/`U64`/`I64`/`Usize`/`Slice`/`alloc.vec.Vec`/`Option`, plus optional custom structs/enums in `rust/src/types.rs`). On `verleank sync`, `verleank` inspects `lean/Spec.lean` via Lean's `Environment` and auto-scaffolds matching `rust/src/lib.rs` `todo!()` stubs before translating and locking `Challenge.lean`.

```mermaid
flowchart TD
    M1["--from rust --spec lean<br/>(existing crate or API stub + lean/Spec.lean)"]
    M2["--from rust --spec rust<br/>(locked rust/src/spec.rs + Step 0 cargo test)"]
    M3["--from lean --target rust<br/>(lean/Spec.lean with Aeneas.Std + optional types.rs)"]

    Sync["verleank sync<br/>Charon + Aeneas translate, lock spec &amp; Challenge.lean"]
    Agent["Agent loop: edit rust/src/lib.rs<br/>verleank pbt --rust &amp; verleank translate"]
    Prove["Prove lean/Proof.lean<br/>(Aeneas step / scalar_tac / bv_tac / simp_lists)"]
    Audit["verleank audit (7 zero-trust checks)<br/>Locks + Rust scanner + Deterministic re-translate<br/>+ Lean scanner + Axioms + bwrap lake comparator + cargo test"]
    Out["Verified Safe Rust Crate<br/>(cargo build --release, zero FFI)"]

    M1 --> Sync
    M2 --> Sync
    M3 --> Sync
    Sync --> Agent
    Agent --> Prove
    Prove --> Audit
    Audit --> Out
```

---

## 2. Verified Local Toolchain & Pre-Plan Probe Findings

The local Aeneas + Charon toolchain is **already rebuilt and verified on Lean `v4.36.0`** on this machine:

| Component | Local Path / Pin | Verified Details |
|---|---|---|
| Aeneas repo | `/home/oguz/logicode/aeneas` (sibling to `pyverean`; resolves to `/home/oguz/mx/code/logicode/aeneas`) | `origin/main` commit `f23089f4`, `backends/lean/lean-toolchain` = `leanprover/lean4:v4.36.0` (exact match with `verleank`!) |
| Charon binary | `/home/oguz/logicode/aeneas/charon/bin/charon` (+ `charon-driver`) | Pinned commit `26ae19a060729925c7d9af1f140149883567b29e` (`0.1.336`) |
| Aeneas binary | `/home/oguz/logicode/aeneas/bin/aeneas` | Version `f23089f4` |
| Aeneas Lean lib | `/home/oguz/logicode/aeneas/backends/lean` | Built (`Aeneas` + `AeneasMeta`, 3,611 Lake jobs, `406M` `.lake/build`, `7.3G` `.lake/packages` including `mathlib @ v4.36.0` and `plausible @ 054b228ce0ac`) |

### Six Critical Technical Gotchas Already Verified by Scratch Probes

Do **not** hit these traps again—each was empirically verified before writing this plan:

1. **Zero-network Mathlib/Aeneas reuse (`packagesDir` + `lake-manifest.json`):**
   - Simply adding `[[require]] name = "aeneas" path = ...` without a `lake-manifest.json` triggers Mathlib's `postUpdateHook` (`lake exe cache get`), which fails offline or clones Mathlib.
   - **Verified fix:** In generated `lean/lakefile.toml`, set:
     ```toml
     packagesDir = "<aeneas>/backends/lean/.lake/packages"
     [[require]]
     name = "aeneas"
     path = "<aeneas>/backends/lean"
     ```
     AND generate `lean/lake-manifest.json` from `<aeneas>/backends/lean/lake-manifest.json` (adding the local `type: "path"` `aeneas` entry and setting `"packagesDir"`).
   - **Result:** Lake skips all 3,611 Mathlib + Aeneas jobs with zero network fetch and compiles project modules (`Types`, `Funs`, `Spec`, `Challenge`, `Proof`) from scratch in **~21s**.

2. **`bwrap` `lake comparator` with 7.3 GB `.lake/packages` (DO NOT copy into `/tmp`!):**
   - `lake comparator` accepts Aeneas Lean 4.36 `module` + `public import Aeneas` `Challenge` vs `Proof` in **~15s**.
   - `/home/oguz/logicode/pyverean` and `/home/oguz/logicode/aeneas` live on the **same filesystem** (device `64770`), whereas `/tmp` (tmpfs, dev `38`) and `~/.gemini` (dev `85`) are on different filesystems. Copying 7.3 GB of Mathlib across mounts hangs for >60s.
   - **Verified design:** In `_bwrap_audit_workspace(...)`, pick a staging parent on the **same `st_dev`** as `aeneas_lean`:
     1. `<project>/.verleank/_bwrap_stage_<rand>` if same `st_dev` as `aeneas_lean` (normal case for projects under `pyverean/`).
     2. Otherwise (e.g., `/tmp` pytest projects), use a cleaned-up `tempfile.TemporaryDirectory` under `aeneas_lean / ".lake"` (which is guaranteed same `st_dev` and `.gitignore`d in Aeneas, and deleted in `finally:`).
     - Stage `.lake/packages/{aeneas,mathlib,...}` by **hardlinking** (`os.link`) immutable files (`.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.lean`, `.c`, `.o`, `.a`, `.so`, `.js`, `.css`) while **copying** small mutable metadata files (`.trace`, `lakefile.*`, `lake-manifest.json`, `*.hash`) so `bwrap` can never mutate the original `aeneas` checkout! Skip `.git` and nested `aeneas/.lake/packages`.
     - Rewrite staged `lakefile.toml` (remove external `packagesDir`, point `aeneas` at `.lake/packages/aeneas`) and `lake-manifest.json` (`"packagesDir": ".lake/packages"`, `aeneas.dir = ".lake/packages/aeneas"`), then run genuine, unmodified `bwrap` `lake comparator --config=comparator.json` (NEVER pass `--inadvisably-no-sandbox` or wrap `bwrap`!).

3. **Exact Charon + Aeneas invocation & `translation.json` schema:**
   - Charon: `charon cargo --preset=aeneas --dest-file=<tmp>/<crate>.llbc -- --manifest-path <rust_dir>/Cargo.toml`
     - Automatically ignores `#[cfg(test)]` modules and `rust/tests/*.rs` (so tests/oracles can use arbitrary `std`/`proptest` code, mirroring Python `@oracle`).
   - Aeneas: `aeneas -backend lean <tmp>/<crate>.llbc -dest <lean_dir>/<Ns> -split-files -namespace <Ns> -emit-json`
     - Emits `<Ns>/Types.lean`, `<Ns>/Funs.lean`, and `<Ns>/translation.json`.
     - `translation.json` fields (empirically verified):
       - Top-level: `"aeneas_version"`, `"charon_version"`, `"crate"`, `"functions"`, `"types"`, `"globals"`, `"trait_decls"`, `"trait_impls"`.
       - Each `functions[]` item: `def_id`, `lean_name`, `lean_file`, `rust_name`, `is_local`, `source: {file, begin_line, end_line}`, `is_opaque`, `can_fail`, `can_diverge`, `is_rec`, `reducible`, plus optional `"loop": {id, pos, is_body}` and `"parent_lean_name"`.
       - Filter local user functions via `is_local == True`, `"loop" not in item`, and `"{impl " not in item["rust_name"]`. Partition `src/lib.rs` vs `src/spec.rs` via `item["source"]["file"]`.
       - Reject if Aeneas emits `FunsExternal_Template.lean` or `TypesExternal_Template.lean`, or if any local function has `"is_opaque": true`.

4. **Rust `todo!()` and `&mut` signature extraction (never regex-parse Rust signatures):**
   - `pub fn stub_fn(n: u64) -> u64 { todo!() }` translates cleanly to `def stub_fn (n : Std.U64) : Result Std.U64 := do fail panic`.
   - `pub fn inc_mut(x: &mut u64)` translates to `def inc_mut (x : Std.U64) : Result Std.U64`; `fn f(xs: &mut [u64]) -> usize` translates to `Result (Std.Usize × Slice Std.U64)`.
   - **Always** inspect `<Ns>.Funs` via Lean's `Environment` inspector (`lake env lean`, parallel to `_LEAN_INSPECTOR_SOURCE` in `cli/verleank/analyze.py`) to extract exact Lean explicit parameter `(name, type)` pairs and unwrap `Aeneas.Std.Result <InnerRet>`.

5. **Modern Aeneas Lean 4.36 proof idioms & axioms:**
   - Standard proof pattern (verified in `/home/oguz/logicode/aeneas/tests/lean/Demo/Properties.lean` and our probe):
     ```lean
     import Aeneas
     import MyCrate.Types
     import MyCrate.Funs
     import Spec
     open Aeneas Std Result MyCrate
     #setup_aeneas_simps

     theorem foo_correct (x : U64) (h_pre : Spec.foo_pre x) :
         MyCrate.foo x ⦃ res => Spec.foo_post x res ⦄ := by
       unfold MyCrate.foo Spec.foo_pre Spec.foo_post at *
       step as ⟨i⟩
       scalar_tac
     ```
   - `f args ⦃ res => P res ⦄` means `∃ res, f args = .ok res ∧ P res`, which simultaneously proves **absence of panic, overflow, out-of-bounds indexing, div-by-zero, termination, AND functional correctness**.
   - Verified `#print axioms` on Aeneas proofs (`step`, `scalar_tac`) and generated functions (arithmetic, `&mut`, `Slice`, `while` loops via `Aeneas.Std.loop`) reports strictly `[propext, Classical.choice, Quot.sound]`.

6. **Rust-specific anti-cheating attack vectors (must all be blocked):**
   - **Manual edits to `lean/<Ns>/{Types,Funs}.lean`:** Caught by Check 3 (`retranslate_determinism`: fresh Charon + Aeneas to temp dir, byte-for-byte match).
   - **`unsafe` / `extern` / inline asm / raw pointers:** Caught by static Rust scanner (`scanner.py`) AND `RUSTFLAGS="-F unsafe-code"` during `cargo check` / `cargo test`.
   - **`#[cfg(charon)]` / `#[cfg(not(charon))]` / `#[cfg_attr(...)]` / `cfg!(...)` divergence** (so `cargo build` executes different code from what Charon sees!): Caught by banning all `#[cfg(...)]` (except exact `#[cfg(test)]`), `#[cfg_attr(...)]`, and `cfg!(...)` in `rust/src/`.
   - **Rogue dependencies / proc-macros / `build.rs`:** Caught by SHA-256 locking `rust/Cargo.toml` at `sync` time, banning `rust/build.rs`, and rejecting `build = ...` / `proc-macro = true` in `Cargo.toml`.
   - **Shadowing locked `types.rs` / `spec.rs` from `lib.rs`** (e.g., via `#[path = ...]` or deleting `pub mod spec;` and redefining inline): Caught by banning `#[path = ...]` / `include!*` in `scanner.py`, locking `src/types.rs` & `src/spec.rs` SHA-256, AND snapshotting SHA-256 hashes of the exact Lean declaration blocks emitted for `src/types.rs` and `src/spec.rs` in `.verleank/locks.json` (`rust_locked_decls`) verified on `translate` and `audit`!
   - **External opaque stubs / `todo!()`:** Reject emitted `*_Template.lean` / local `is_opaque: true`, reject `todo!()`/`unimplemented!()` at `audit` time, and check `#print axioms` on BOTH `<target>_correct` AND `<Ns>.<target>`.

---

## 3. Open Design Defaults (Confirm With User If Needed Before Coding)

Ask the user quickly if they want to change any of these four defaults (all recommended defaults are already designed cleanly below):

1. **CLI surface:** `verleank init <dir> --from rust [--spec lean|rust] [--lock-impl] [--aeneas-dir PATH]`, `verleank init <dir> --from lean --target rust [--aeneas-dir PATH]`, new subcommand `verleank translate [dir]` (re-runs Charon + Aeneas after editing `rust/src/lib.rs` without unlocking `Spec`/`Challenge`/`locks.json`), `verleank pbt [dir] --rust`, and Aeneas auto-discovery (`--aeneas-dir` → `verleank.toml` → `VERLEANK_AENEAS_DIR`/`AENEAS_HOME` → `PATH` → sibling `../aeneas`).
2. **`--from rust --spec rust` spec layer:** Default **direct** against locked `rust/src/spec.rs` in `Challenge.lean` (smallest TCB, zero `SpecEquiv.lean` boilerplate). Ask if they want optional `Spec.lean` + `SpecEquiv.lean` bridging in v1 or later.
3. **Offline-first Rust PBT starter:** Starter `rust/tests/spec_pbt.rs` and `rust/tests/domain_pbt.rs` use zero external dependencies (tiny pure-`std` SplitMix64 deterministic PRNG so `cargo test` runs offline and instantaneously; users can optionally add `proptest` to `[dev-dependencies]` before `verleank sync`).
4. **Strict safe-Rust escape policy:** Ban `unsafe` (+ `RUSTFLAGS="-F unsafe-code"`), `extern`, `asm!`, `#[no_mangle]`/`#[export_name]`/`#[link...]`, `#[path = ...]`/`include!*`, `build.rs`/`proc-macro`, `todo!()`/`unimplemented!()` (at `audit`), and all `#[cfg(...)]`/`#[cfg_attr(...)]`/`cfg!(...)` outside `#[cfg(test)]`.

---

## 4. File-by-File Implementation Plan

### A. `cli/verleank/manifest.py`
- Extend `OriginKind = Literal["python", "lean", "rust"]`, `ImplSource = Literal["lean", "python", "rust"]`, add `SpecSource = Literal["python", "lean", "rust"]`.
- Add Rust fields to `ProjectManifest` (defaulted for 100% backwards compatibility with existing Python/Lean manifests):
  - `spec_source: SpecSource = ""` (resolved to `origin` if omitted)
  - `rust_crate_name: str = ""`
  - `rust_namespace: str = ""` (PascalCase Lean namespace emitted by Aeneas, e.g. `RustIsqrt`)
  - `lock_impl: bool = False`
  - `aeneas_dir: str = ""`
- Add `is_rust_project`, `needs_rust_impl` properties; extend `mode_summary` for Rust modes (`rust (lean spec)`, `rust (rust spec)`, `rust (verify-existing)`, `lean → rust`).
- Emit/parse optional `[rust]` TOML section in `dump_manifest`/`load_manifest` only when `is_rust_project`.
- Extend `LockState` with optional `rust_locked_decls: dict[str, str]` (serialized only when non-empty).

### B. `cli/verleank/aeneas.py` *(NEW)*
- `AeneasError`, `AeneasToolchain`, `resolve_aeneas_toolchain(aeneas_dir_override=None)`:
  - Discovery order: CLI flag → `verleank.toml` `[rust].aeneas_dir` → `VERLEANK_AENEAS_DIR` / `AENEAS_HOME` → `shutil.which("aeneas")` parent walk → `REPO_ROOT.parent / "aeneas"`.
  - Charon discovery: `VERLEANK_CHARON_BIN` → `<aeneas_dir>/charon/bin/charon` → `shutil.which("charon")`.
  - Validate `backends/lean/lean-toolchain` == `core/lean/lean-toolchain` (`leanprover/lean4:v4.36.0`) and prebuilt `.lake/build` + `.lake/packages`.
- `TranslatedItem`, `TranslationReport`, `translate_rust_crate(rust_dir, out_lean_dir, namespace, toolchain, *, timeout_s=180.0)`:
  - Run `charon cargo --preset=aeneas --dest-file=<tmp>/<crate>.llbc -- --manifest-path <rust_dir>/Cargo.toml`.
  - Run `aeneas -backend lean <tmp>/<crate>.llbc -dest <out_lean_dir> -split-files -namespace <namespace> -emit-json`.
  - Fail if `FunsExternal_Template.lean` or `TypesExternal_Template.lean` is emitted, or if any local function has `"is_opaque": true`.
  - Parse `translation.json` into local types (`src/types.rs`), local impl functions (`src/lib.rs`), and local spec functions (`src/spec.rs`).
- `extract_locked_decl_hashes(types_lean, funs_lean, translation) -> dict[str, str]`:
  - Extract exact Lean declaration blocks for all items originating from `src/types.rs` and `src/spec.rs` (including loop helpers whose `source.file == "src/spec.rs"`) and SHA-256 hash each.
- `render_aeneas_lakefile(...)` & `render_aeneas_lake_manifest(...)`:
  - Reuse `<aeneas>/backends/lean/.lake/packages` via `packagesDir` + adapted `lake-manifest.json` (0 network fetches).
- `lean_type_to_rust_type(lean_ty, *, rust_namespace) -> str`:
  - Map `Aeneas.Std` types (`U8`..`U128`/`Usize`, `I8`..`I128`/`Isize`, `Bool`, `Unit`, `Slice T` → `&[T]`, `alloc.vec.Vec T` → `Vec<T>`, `Option T`, tuples, `types.Foo` → `types::Foo`) for `--from lean --target rust` stub generation.

### C. `cli/verleank/scanner.py`
- Add `strip_rust_comments_and_strings(source: str) -> str` (strips `//`, nested `/* ... */`, strings, raw strings `r#"..."#`, byte/C strings `b"..."`/`br#"..."#`/`c"..."`, char literals `'x'`/`'\n'`/`'\u{...}'`, preserving Rust lifetimes `'a`/`'static` and 1-to-1 line numbers).
- Add `scan_rust_banned_constructs(source: str, filename: str, *, allow_todo: bool = False) -> list[SourceViolation]`:
  - Ban `unsafe`, `extern`, `asm!`, `global_asm!`, `#[no_mangle]`, `#[export_name]`, `#[link...]`, `#[naked]`, `#[path...]`, `include!`/`include_str!`/`include_bytes!`, `transmute`, `from_raw`, `as_ptr`, `as_mut_ptr`, `#![allow(unsafe_code)]`, `#[cfg_attr(...)]`, `cfg!(...)`, any `#[cfg(...)]` whose predicate is not strictly `test`, and (`allow_todo=False`) `todo!`/`unimplemented!`.
- Add `validate_rust_crate_policy(rust_dir: Path, *, allow_todo: bool = False) -> list[SourceViolation]`:
  - Reject `rust/build.rs`, reject `build = ...` or `proc-macro = true` in `Cargo.toml`, scan all `*.rs` under `rust/src/`.

### D. `cli/verleank/analyze.py`
- Add `inspect_aeneas_funs_via_lake(lean_dir, rust_namespace, fn_names)` using a small Lean `Environment` inspector importing `<RustNs>.Funs` to extract exact explicit `(name, type)` params and unwrap `Aeneas.Std.Result <InnerRet>`.
- Add `analyze_rust_project(...) -> AnalysisResult`:
  - `spec_source == "lean"`: pair `inspect_aeneas_funs_via_lake` with `analyze_lean_spec`, validating signature compatibility between `Spec.<t>_pre`/`Spec.<t>_post` and `<Ns>.<t>`.
  - `spec_source == "rust"`: match `src/spec.rs` (`<t>_spec`, `<t>_pre`, `<t>_post`) against `src/lib.rs` (`<t>`), setting `body = "stub" | "executable"`, `has_pre`, `has_post`, `contract`, and exact Lean signatures.

### E. `cli/verleank/scaffold.py`
- Add starter templates for `rust/Cargo.toml`, `rust/src/types.rs`, `rust/src/spec.rs`, `rust/src/lib.rs`, `rust/tests/domain_pbt.rs`, project `.gitignore`, and Aeneas-typed `lean/Spec.lean`.
- Extend `init_project(...)` with `target_lang`, `spec_source`, `lock_impl`, `aeneas_dir`; reject `origin="python", target_lang="rust"`.
- Extend `sync_project(...)` for Rust+Aeneas projects:
  - For `--from lean --target rust` when `rust/src/lib.rs` carries `// verleank:placeholder`: translate `types.rs` (if present) → inspect `lean/Spec.lean` → auto-scaffold matching `rust/src/lib.rs` stubs.
  - Validate Rust crate policy (`allow_todo = not lock_impl`), run `translate_rust_crate` into `lean/<RustNs>/`, build `<RustNs>` (+ `Spec` if `spec_source == "lean"`), analyze targets, and emit:
    - Locked `lean/Challenge.lean`:
      - `spec_source == "lean"`: `<Ns>.<t> args ⦃ res => Spec.<t>_post args res ⦄` (with optional `(h_pre : Spec.<t>_pre args)`).
      - `spec_source == "rust"` with `_post`: `<Ns>.<t> args ⦃ res => <Ns>.spec.<t>_post args res = .ok true ⦄` (with optional `<Ns>.spec.<t>_pre args = .ok true →`).
      - `spec_source == "rust"` with `_spec` only:
        - With `_pre`: `<Ns>.spec.<t>_pre args = .ok true → ∃ expected, <Ns>.spec.<t>_spec args = .ok expected ∧ <Ns>.<t> args ⦃ res => res = expected ⦄`.
        - Without `_pre`: `(expected : <Ret>) → <Ns>.spec.<t>_spec args = .ok expected → <Ns>.<t> args ⦃ res => res = expected ⦄`.
    - Locked `lean/comparator.json` (`theorem_names`, `definition_names: []`, permitted standard axioms).
    - Starter `lean/Proof.lean` (`import Aeneas`, `import <Ns>.Types`, `import <Ns>.Funs`, `#setup_aeneas_simps`, theorem stubs).
    - Autogenerated offline `rust/tests/spec_pbt.rs` (for `--spec rust`).
    - `.verleank/locks.json` locking `rust/Cargo.toml`, `rust/src/types.rs`, `rust/src/spec.rs` (or `lean/Spec.lean`), `rust/src/lib.rs` (if `lock_impl`), `lean/Challenge.lean`, `lean/comparator.json`, and `rust_locked_decls`.
- Add `translate_project(project_dir, *, compile_lean=True, aeneas_dir=None) -> TranslateReport` for `verleank translate`: checks locks + Rust safety scanner, re-runs Charon+Aeneas into `lean/<RustNs>/`, verifies `rust_locked_decls` still match, and compiles `<RustNs>`.

### F. `cli/verleank/pbt_runner.py` & `cli/verleank/prompt_gen.py`
- `pbt_runner.py`: add `run_rust_pbt(project_dir)` running `cargo test --manifest-path <project>/rust/Cargo.toml` with `RUSTFLAGS="-F unsafe-code"`; wire `rust: bool = False` into `run_pbt(...)` and default Rust+Aeneas projects to `rust=True`.
- `prompt_gen.py`: add dedicated Rust + Aeneas prompt section covering locked vs owned files, safe-Rust rules, Aeneas Lean 4.36 proof idioms (`#setup_aeneas_simps`, `@[step]`, `step`, `step*`, `scalar_tac`, `bv_tac`, `simp_lists`), and the `pbt --rust → translate → prove → audit` loop.

### G. `cli/verleank/audit.py`
- Upgrade `_bwrap_audit_workspace(...)` with the same-filesystem hardlink-staging design from Section 2 Gotcha #2.
- Implement the 7-check Rust + Aeneas audit flow:
  1. `spec_locks`: SHA-256 locks (`Cargo.toml`, `types.rs`, `spec.rs`/`Spec.lean`, `Challenge.lean`, `comparator.json`, plus `lib.rs` if `lock_impl`).
  2. `rust_escape_scan`: `validate_rust_crate_policy(..., allow_todo=False)` + `cargo check` with `RUSTFLAGS="-F unsafe-code"`.
  3. `retranslate_determinism`: fresh Charon + Aeneas to temp dir, byte-for-byte match against `lean/<Ns>/{Types,Funs}.lean`, zero external templates / local opaques, and exact match of `rust_locked_decls`.
  4. `source_escape_scan`: scan `lean/Proof.lean` for Lean escapes & `PLACEHOLDER_MARKER`.
  5. `lake_build` + `spec_equiv_and_axioms`: `lake build` + `#print axioms` on every `<t>_correct` AND every `<Ns>.<t>` (strictly `{propext, Classical.choice, Quot.sound}`).
  6. `lake_comparator`: genuine unmodified `bwrap` `lake comparator --config=comparator.json` in the hardlink-staged workspace.
  7. `rust_cargo_pbt`: `run_rust_pbt` (`cargo test` with `RUSTFLAGS="-F unsafe-code"`), skipping `ffi_binary_integrity` with `"Rust+Aeneas verifies safe Rust directly (no FFI required)."`.
- Populate `TCBFootprint` with locked Rust/Spec files + Charon/Aeneas versions from `translation.json`, listing `rust/src/lib.rs` and `lean/Proof.lean` as verified.

### H. `cli/verleank/cli.py`, `cli/verleank/ffi_cmd.py`, Docs & Showcase Project
- `cli.py`: extend `init` (`--from rust`, `--target lean|rust`, `--spec lean|rust`, `--lock-impl`, `--aeneas-dir`), add `translate` subcommand, add `--rust` to `pbt`, add optional `--aeneas-dir` to `sync`/`audit`.
- `ffi_cmd.py`: cleanly reject Rust projects with an actionable `FFIBuildError`.
- `docs/rust_aeneas_guide.md`: user guide covering setup, all 3 workflows, Aeneas Lean 4.36 proof cheat sheet, and safe-Rust audit rules.
- `projects/rust_isqrt/`: verified end-to-end showcase project (e.g., `Point` struct in `types.rs`, executable spec in `spec.rs` or `Spec.lean`, fast binary-search `isqrt` + `&mut` helper in `lib.rs`, `tests/domain_pbt.rs`, complete Aeneas proofs in `lean/Proof.lean` passing `verleank audit projects/rust_isqrt` and `lean_verify`).
- Update `README.md`, `DECISIONS.md` (ADR-030), and `STATUS.md`.

---

## 5. Verification Plan

1. **Unit tests (`tests/test_rust_aeneas.py`, always run offline):**
   - Manifest & lockfile round-trip for all 3 Rust modes + backwards compatibility with Python/Lean manifests.
   - Rust comment/string stripper & escape scanner tests (valid Rust with nested `/* */`, raw strings `r#"unsafe"#`, lifetimes `'a`, `#[cfg(test)]` passes; `unsafe`, `extern`, `asm!`, `#[no_mangle]`, `#[cfg(charon)]`, `#[cfg(not(charon))]`, `#[cfg_attr(...)]`, `cfg!(...)`, `#[path = ...]`, `include!`, `transmute`, `build.rs`, `proc-macro`, `todo!()` all rejected).
   - CLI rejection of `--from python --target rust` and `verleank ffi` on Rust projects.
   - `translation.json` parsing, `extract_locked_decl_hashes`, lakefile/manifest/Challenge/Proof/`spec_pbt.rs` rendering, and `lean_type_to_rust_type`.
2. **Real E2E integration tests (`tests/test_rust_aeneas.py`, auto-skipped only if `charon`/`aeneas`/`cargo`/`lake` missing):**
   - Full Mode 1 (`--from rust --spec lean` with `Point` + `&mut`), Mode 2 (`--from rust --spec rust`), and Mode 3 (`--from lean --target rust` auto-scaffolding `lib.rs`) through `init → sync → implement → pbt → translate → prove → audit` (real `bwrap` `lake comparator`).
   - 6 anti-cheating rejection tests: tampered `Funs.lean`, `unsafe` / `#[cfg(not(charon))]` in `lib.rs`, rogue `build.rs` / tampered `Cargo.toml`, tampered/shadowed `spec.rs`, `sorry`/custom `axiom` in `Proof.lean`, leftover `todo!()`.
3. **Repo-wide regression & acceptance gates (all must exit `0`):**
   - `uv run ty check --error-on-warning core/python/pyspec cli/verleank scripts tests`
   - `uv run pytest -v tests` (all 196 existing tests + new Rust+Aeneas tests pass)
   - `./scripts/verify_lean.sh` (`core/lean` + `examples/lean` untouched & green)
   - `uv run verleank audit projects/sat_solver`
   - `uv run verleank audit projects/rust_isqrt` + `lean_verify` on all showcase theorems
