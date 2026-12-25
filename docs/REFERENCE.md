# verleank Reference

The details behind the short [README](../README.md): every option, every file, and every check.

- [1. Languages and specification modes](#1-languages-and-specification-modes)
- [2. Tutorial with a Lean implementation](#2-tutorial-with-a-lean-implementation)
- [3. Lean specifications](#3-lean-specifications)
- [4. Rust and Aeneas](#4-rust-and-aeneas)
- [5. Commands and options](#5-commands-and-options)
- [6. Project files and who owns them](#6-project-files-and-who-owns-them)
- [7. Repository structure and developer checks](#7-repository-structure-and-developer-checks)

---

## 1. Languages and specification modes

`verleank` unifies Python, Lean, and safe Rust verification under three orthogonal flags on `verleank init`:
- **`--spec {python,lean,rust}`** (default `python`) — where you write the primary specification.
- **`--impl {lean,rust,python}`** (default `lean`) — where the verified implementation lives (Rust uses Charon + Aeneas, living solely in `cli/verleank/` without touching `core/`).
- **`--spec-mode {idiomatic,extend,direct}`** — how `lean/Spec.lean` relates to a Python/Rust spec (`idiomatic` default for `--spec python`; `direct` default for `--spec rust`; N/A for `--spec lean`).

| `--spec` | `--impl` | `--spec-mode` (default first) | Who owns `lean/Spec.lean`? | `Challenge.lean` imports `Spec`? | `SpecEquiv.lean` |
|---|---|---|---|---|---|
| `python` | `lean` | `idiomatic` / `extend` / `direct` | Agent / **User (locked)** / none | Holes / **Yes** / N/A | `↔` / **`→`** / none |
| `python` | `rust` | `idiomatic` / `extend` / `direct` | Agent / **User (locked)** / none | Holes / **Yes** / N/A | `↔` (RustBridge) / **`→`** / none |
| `python` | `python` | `idiomatic` / `extend` / `direct` | Agent / **User (locked)** / none | Holes / **Yes** / N/A | `↔` / **`→`** / none |
| `lean` | `lean` | *(N/A)* | **User (locked)** | **Yes** | none |
| `lean` | `rust` | *(N/A)* | **User (locked)** | **Yes** | none |
| `lean` | `python` | *(N/A)* | **User (locked)** | **Yes** | none |
| `rust` | `rust` | `direct` / `idiomatic` / `extend` | none / Agent / **User (locked)** | N/A / Holes / **Yes** | none / `↔` / **`→`** |

Under **`--spec-mode extend`** (or `--spec lean`), you own and SHA-256-lock `lean/Spec.lean`, `Challenge.lean` directly imports `Spec` (zero `Spec.* := sorry` holes), `SpecEquiv.lean` proves only **one-way Hoare-consequence implication** (`Gen.pre → Spec.pre`, `Spec.post → Gen.post`, `Spec.time_bound ≤ Gen.time_bound`), and you may freely add extra Lean-only `Spec.<extra>_post` targets and standalone `Spec.<name>_prop : Prop` theorem obligations. See [§4](#4-rust-and-aeneas) and the [Rust + Aeneas Guide](rust_aeneas_guide.md).

---

## 2. Tutorial with a Lean implementation

This walkthrough creates a project under `projects/tri_sum` where you specify an $O(n)$ loop in Python and an agent refines and proves an $O(1)$ Lean implementation.

### Step 1 — Initialize a project

```bash
verleank init projects/tri_sum --spec python --impl lean
# (defaults to `--spec python --impl lean --spec-mode idiomatic`, so `verleank init projects/tri_sum` is equivalent)
```

Useful flags on `init`:
- `--spec {python,lean,rust}` — choose the specification language (`python` default).
- `--impl {lean,rust,python}` — choose the implementation language (`lean` default; `--impl python` verifies the transpiled Python body in `spec/spec.py` directly without `Impl.lean`).
- `--spec-mode {idiomatic,extend,direct}` — control `lean/Spec.lean`: `idiomatic` (default for `--spec python`: agent writes `Spec.lean` + biconditional `↔` `SpecEquiv.lean`), `extend` (user owns & locks `Spec.lean` + one-way `→` `SpecEquiv.lean` + extra Lean-only targets & `Spec.<name>_prop` theorems), or `direct` (no `Spec.lean`; default for `--spec rust`). Graduate an `idiomatic` project to `extend` later via `verleank sync <dir> --spec-mode extend`.
- `--lock-impl` — lock an existing `lean/Impl.lean` or `rust/src/` implementation and verify it as-is.
- `--transpiler native` — use the compiled Lean `TranspilerCore` `.so` binary instead of the Python reference lowering pass (both produce byte-for-byte identical Lean output).

`init` does **not** copy `SpecCore` or `Plausible` into your project—it writes Lake `[[require]] path` dependencies to `core/lean` in `lean/lakefile.toml` so your project stays clean and reuses prebuilt `.olean` caches.

### Step 2 — Write your specification (`spec/spec.py`)

Every public function declares its role explicitly with one decorator:
- `@target` — entrypoint(s) to implement, verify, and (optionally) export via FFI. Write `...` as the body if you describe the result with `@ensures`. Without `@ensures`, an executable body is the specification itself. With `--impl python`, the body is the implementation.
- `@spec` — pure mathematical helper/predicate used inside `@requires` / `@ensures`.
- `@oracle(for_="...")` — optional **Python-only** PBT/benchmark oracle for a `@target` (e.g., an $O(2^n)$ brute-force SAT checker). Arbitrary Python (`set`, `dict`, `.append`, `//`, `%`, stdlib) is allowed; never transpiled to Lean and never weakens `@target`'s contract.

Example `projects/tri_sum/spec/spec.py`:

```python
from __future__ import annotations

from pyspec import ensures, oracle, requires, target


@target
@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, res: 2 * res == n * (n - 1), label="gauss_formula")
def tri_sum(n: int) -> int:
    """The sum 0 + 1 + ... + (n - 1)."""
    ...


@oracle(for_="tri_sum")
def add_one_by_one(n: int) -> int:
    return sum(range(n))
```

**Working with custom ADTs & dependent preconditions (like a SAT solver):**
If your `@target` uses a custom frozen dataclass with cross-field invariants (e.g., `CNF` where `0 <= lit.var < cnf.num_vars`) and a slow `@oracle`, attach a PBT-only Hypothesis `@strategy(...)` directly on `@target` (ignored by `py2lean`, automatically inherited by `@oracle`):

```python
from hypothesis import strategies as st
from pyspec import strategy

@target
@strategy(
    cnf=st.integers(0, 5).flatmap(
        lambda n: st.builds(
            CNF,
            num_vars=st.just(n),
            clauses=st.lists(
                st.builds(list[Lit])
                if n == 0
                else st.lists(st.builds(Lit, var=st.integers(0, n - 1), neg=st.booleans()), max_size=4),
                max_size=8,
            ),
        )
    )
)
@requires(lambda cnf: valid_cnf(cnf), label="valid_cnf")
@ensures(lambda cnf, res: valid_sat_result(cnf, res), label="sat_sound_and_complete")
def solve_sat(cnf: CNF) -> SatResult:
    ...
```

See [pyspec_subset.md](pyspec_subset.md) for the exact allowed Python subset and [spec_guide.md](spec_guide.md) for authoring patterns (`bool` vs. `Prop`, `forall_in_range`, frozen ADTs, `variant(...)`, and ownership rules).

### Step 3 — Sync & lock the ground-truth Lean spec

```bash
verleank sync projects/tri_sum
```

`sync` runs:
1. **Stage 1 (`ty`) + Stage 2 (`pyspec.checker`)** static validation (bans `Any`, `cast`, `eval`, `int`/`bool` conflation, all container mutation, and all partial/throwing operators; skips Python-only `@oracle` functions).
2. **Verified `py2lean` transpilation** → writes read-only `lean/GeneratedSpec.lean` and verifies it compiles with `lake build`.
3. **Challenge & lock generation** → writes read-only `lean/Challenge.lean`, `lean/comparator.json` (locking `Spec.*`, `Impl.*`, biconditional `SpecEquiv.*_equiv`, and `*_correct`), and SHA-256 hashes in `.verleank/locks.json`.
4. **Scaffolds & agent prompt** → writes starter stubs (`lean/Spec.lean`, `lean/SpecEquiv.lean`, `lean/Impl.lean`, `lean/Proof.lean`), PBT suites (`pbt/test_spec_pbt.py`, `lean/PBT.lean`), and `prompts/agent_task.md`.

### Step 4 — Run Step 0 Python PBT (before writing any Lean)

```bash
verleank pbt projects/tri_sum --python
```

This fuzzes your `@oracle` (or the body of `@target`, if it has one) against all executable `@requires` / `@ensures` clauses using Hypothesis to catch spec bugs early.

### Step 5 — Hand off to a coding agent

Copy or print the generated task prompt:

```bash
verleank prompt projects/tri_sum --copy
# or: verleank prompt projects/tri_sum --print
```

Paste the prompt into your coding agent (Codex, Claude Code, etc.). The agent owns and completes:
- `lean/Spec.lean` — clean, pure-functional, human-auditable Lean 4 specification.
- `lean/SpecEquiv.lean` — **biconditional (`↔`)** proofs that `Spec` is equivalent to locked `GeneratedSpec` (so you can audit readable `Spec.lean` by eye instead of raw generated Lean).
- `lean/Impl.lean` — fast, total Lean 4.36.0 implementation (see [lean_style_guide.md](lean_style_guide.md) for Perceus `Array`, `UInt64`, and `while ... decreasing` patterns).
- `lean/Proof.lean` — imports `SpecEquiv` and proves every `<target>_correct` theorem required by `lean/Challenge.lean`.

### Step 6 — Run Lean `Plausible` PBT

Once `lean/Impl.lean` is implemented, run Lean property-based testing to fast-fail catch bugs before finishing proofs:

```bash
verleank pbt projects/tri_sum --lean
```

*(For custom ADTs or `Prop` postconditions, add custom `Plausible` checks inside `lean/DomainPBT.lean`—`lean/PBT.lean` runs `DomainPBT.checks` automatically.)*

### Step 7 — Build a native `.so` Python drop-in (optional)

```bash
verleank ffi projects/tri_sum --bench
```

This compiles `lean/Impl.lean` and its transitive C IR into `dist/_tri_sum_capi.*.so` + a `ty`-clean Python wrapper `dist/tri_sum_ffi.py`, records `Impl.lean` and FFI artifact SHA-256 hashes in `.verleank/locks.json`, leaves `@requires` preconditions to the caller (the kernel-checked `export_<fn>_sound` assumes them; set `CHECK_REQUIRES = True` in the wrapper to get a `ValueError` for bad calls while debugging), generates/refreshes an interactive `playground.py`, runs Hypothesis binary PBT on the compiled `.so`, and benchmarks native vs. Python speed.

*(Supported Lean FFI types: primitives `int`, `nat`, `bool`, `str`, `None`, arbitrarily nested `list[T]`, `Optional[T]` / `T | None`, `tuple[...]`, `Graph`, and user-defined frozen `@dataclass` records & tagged-union ADTs — including recursive ADTs — automatically discovered from `spec/spec.py` or `lean/Spec.lean`. Use `@target(ffi=False)` to opt out of FFI for a specific target.)*

### Step 8 — Run the zero-trust final audit

```bash
verleank audit projects/tri_sum
```

*(Add `--json` for machine-readable CI output.)*

`verleank audit` independently verifies:
1. **SHA-256 locks** — `spec/spec.py`, `lean/GeneratedSpec.lean`, `lean/Challenge.lean`, and `lean/comparator.json` are untouched.
2. **Deterministic re-transpilation** — re-running `pyspec.checker` + `py2lean` reproduces `lean/GeneratedSpec.lean` byte-for-byte.
3. **Static source-escape scan** — rejects `sorry`, `admit`, custom `axiom`, `opaque`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `partial def`, `set_option debug.*`, `Lean.ofReduceBool`, and `Lean.trustCompiler`.
4. **Sandboxed `lake build` + `#print axioms`** — confirms clean compilation and fast-fails on weakened `SpecEquiv` signatures or non-standard axioms. Every step that runs agent code (Lean builds, `#print axioms`, `lake test`, `cargo`, Charon, Python and FFI tests) runs inside `bwrap`: no network, `$HOME`, `/tmp`, `/run` and `/var` hidden, empty environment, project read-only except the workspace's `.lake/` (dependency packages read-only). Without a working `bwrap` the audit refuses to run them; `--allow-unsandboxed` overrides this and marks the report `TAINTED`.
5. **`bwrap`-sandboxed `lake comparator`** — independently replays `Challenge` vs. `Proof` through Lean's kernel inside Bubblewrap, verifying exact signatures and permitted axioms (`propext`, `Classical.choice`, `Quot.sound`) for `Spec.*`, `SpecEquiv.*_equiv`, `Impl.*`, and `*_correct` in a single pass.
6. **PBT suites** — runs Lean `Plausible` and Python Hypothesis tests in the same sandbox, so tests that write into the project or need the network fail here.
7. **FFI binary integrity** (if `dist/` was built) — re-derives `lean/FFIExports.lean`, the C shim, the Python wrapper and the `.so` (relinked from the freshly built Lean) and requires each to match the shipped artifact byte-for-byte; `ty check` passes on the wrapper, and binary PBT passes.
8. **Spec fingerprint** — prints a SHA-256 over the current contents of every locked file. `.verleank/locks.json` lives in the project, so an agent could re-lock a changed spec; record the fingerprint once after reviewing the spec and pass it as `--expect-fingerprint <sha256>` to pin it.
9. **TCB Footprint Report** — prints the exact files, line counts, `SpecCore` predicates, and Lean axioms you actually trust.

---

## 3. Lean specifications

Write your specification directly in locked `lean/Spec.lean` (including optional standalone `def <name>_prop (args...) : Prop` obligations) and choose any implementation target:

```bash
# Lean spec -> Lean impl (or add --lock-impl to verify existing lean/Impl.lean)
verleank init projects/my_algo --spec lean --impl lean
# Edit projects/my_algo/lean/Spec.lean
verleank sync projects/my_algo
verleank prompt projects/my_algo --copy
# Agent writes lean/Impl.lean and lean/Proof.lean
verleank pbt projects/my_algo
verleank audit projects/my_algo

# Lean spec -> executable Python impl (verifies spec/spec.py directly; no Impl.lean or SpecEquiv.lean)
verleank init projects/my_py_algo --spec lean --impl python
```

---

## 4. Rust and Aeneas

Verify a safe Rust crate directly via [Charon](https://github.com/AeneasVerif/charon) + [Aeneas](https://github.com/AeneasVerif/aeneas), which translate the crate into a pure Lean 4 model (`lean/<Crate>/{Types,Funs}.lean`). All Rust tooling lives inside `cli/verleank/` without touching `core/`.

```bash
# 1. Pick a specification language (and optional --spec-mode / --lock-impl):
verleank init projects/my_crate --spec lean --impl rust                       # Locked Lean spec over Aeneas types
verleank init projects/my_crate --spec rust --impl rust                       # Locked executable rust/src/spec.rs (default: direct)
verleank init projects/my_crate --spec python --impl rust                     # Locked spec/spec.py + idiomatic Spec.lean (default)
verleank init projects/my_crate --spec python --impl rust --spec-mode extend  # Locked spec/spec.py + user-locked Spec.lean (→)
verleank init projects/my_crate --spec lean --impl rust --lock-impl           # Verify existing rust/src/ as-is

# 2. Optional: fuzz an external Python/C library (`pbt/sut.py`) against `spec/spec.py` to find & save bugs
verleank hunt projects/my_crate --with numpy --coverage --save

# 3. Sync, implement, test, translate, build zero-copy Python drop-in, optimize & audit
verleank sync projects/my_crate             # Charon + Aeneas, locked Challenge.lean, PBT scaffolds, playground.py, prompt
verleank prompt projects/my_crate --copy    # Agent writes rust/src/lib.rs + lean/Proof.lean (+ Spec/SpecEquiv if needed)
verleank pbt projects/my_crate              # `cargo test` (-F unsafe-code) + Python Hypothesis PBT (if --spec python)
verleank translate projects/my_crate        # Refresh the Lean model after every Rust edit
verleank ffi projects/my_crate --native-cpu --bench   # Optional zero-copy PyO3 + rust-numpy `.so` drop-in
verleank bench projects/my_crate --compare --asm      # Optional multi-scenario benchmarks, baselines & release ASM inspection
verleank prompt projects/my_crate --optimize --copy   # Optional verified-optimization prompt targeting `verleank bench`
verleank audit projects/my_crate            # Zero-trust gate: locks, safe Rust, re-translation, TimeM, bwrap comparator, FFI
```

| | `--spec lean --impl rust` | `--spec rust --impl rust` | `--spec python --impl rust` |
|---|---|---|---|
| You write (locked) | `lean/Spec.lean`: `def <t>_post (args) (res) : Prop`, optional `<t>_pre`, `<t>_time_bound`, `<name>_prop` | `rust/src/spec.rs`: `fn <t>_post`, `fn <t>_spec`, optional `fn <t>_pre` (+ locked `lean/Spec.lean` in `extend` mode) | `spec/spec.py` (`@target`, `@requires`, `@ensures`, optional `<t>_time_bound`; + locked `lean/Spec.lean` in `extend` mode) |
| Default `--spec-mode` | *(N/A — direct locked `Spec.lean`)* | `direct` (`idiomatic` and `extend` opt-in) | `idiomatic` (`extend` and `direct` opt-in) |
| Obligation | `<Crate>.<t> args ⦃ res => Spec.<t>_post args res ⦄` | Direct: nested `<Crate>.spec.*` triple; `idiomatic`/`extend`: pure `Spec.*` triple + `SpecEquiv` (`↔`/`→`) | `idiomatic`/`extend`: pure `Spec.*` triple + `RustBridge`-adapted `SpecEquiv` (`↔`/`→`); `direct`: `GeneratedSpec` + `RustBridge` |
| Shared types (locked) | `rust/src/types.rs` | `rust/src/types.rs` | `rust/src/types.rs` |

Key capabilities built on top of `--impl rust`:
- **External bug hunting (`verleank hunt`):** Fuzzes an untrusted SUT in `pbt/sut.py` inside a warm isolated worker subprocess with a hard `SIGKILL` watchdog timeout (catching uninterruptible C hangs), zero-dependency PEP 669 line & branch coverage (`--coverage`, `--coverage-module`), offline-first `uv` package resolution, and saved shrunk counterexamples in `pbt/counterexamples.json` (`--save` / `--repro`) that are automatically replayed against the verified FFI drop-in.
- **Worst-case complexity bounds (`TimeM`):** Declaring `@spec def <t>_time_bound(...) -> int` in `spec/spec.py` (or `Spec.<t>_time_bound` in `lean/Spec.lean`) unlocks locked `lean/TimeM.lean` + mechanically derived `lean/TimedFuns.lean`, requiring a kernel-verified loop-iteration upper bound `<t>_time_bound` alongside an Environment-level `time_complexity_policy` check rejecting hidden inner loops or recursion.
- **Zero-copy PyO3 + `rust-numpy` FFI (`verleank ffi`):** Generates an isolated `dist/py_bridge/` `cdylib` (`lto = "thin"`, optional `--native-cpu`) borrowing 1D C-contiguous NumPy arrays zero-copy as `&[T]` and returning `Vec<T>` zero-copy, while keeping `rust/` dependency-free and `-F unsafe-code`. Refuses Rust code, locked files, or a translation that changed after the proof, unless `--allow-unverified` is given. Structs, enums and tuples cross as Python dataclasses and tuples, copied and matched field by field by name. The Python facade `dist/<pkg>_ffi.py` checks decidable `@requires` preconditions on demand (`CHECK_REQUIRES = True`, off by default) and wires directly into `playground.py`.
- **Verified-optimization benchmarking (`verleank bench` & `verleank prompt --optimize`):** Runs multi-scenario benchmarks from `pbt/bench.py` (optionally SHA-256 locked via `[bench].lock = true`) with a `SIGKILL` watchdog, output-equivalence checks, wrapper vs. raw `_NATIVE` overhead split, verified-only baselines (`--save-baseline` / `--compare`), speedup gates (`--check`), and release assembly DIV/SIMD inspection (`--asm`).

`f args ⦃ res => P res ⦄` is Aeneas's total-correctness triple: the Rust function terminates without panicking or overflowing and its result satisfies `P`.

`verleank audit` for Rust projects checks SHA-256 locks, a **safe-Rust policy** (no `unsafe`, raw pointers, `extern`, dependencies, `build.rs`, proc macros, `.cargo/config*`, `rust-toolchain*`, or conditional compilation other than `#[cfg(test)]`; `cargo check` with `-F unsafe-code`), **deterministic re-transpilation** (`--spec python`), **byte-for-byte re-translation** of the crate (including locked snapshots of every Lean declaration generated from `types.rs` / `spec.rs`), `time_complexity_policy` (when timed), the Lean source-escape scan, `#print axioms` + biconditional `SpecEquiv`, locked-spec closure, `bwrap`-sandboxed `lake comparator` in a workspace rebuilt from scratch, `cargo test` + Python Hypothesis PBT, and PyO3 FFI binary integrity (if `dist/` was built). Charon + Aeneas are reported as trusted translators in the TCB footprint.

Worked examples:
- [`projects/kadane/`](../projects/kadane) — the example from the [README](../README.md): `--spec python --impl rust` with an overflow-free loop, a `TimeM` bound, and a zero-copy NumPy module.
- [`projects/rust_isqrt/`](../projects/rust_isqrt) — pure `--spec lean --impl rust` verification (`isqrt` loop, `&mut u64`, locked `struct`).
- [`projects/numpy_verified/`](../projects/numpy_verified) — full `verleank hunt` → `--spec python --impl rust` (idiomatic `Spec.lean` + `SpecEquiv.lean`) → `TimeM` complexity → zero-copy PyO3/`rust-numpy` FFI → `verleank bench` optimization pipeline replacing real NumPy `arange_i64` (1.32× faster than NumPy C via AVX2 auto-vectorization) and `take_wrap` (eliminating NumPy's `O(|idx|/n)` C infinite-loop hang via formally proved Barrett reduction).
- [`projects/yaml_verified/`](../projects/yaml_verified) and [`projects/yaml_verified_lean/`](../projects/yaml_verified_lean) — one Python contract, proved for a Rust and for a Lean implementation: a YAML string writer without a text-changing bug in PyYAML. Speed and proof effort are compared in [yaml_case_study.md](yaml_case_study.md).
- [`projects/yaml_dump_verified/`](../projects/yaml_dump_verified) — `--spec python --impl lean`: a small YAML dumper for nested data, proved to read back as the same data.

Details, proof idioms, and limitations are in [rust_aeneas_guide.md](rust_aeneas_guide.md).

---

## 5. Commands and options

| Command | Description | Key Flags |
|---|---|---|
| `verleank init <dir>` | Create a new project workspace | `--spec {python,lean,rust}`, `--impl {lean,rust,python}`, `--spec-mode {idiomatic,extend,direct}`, `--lock-impl`, `--name NAME`, `--transpiler {python,native}`, `--aeneas-dir PATH` (`--impl rust`), `--force` |
| `verleank hunt [dir]` | Fuzz an external SUT (`pbt/sut.py`) against `spec/spec.py` with `SIGKILL` timeouts & PEP 669 coverage | `--target NAME`, `--with PKG`, `--coverage`, `--coverage-module MOD`, `--save`, `--repro`, `--timeout-s SEC`, `--max-examples N`, `--seed N`, `--offline`, `--json` |
| `verleank sync [dir]` | Check spec, generate & lock Lean artifacts, PBT scaffolds, `playground.py`, and prompt | `--spec-mode {idiomatic,extend,direct}`, `--transpiler {python,native}`, `--no-compile`, `--no-stage1`, `--aeneas-dir PATH` |
| `verleank translate [dir]` | Rust projects: re-run Charon + Aeneas after a Rust edit and check against locks | `--aeneas-dir PATH`, `--no-compile` |
| `verleank pbt [dir]` | Run Hypothesis (Python / FFI), Plausible (Lean), and/or `cargo test` (Rust) PBT | `--python`, `--lean`, `--ffi`, `--rust` |
| `verleank prompt [dir]` | Refresh and display/copy `prompts/agent_task.md` (or `prompts/optimize_task.md`) | `--optimize`, `--print`, `--copy` |
| `verleank ffi [dir]` | Compile verified Lean `Impl` (`<Python.h>`) or safe Rust crate (zero-copy PyO3 + `rust-numpy`) to `.so` + Python drop-in | `--native-cpu`, `--bench`, `--allow-unverified`, `--no-pbt` |
| `verleank bench [dir]` | Multi-scenario benchmarking of compiled FFI vs. SUT/oracle with baselines, speedup gates & Rust release ASM | `--target NAME`, `--compare`, `--save-baseline`, `--check`, `--asm`, `--native-cpu`, `--allow-unverified`, `--json` |
| `verleank audit [dir]` | Run full zero-trust audit & TCB footprint report | `--json`, `--skip-pbt`, `--transpiler {python,native}`, `--no-stage1`, `--aeneas-dir PATH`, `--expect-fingerprint SHA256`, `--allow-unsandboxed` |
| `verleank guide` | Print the Spec Writing Guide (`docs/spec_guide.md`) | — |

---

## 6. Project files and who owns them

```text
projects/<name>/
├── verleank.toml              # Project manifest (updated by `verleank sync`)
├── .verleank/
│   ├── locks.json             # SHA-256 locks for read-only TCB files & FFI artifacts
│   └── bench_baseline.json    # Optional verified-only baseline timings (`verleank bench --save-baseline`)
├── spec/
│   └── spec.py                # [USER / LOCKED] Python spec/impl (`--spec python` or `--impl python`)
├── pbt/
│   ├── test_spec_pbt.py       # Auto-generated `@given` Hypothesis suite importing `<name>_ffi as verified`
│   ├── test_domain_pbt.py     # [AGENT / USER] Optional domain-specific Hypothesis PBT & edge cases
│   ├── sut.py                 # [USER] Optional untrusted external SUT adapter for `verleank hunt` / `bench`
│   ├── bench.py               # [USER] Optional multi-scenario benchmarks (lockable via `[bench].lock = true`)
│   └── counterexamples.json   # Saved bug-hunt counterexamples replayed by `ffi`, `pbt --ffi`, `playground.py`, `audit`
├── prompts/
│   ├── agent_task.md          # Generated handoff prompt for verification
│   └── optimize_task.md       # Generated handoff prompt for verified optimization (`verleank prompt --optimize`)
├── playground.py              # Auto-generated Python playground (imports `spec` & verified FFI `.so`)
├── dist/                      # Optional compiled native `.so` + `<name>_ffi.py` wrapper
└── lean/
    ├── lean-toolchain         # Pinned Lean v4.36.0
    ├── lakefile.toml          # References `verleank` & `plausible` via `[[require]] path`
    ├── GeneratedTypes.lean    # [LOCKED] Pure shared ADTs (only emitted for custom dataclasses/unions)
    ├── GeneratedSpec.lean     # [LOCKED] Pure `py2lean` spec (TCB; `@oracle` skipped)
    ├── Challenge.lean         # [LOCKED] Exact obligations (`Spec`, `SpecEquiv`, `Impl`, `*_correct`)
    ├── comparator.json        # [LOCKED] `lake comparator` config
    ├── Spec.lean              # [AGENT] Idiomatic spec (`idiomatic`), or [USER / LOCKED] (`--spec lean` / `extend`)
    ├── SpecEquiv.lean         # [AGENT] Biconditional (`↔`) or one-way (`→`) proofs to primary spec
    ├── Impl.lean              # [AGENT] Fast verified Lean implementation (or [USER / LOCKED] if `--lock-impl`)
    ├── Proof.lean             # [AGENT] Correctness proofs importing `SpecEquiv`
    ├── PBT.lean               # Auto-generated Lean `Plausible` runner (runs auto + `DomainPBT.checks`)
    ├── DomainPBT.lean         # [AGENT / USER] Domain-specific Lean `Plausible` PBT & mutant checks
    └── Sandbox.lean           # Auto-generated Lean `#eval` playground importing verified `Impl`
```

Rust + Aeneas projects (`--impl rust`) add `rust/` + `lean/<Crate>/` (plus `RustBridge.lean` / `TimeM.lean` / `TimedFuns.lean` when using `--spec python` / complexity bounds); see [rust_aeneas_guide.md](rust_aeneas_guide.md#3-project-layout--ownership).

---

## 7. Repository structure and developer checks

The repository strictly separates the **Trusted Computing Base (`core/`)** from untrusted workflow utilities (`cli/`), example benchmarks (`examples/`), and test suites (`tests/`):

```text
├── pyproject.toml             # Unified root uv/ty/pytest config (`pyspec` + `verleank`)
├── core/                      # === TRUSTED COMPUTING BASE (TCB) ===
│   ├── lean/                  # Lean package `verleank` (TCB only; zero benchmarks)
│   │   ├── SpecCore/          # Idiomatic Lean 4 spec library (Order, Bag, Frame, Aggregate, Search, Refine, PBT)
│   │   ├── FFI/               # Verified binary `Codec.lean`, `Transpiler.lean`, 45-LOC `verleank_runtime.h`
│   │   ├── TranspilerCore.lean  # Self-transpiled pure total PyIR -> LeanIR lowering pass
│   │   ├── TranspilerProof.lean # Kernel-verified big-step semantic preservation proof (function bodies)
│   │   ├── ContractProof.lean   # Kernel-verified translation of `@requires` / `@ensures`
│   │   └── Tests/CorePBT.lean   # Plausible PBT for SpecCore + TranspilerCore
│   └── python/pyspec/         # Pure total immutable Python DSL, 2-stage checker, transpiler & FFI codegen
├── cli/verleank/              # Project workflow CLI (`init`, `hunt`, `sync`, `translate`, `pbt`, `prompt`, `ffi`, `bench`, `audit`, `guide`)
│   └── aeneas.py, rust_scaffold.py, rust_audit.py, rust_ffi.py, time_spec.py, hunt.py, bench.py
├── examples/                  # === EXAMPLE BENCHMARKS (outside TCB) ===
│   ├── lean/                  # Lean package `verleank_examples` (`require verleank`)
│   │   ├── Benchmarks/        # 6 verified benchmarks, `PyRoundtrip.lean` & `FFIExports.lean`
│   │   ├── GeneratedSpecs/    # Auto-generated Lean specs for the 6 Python benchmarks
│   │   └── Tests/BenchmarkPBT.lean
│   └── python/benchmarks/     # 6 reference Python benchmark specs + `ffi_spec.py`
├── projects/                  # Showcase projects (`kadane`, `sat_solver`, `rust_isqrt`, `numpy_verified`, `yaml_verified`, `yaml_verified_lean`, `yaml_dump_verified`)
├── tests/                     # Checker, PBT, round-trip, differential, self-host, FFI, CLI, hunt, bench, TimeM & Rust suites
├── docs/
│   ├── REFERENCE.md           # This file: all options, files, and checks
│   ├── pyspec_subset.md       # Exact normative Python subset & 1-to-1 Lean 4 translation reference
│   ├── spec_guide.md          # Practical Spec Writing Guide
│   ├── rust_aeneas_guide.md   # Rust + Aeneas workflow, Python specs, TimeM, PyO3 FFI, benchmarking & trust model
│   ├── lean_style_guide.md    # Lean 4.36.0 performance & `vcgen` / `grind` style guide
│   └── numpy_bug_hunt.md      # NumPy 2.5.5 / `main` bug-hunt findings discovered via `verleank hunt --coverage`
└── scripts/
    ├── verify_lean.sh         # core/lean & examples/lean build, kernel check & Plausible PBT
    └── generate_specs.py      # Regenerate `core/lean/{TranspilerCore,FFI/Transpiler}.lean` & `examples/lean/GeneratedSpecs/*.lean`
```

Run the repository verification gates:

```bash
# Lean boundary check, build, independent kernel replay & Plausible PBT (core + examples)
./scripts/verify_lean.sh

# Strict static type check (`ty`, zero warnings allowed)
uv run ty check --error-on-warning core/python/pyspec cli/verleank scripts tests

# Full Python, differential, transpiler, FFI, hunt, bench & CLI test suites
uv run pytest -v tests
```
