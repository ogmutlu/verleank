# verleank

**Verify in Lean, link into Python.**

`verleank` is a verification workflow and toolchain built on **Lean 4.36.0** (`Std.WP`, `vcgen`, `grind`, `Plausible`, `lake comparator`) and a strict Python specification subset (`pyspec` + Astral `ty` + Hypothesis).

Write a small, readable specification in strict Python (`spec/spec.py`) or Lean (`lean/Spec.lean`), let any coding agent synthesize and prove a fast Lean 4 implementation (`Impl.lean` + `Proof.lean`), optionally compile it to a native `.so` Python drop-in (`verleank ffi`), and verify everything with a zero-trust, `bwrap`-sandboxed kernel audit (`verleank audit`).

```text
spec/spec.py (or lean/Spec.lean)
   │
   ▼  verleank sync
Locked TCB: GeneratedSpec.lean + Challenge.lean + comparator.json (SHA-256)
   │
   ▼  verleank pbt --python
Step 0 Hypothesis PBT on executable body or @oracle
   │
   ▼  verleank prompt --copy  ──►  Coding Agent (Codex / Claude / etc.)
Agent writes: Spec.lean (idiomatic), SpecEquiv.lean (↔), Impl.lean, Proof.lean
   │
   ▼  verleank pbt --lean     (optional Plausible fast-fail)
   ▼  verleank ffi --bench    (optional native .so + typed Python drop-in + binary PBT)
   ▼  verleank audit
Zero-trust gate: locks + re-transpile + escape scan + bwrap lake comparator + PBT + TCB report
```

---

## 1. Prerequisites & Setup

Required system tools:
- **Lean 4.36.0** (`lean`, `lake`) — pinned in [`lean/lean-toolchain`](lean/lean-toolchain) (`leanprover/lean4:v4.36.0`).
- **Bubblewrap (`bwrap`)** — used by Lean 4.36's `lake comparator` for sandboxed kernel replay.
- **`uv`** — manages the Python 3.11+ environment (`ty`, `hypothesis`, `pytest`).
- **C compiler (`cc`, `gcc`, or `clang`)** — required for `verleank ffi` and `--transpiler native`.

Install the Python environment and build the Lean core libraries once:

```bash
uv sync --project python
./scripts/verify_lean.sh
```

Check that the CLI works:

```bash
uv run --project python verleank --help
```

*(Tip: run `uv run --project python verleank guide` anytime to print the 1-page [Spec Writing Guide](docs/spec_guide.md).)*

---

## 2. Tutorial: Python Spec → Verified Lean → Native `.so`

This walkthrough creates a project under `projects/tri_sum` where you specify an $O(n)$ loop in Python and an agent refines and proves an $O(1)$ Lean implementation.

### Step 1 — Initialize a project

```bash
uv run --project python verleank init projects/tri_sum --from python
```

Useful flags on `init`:
- `--from lean` — start directly from a handwritten `lean/Spec.lean` instead of Python.
- `--transpiler native` — use the compiled Lean `TranspilerCore` `.so` binary instead of the Python reference lowering pass (both produce byte-for-byte identical Lean output).
- `--direct` — skip `Spec.lean` / `SpecEquiv.lean` and prove `Impl.lean` directly against `GeneratedSpec.lean` (by default, Python-origin projects enable `idiomatic_spec = true`).

`init` does **not** copy `SpecCore`, `PyCompat`, or `Plausible` into your project—it writes Lake `[[require]] path` dependencies in `lean/lakefile.toml` so your project stays clean and reuses prebuilt `.olean` caches.

### Step 2 — Write your specification (`spec/spec.py`)

Every public function declares its role explicitly with one decorator:
- `@target` — entrypoint(s) to implement, verify, and (optionally) export via FFI. Can have an executable body or a `...` stub.
- `@spec` — pure mathematical helper/predicate used inside `@requires` / `@ensures`.
- `@oracle(for_="...")` — optional executable PBT oracle for a stub `@target` (e.g., an $O(2^n)$ brute-force SAT checker). Never weakens `@target`'s contract.

Example `projects/tri_sum/spec/spec.py`:

```python
from __future__ import annotations

from pyspec import ensures, requires, target


@target
@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, r: 2 * r == n * (n - 1), label="gauss_formula")
def tri_sum(n: int) -> int:
    """Naive O(n) reference specification for 0 + 1 + ... + (n - 1)."""
    total: int = 0
    for i in range(n):
        total = total + i
    return total
```

**Working with custom ADTs & dependent preconditions (like a SAT solver):**
If your `@target` uses a custom frozen dataclass with cross-field invariants (e.g., `CNF` where `0 <= lit.var < cnf.num_vars`) and a slow `@oracle`, attach a PBT-only Hypothesis `@strategy(...)` directly on `@target` (ignored by `py2lean`, automatically inherited by `@oracle`):

```python
from hypothesis import strategies as st
from pyspec import strategy

@target(ffi=False)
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

See [docs/spec_guide.md](docs/spec_guide.md) for all `pyspec` rules (`bool` vs. `Prop`, `forall_in_range`, frozen ADTs, `variant(...)`, and ownership rules).

### Step 3 — Sync & lock the ground-truth Lean spec

```bash
uv run --project python verleank sync projects/tri_sum
```

`sync` runs:
1. **Stage 1 (`ty`) + Stage 2 (`pyspec.checker`)** static validation (bans `Any`, `cast`, `eval`, `int`/`bool` conflation, aliased mutable containers).
2. **Verified `py2lean` transpilation** → writes read-only `lean/GeneratedSpec.lean` and verifies it compiles with `lake build`.
3. **Challenge & lock generation** → writes read-only `lean/Challenge.lean`, `lean/comparator.json` (locking `Spec.*`, `Impl.*`, biconditional `SpecEquiv.*_equiv`, and `*_correct`), and SHA-256 hashes in `.verleank/locks.json`.
4. **Scaffolds & agent prompt** → writes starter stubs (`lean/Spec.lean`, `lean/SpecEquiv.lean`, `lean/Impl.lean`, `lean/Proof.lean`), PBT suites (`pbt/test_spec_pbt.py`, `lean/PBT.lean`), and `prompts/agent_task.md`.

### Step 4 — Run Step 0 Python PBT (before writing any Lean)

```bash
uv run --project python verleank pbt projects/tri_sum --python
```

This fuzzes your naive executable `@target` (or `@oracle`) against all executable `@requires` / `@ensures` clauses using Hypothesis to catch spec bugs early.

### Step 5 — Hand off to a coding agent

Copy or print the generated task prompt:

```bash
uv run --project python verleank prompt projects/tri_sum --copy
# or: uv run --project python verleank prompt projects/tri_sum --print
```

Paste the prompt into your coding agent (Codex, Claude Code, etc.). The agent owns and completes:
- `lean/Spec.lean` — clean, pure-functional, human-auditable Lean 4 specification.
- `lean/SpecEquiv.lean` — **biconditional (`↔`)** proofs that `Spec` is equivalent to locked `GeneratedSpec` (so you can audit readable `Spec.lean` by eye instead of raw generated Lean).
- `lean/Impl.lean` — fast, total Lean 4.36.0 implementation (see [docs/lean_style_guide.md](docs/lean_style_guide.md) for Perceus `Array`, `UInt64`, and `while ... decreasing` patterns).
- `lean/Proof.lean` — imports `SpecEquiv` and proves every `<target>_correct` theorem required by `lean/Challenge.lean`.

### Step 6 — Run Lean `Plausible` PBT

Once `lean/Impl.lean` is implemented, run Lean property-based testing to fast-fail catch bugs before finishing proofs:

```bash
uv run --project python verleank pbt projects/tri_sum --lean
```

*(For custom ADTs or `Prop` postconditions, remove the `-- verleank:autogen` line at the top of `lean/PBT.lean` and add custom `Plausible` checks there.)*

### Step 7 — Build a native `.so` Python drop-in (optional, for FFI-supported types)

```bash
uv run --project python verleank ffi projects/tri_sum --bench
```

This compiles `lean/Impl.lean` and its transitive C IR into `dist/libtri_sum.so` + a `ty`-clean Python wrapper `dist/tri_sum_ffi.py`, records `Impl.lean`'s SHA-256 in `.verleank/locks.json`, runs Hypothesis binary PBT on the compiled `.so`, and benchmarks native vs. Python speed.

*(Supported FFI types: `int`, `nat`, `bool`, `str`, `list[int]`, `list[nat]`, `Optional[int]`, `Optional[nat]`, `Graph`, and fallible `Except PyError`. Mark custom-ADT targets with `@target(ffi=False)`.)*

### Step 8 — Run the zero-trust final audit

```bash
uv run --project python verleank audit projects/tri_sum
```

*(Add `--json` for machine-readable CI output.)*

`verleank audit` independently verifies:
1. **SHA-256 locks** — `spec/spec.py`, `lean/GeneratedSpec.lean`, `lean/Challenge.lean`, and `lean/comparator.json` are untouched.
2. **Deterministic re-transpilation** — re-running `pyspec.checker` + `py2lean` reproduces `lean/GeneratedSpec.lean` byte-for-byte.
3. **Static source-escape scan** — rejects `sorry`, `admit`, custom `axiom`, `opaque`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `partial def`, `set_option debug.*`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and unauthorized `PyCompat` imports.
4. **`lake build` + `#print axioms`** — confirms clean compilation and fast-fails on weakened `SpecEquiv` signatures or non-standard axioms.
5. **`bwrap`-sandboxed `lake comparator`** — independently replays `Challenge` vs. `Proof` through Lean's kernel inside Bubblewrap, verifying exact signatures and permitted axioms (`propext`, `Classical.choice`, `Quot.sound`) for `Spec.*`, `SpecEquiv.*_equiv`, `Impl.*`, and `*_correct` in a single pass.
6. **PBT suites** — runs Lean `Plausible` and Python Hypothesis tests.
7. **FFI binary integrity** (if `dist/` was built) — checks `.so` matches the audited `Impl.lean` hash, `ty check` passes on the wrapper, and binary PBT passes.
8. **TCB Footprint Report** — prints the exact files, line counts, `SpecCore` predicates, and Lean axioms you actually trust.

---

## 3. Lean-Origin Workflow (`--from lean`)

If you prefer writing your specification directly in Lean 4:

```bash
uv run --project python verleank init projects/my_algo --from lean
# Edit projects/my_algo/lean/Spec.lean
uv run --project python verleank sync projects/my_algo
uv run --project python verleank prompt projects/my_algo --copy
# Agent writes lean/Impl.lean and lean/Proof.lean
uv run --project python verleank pbt projects/my_algo
uv run --project python verleank audit projects/my_algo
```

---

## 4. CLI Reference

| Command | Description | Key Flags |
|---|---|---|
| `verleank init <dir>` | Create a new project workspace | `--from {python,lean}`, `--name NAME`, `--transpiler {python,native}`, `--direct`, `--force` |
| `verleank sync [dir]` | Check spec, generate & lock Lean artifacts, scaffolds, and prompt | `--transpiler {python,native}`, `--no-compile`, `--no-stage1` |
| `verleank pbt [dir]` | Run Hypothesis / Plausible / FFI PBT | `--python`, `--lean`, `--ffi` |
| `verleank prompt [dir]` | Refresh and display/copy `prompts/agent_task.md` | `--print`, `--copy` |
| `verleank ffi [dir]` | Compile verified Lean `Impl` to `.so` + typed Python wrapper | `--bench`, `--allow-unverified`, `--no-pbt` |
| `verleank audit [dir]` | Run full zero-trust audit & TCB footprint report | `--json`, `--skip-pbt`, `--transpiler {python,native}`, `--no-stage1` |
| `verleank guide` | Print the Spec Writing Guide (`docs/spec_guide.md`) | — |

---

## 5. Project Layout & Ownership

```text
projects/<name>/
├── verleank.toml              # Project manifest (updated by `verleank sync`)
├── .verleank/
│   └── locks.json             # SHA-256 locks for read-only TCB files & FFI Impl hash
├── spec/
│   └── spec.py                # [USER / LOCKED] Ground-truth Python spec (`--from python`)
├── pbt/
│   ├── test_spec_pbt.py       # Auto-generated `@given` Hypothesis suite (managed by `verleank sync`)
│   └── test_domain_pbt.py     # [AGENT / USER] Optional domain-specific Hypothesis PBT & edge cases
├── prompts/
│   └── agent_task.md          # Generated handoff prompt for coding agents
├── sandbox.py                 # Auto-generated Python playground (imports spec, oracle & FFI `.so`)
├── dist/                      # Optional compiled native `.so` + `<name>_ffi.py` wrapper
└── lean/
    ├── lean-toolchain         # Pinned Lean v4.36.0
    ├── lakefile.toml          # References `verleank` & `plausible` via `[[require]] path`
    ├── GeneratedTypes.lean    # [LOCKED] Pure shared ADTs (only emitted for custom dataclasses/unions)
    ├── GeneratedSpec.lean     # [LOCKED] Pure `py2lean` spec (TCB; only `SpecEquiv` / `Challenge` import it)
    ├── GeneratedOracle.lean   # Non-TCB Lean `@oracle` defs for `DomainPBT` / `Sandbox` (if present)
    ├── Challenge.lean         # [LOCKED] Exact obligations (`Spec`, `SpecEquiv`, `Impl`, `*_correct`)
    ├── comparator.json        # [LOCKED] `lake comparator` config
    ├── Spec.lean              # [AGENT] Idiomatic Lean spec (or [USER / LOCKED] if `--from lean`)
    ├── SpecEquiv.lean         # [AGENT] Biconditional `Spec ↔ GeneratedSpec` proofs
    ├── Impl.lean              # [AGENT] Fast verified Lean implementation
    ├── Proof.lean             # [AGENT] Correctness proofs importing `SpecEquiv`
    ├── PBT.lean               # Auto-generated Lean `Plausible` runner (runs auto + `DomainPBT.checks`)
    ├── DomainPBT.lean         # [AGENT / USER] Domain-specific Lean `Plausible` PBT & mutant checks
    └── Sandbox.lean           # Auto-generated Lean `#eval` playground importing verified `Impl`
```

---

## 6. Repository Structure & Developer Checks

```text
├── lean/
│   ├── SpecCore/              # Idiomatic Lean 4 spec library (Order, Bag, Frame, Aggregate, Search, Refine, PBT)
│   ├── PyCompat/              # Python semantic shim (PyError, floored // / %, negative indexing, slicing)
│   ├── Benchmarks/            # 6 verified benchmarks, Python round-trip proofs & TranspilerCore soundness proofs
│   ├── GeneratedSpecs/        # Auto-generated Lean specs (including self-hosted TranspilerCore.lean)
│   └── FFI/                   # Lean 4.36 C runtime header (`verleank_runtime.h`) & `@[export]` modules
├── python/
│   ├── pyspec/                # Strict Python DSL, 2-stage checker, Hypothesis PBT, verified transpiler & FFI builder
│   ├── verleank/              # `verleank` CLI (`init`, `sync`, `pbt`, `prompt`, `ffi`, `audit`, `guide`)
│   ├── benchmarks/            # Reference Python benchmark specs
│   ├── scripts/               # `generate_specs.py`
│   └── tests/                 # Checker, PBT, round-trip, differential, self-host, FFI & CLI suites
├── docs/
│   ├── spec_guide.md          # 1-page Spec Writing Guide
│   └── lean_style_guide.md    # Lean 4.36.0 performance & `vcgen` / `grind` style guide
└── scripts/
    └── verify_lean.sh         # SpecCore/PyCompat boundary check + lake build + lake check + lake test
```

Run the repository verification gates:

```bash
# Lean boundary check, build, independent kernel replay & Plausible PBT
./scripts/verify_lean.sh

# Strict static type check (`ty`, zero warnings allowed)
uv run --project python ty check --project python --error-on-warning \
  python/pyspec python/verleank python/scripts python/tests

# Full Python, differential, transpiler, FFI & CLI test suites
uv run --project python pytest -c python/pyproject.toml -v python/tests
```

Further reading:
- [Spec Writing Guide](docs/spec_guide.md)
- [Lean 4.36.0 Performance & Verification Style Guide](docs/lean_style_guide.md)
- [Engineering & Verification Contract](AGENTS.md)
- [Architecture Decision Log](DECISIONS.md)
- [Project Status](STATUS.md)
