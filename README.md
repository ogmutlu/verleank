# verleank

**Verify in Lean, link into Python.**

verleank is an experimental toolchain for verified code written by AI agents. You describe what a function should do. A
coding agent writes a fast implementation and proves in [Lean](https://lean-lang.org/) that it does exactly that.
verleank checks the proof and turns the code into a module that you can import in Python.

| | What it is | Languages | Who writes it |
|---|---|---|---|
| **Specification** | what the function should do | Python, Lean, or Rust | you |
| **Implementation** | the fast version | Lean, safe Rust, or Python | the agent |
| **Proof** | why the fast version is correct | Lean | the agent |

You review the specification. You don't have to trust the agent, because `verleank audit` checks everything it wrote.

## Example: verified Rust in Python

The task is a classic one: find the largest sum of neighboring numbers in a list. For `[-2, 1, -3, 4, -1, 2, 1, -5, 4]`
the answer is 6, from `4, -1, 2, 1`. The finished project is in [`projects/kadane`](projects/kadane).

### 1. Write the specification

```sh
verleank init projects/kadane --spec python --impl rust
```

The folder already exists in this repository, so pick another name if you want to follow along.

Describe the function in `spec/spec.py`:

```python
from __future__ import annotations

from pyspec import ensures, requires, spec, target
from pyspec.predicates import sum_range


@spec
def try_every_slice(xs: list[int]) -> int:
    """The largest sum, found by adding up every slice."""
    best: int = sum_range(xs, 0, 1)
    for i in range(len(xs)):
        for j in range(i + 1, len(xs) + 1):
            best = max(best, sum_range(xs, i, j))
    return best


@spec
def max_subarray_time_bound(xs: list[int]) -> int:
    """The loop may run at most once per number."""
    return len(xs)


@target
@requires(lambda xs: 0 < len(xs), label="not_empty")
@ensures(lambda xs, res: res == try_every_slice(xs), label="same_as_try_every_slice")
def max_subarray(xs: list[int]) -> int:
    """Largest sum of a non-empty slice of `xs`."""
    ...
```

- **`try_every_slice`** is a slow but simple version. `@spec` makes it usable in the specification.
- **`@ensures`** says what must be true for the result `res`: it has to be the same as the result of the slow version.
  Keep the slow version simple, because a mistake in it would become part of the specification.
- **`@requires`** says which inputs are allowed. An empty list has no non-empty slice, so there is no right answer.
- **The body of `max_subarray`** is just `...`, because the agent writes the real version in Rust.
- **`max_subarray_time_bound`** is optional. It asks for a proof that the fast version needs only one pass over the
  list.

The specification is translated to Lean, so it can only use the [supported part of Python](docs/pyspec_subset.md).

For many functions, you don't need a slow version: `@ensures` can also describe the result directly, as in the
[SAT solver below](#example-the-specification-of-a-sat-solver). The [guide](docs/spec_guide.md) helps you choose.

### 2. Lock the specification

```sh
verleank sync projects/kadane
```

This checks the specification, translates it to Lean, and locks it. If anyone changes it later, the audit fails.

### 3. Hand it to a coding agent

```sh
verleank prompt projects/kadane --copy
```

This copies a complete task description that you can paste into a coding agent. For this project, the agent writes
`rust/src/lib.rs`:

```rust
pub mod types;

/// Kadane's algorithm: one pass over the list.
pub fn max_subarray(xs: &[i64]) -> i128 {
    let mut here = xs[0] as i128; // largest sum of a slice that ends at the current number
    let mut best = here; // largest sum so far
    let mut i = 1;
    while i < xs.len() {
        let x = xs[i] as i128;
        here = if here > 0 { here + x } else { x };
        if here > best {
            best = here;
        }
        i += 1;
    }
    best
}
```

The agent also replaces the starter test in `rust/tests/domain_pbt.rs`, which belongs to a different example.

`verleank translate` turns the Rust code into Lean with [Aeneas](https://github.com/AeneasVerif/aeneas). The agent then
proves two theorems about it in `lean/Proof.lean`:

```lean
theorem max_subarray_correct (xs : Slice I64) (h_pre : Spec.max_subarray_pre xs) :
    Kadane.max_subarray xs ⦃ res => Spec.max_subarray_post xs res ⦄

theorem max_subarray_time_bound (xs : Slice I64) (h_pre : Spec.max_subarray_pre xs) :
    Kadane.Timed.max_subarray (Spec.max_subarray_time_bound xs + 1) xs ⦃ tm => tm.time ≤ Spec.max_subarray_time_bound xs ⦄
```

The first says that for every allowed list, the Rust function finishes without a panic or an overflow and returns the
right result. The second says that its loop runs at most once per number.

`Spec` is a readable version of your specification in Lean, which the agent also writes. In `lean/SpecEquiv.lean`, it
proves that `Spec` means the same as your Python code.

### 4. Build the Python module and check everything

```sh
verleank ffi projects/kadane
verleank audit projects/kadane
```

`ffi` compiles the Rust code into a Python module and compares it with your slow version on many random inputs. `audit`
then checks the whole project, including the module:

```text
=== verleank Audit Report: kadane (python->rust) — PASS ===
```

This is what happens when something is wrong:

| Mistake | Who finds it |
|---|---|
| `best` starts at `0` instead of `xs[0]` | The tests: for `[1]`, the result is `0` instead of `1`. |
| The Rust code adds in `i64` instead of `i128` | The proof. The generated tests pass, but the sum of `[2**62, 2**62]` doesn't fit into an `i64`. |
| The Rust code changes after the proof | `ffi`, which refuses to build it, and the audit: `retranslate_determinism` |
| The agent leaves a gap in the proof | The audit: `source_escape_scan: lean/Proof.lean:141 [sorry]` |
| The agent makes the specification easier | The audit: `spec_locks: Locked file modified: spec/spec.py` |

### 5. Use it in Python

```python
import sys

sys.path.insert(0, "projects/kadane/dist")
from kadane_ffi import max_subarray

max_subarray([-2, 1, -3, 4, -1, 2, 1, -5, 4])  # 6
```

NumPy arrays are passed without copying: a million numbers take about 2 ms. The same loop in Python takes about 90 ms
for a list, and 180 ms for a NumPy array.

The module doesn't check `@requires`, because the proof assumes it. Set `kadane_ffi.CHECK_REQUIRES = True` while
debugging to get an error for inputs that aren't allowed.

## Example: the specification of a SAT solver

A SAT solver finds out if a logical formula can be true. Asking for the same result as a slow version doesn't work here,
because a formula can have several solutions, and all of them are right. So
[`projects/sat_solver`](projects/sat_solver) describes the result with conditions. This is the main part of its
specification:

```python
@dataclass(frozen=True)
class Sat:
    """Formula is satisfiable, witnessed by total assignment `model`."""

    model: list[bool]


@dataclass(frozen=True)
class Unsat:
    """Formula has no satisfying total assignment."""


SatResult: TypeAlias = Sat | Unsat


@spec
def valid_sat_result(cnf: CNF, res: SatResult) -> PropLike:
    """Top-level SAT contract: sound witness on `Sat`, complete refutation on `Unsat`."""
    match res:
        case Sat(model):
            return len(model) == cnf.num_vars and eval_cnf(cnf, model)
        case Unsat():
            return forall(
                list[bool],
                lambda a: implies(len(a) == cnf.num_vars, not eval_cnf(cnf, a)),
            )


@target
@requires(lambda cnf: valid_cnf(cnf), label="valid_cnf")
@ensures(lambda cnf, res: valid_sat_result(cnf, res), label="sat_sound_and_complete")
def solve_sat(cnf: CNF) -> SatResult:
    """Top-level SAT solver entry point: returns `Sat(model)` or `Unsat()`."""
    ...
```

- **`Sat`:** the model has one value per variable and makes the formula true. The solver may return any such model.
- **`Unsat`:** no assignment makes the formula true. `forall` says this about every possible list, so tests can't check
  it completely, but a proof can.
- **`valid_cnf` and `eval_cnf`** are short `@spec` functions in the same file. `eval_cnf` says if an assignment makes
  the formula true.

The file also has an `@oracle`, a slow version that tries every assignment. It's only used in tests, which check that
both versions agree on whether there is a solution. The solver itself is written and proved in Lean.

## Install

You need Linux and:

- [Lean 4.36.0](https://lean-lang.org/install/) (`lean` and `lake`)
- [uv](https://docs.astral.sh/uv/), which installs the Python tools
- [Bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`), the sandbox for the audit
- a C compiler, for Python modules from Lean code
- for Rust: `cargo` and a built checkout of [Aeneas](https://github.com/AeneasVerif/aeneas), as described in the
  [Rust guide](docs/rust_aeneas_guide.md#1-prerequisites)

Then run this in the repository:

```sh
uv tool install --editable .
uv sync
./scripts/verify_lean.sh
```

To see if it works, audit a finished project. This one doesn't need Rust:

```sh
verleank audit projects/sat_solver
```

## Features

### Specifications

- **Three languages:** a strict subset of Python, Lean, or Rust.
- **Two styles:** `@ensures` compares the result with a slow but simple version, or describes it with conditions.
- **Python that can be translated to Lean:** the types are checked with [ty](https://docs.astral.sh/ty/). Anything
  unclear is rejected, such as `Any`, changing a list in place, or operations that can fail.
- **Your own types:** frozen dataclasses and unions of them, also recursive ones.
- **Ready-made building blocks:** 18 predicates, such as `sorted_list`, `perm`, and `sum_range`, and 7 operations that
  never fail, such as `safe_div` and `get_or`.
- **Properties that can't be tested directly:** `forall` and `exists` over all values, and inductive relations with
  `@inductive` and `@rule`.
- **Helpers:** `@spec` for functions used in a specification, `variant` to show that a loop ends, and `label` for
  readable error messages.
- **A verified translation:** a Lean proof shows that translating function bodies and contracts to Lean keeps their
  meaning. `--transpiler native` uses the compiled version of the translator.
- **Three ways to use the Lean specification** (`--spec-mode`):
  - `idiomatic`: the agent writes a readable Lean version and proves that it's equivalent to yours.
  - `extend`: you write and lock the Lean version too, and can add more functions and theorems to it.
  - `direct`: there is no second version.

### Implementations and proofs

- **Three languages:** Lean, safe Rust, or the Python specification itself.
- **Existing code:** `--lock-impl` proves code that you already have, without changing it.
- **Time bounds:** for Rust, you can require a proof of how often a loop runs at most.
- **Prompts for agents:** `prompt` writes the task for the proof, and `prompt --optimize` the task for making verified
  code faster.

### Tests

- **Property-based tests for every language:** [Hypothesis](https://hypothesis.readthedocs.io/) for Python, Plausible
  for Lean, and `cargo test` for Rust.
- **Tests for your conditions:** `@oracle` adds a slow version in ordinary Python. The tests check that its results
  fulfill your `@ensures` conditions, before anyone starts a proof. Later, the finished module is compared with it.
- **Your own tests:** `@strategy` chooses the test inputs, and you can add test files for each language.
- **Bug hunting:** `hunt` tests an existing library, such as NumPy, against your specification. It stops calls that hang,
  measures coverage, and saves the inputs that fail. These are tested again on your verified version.

### Python modules

- **From Lean or Rust:** `ffi` compiles verified code into a module and tests it. It refuses code whose proof doesn't
  build or that changed after the proof, unless you use `--allow-unverified`. Before you share a module, run `audit`,
  which checks much more.
- **Many types:** numbers, booleans, text, lists, optional values, tuples, and your own dataclasses. The
  [reference](docs/REFERENCE.md) lists what works for Lean and for Rust.
- **NumPy without copying:** for one-dimensional arrays and Rust code.
- **Playground:** every project gets a `playground.py` to try out the specification and the verified version.
- **Benchmarks:** `bench` compares the speed with your specification or another library. It can save a baseline, require
  a minimum speedup, and show the machine code of Rust functions.

### The audit

`verleank audit` doesn't trust anything the agent wrote. It checks that:

- the specification and the theorems haven't changed since `sync`, and translating them again gives the same files
- the proof has no gaps, no extra axioms, and no tricks such as `sorry`, `native_decide`, or `unsafe`
- Lean's kernel accepts the proof when it's checked again independently, with `lake comparator`
- Rust code uses only safe Rust and no other packages
- the tests pass, and the compiled Python module really comes from the checked code

Code from the agent runs in a sandbox without network access and without your home folder. At the end, the audit lists
the files that you still have to trust. It also prints a fingerprint of the specification. Pass it to
`--expect-fingerprint` next time to be sure that nobody has changed the specification.

## Commands

| Command | What it does |
|---|---|
| `verleank init <dir>` | Creates a project. Choose the languages with `--spec` and `--impl`. |
| `verleank sync <dir>` | Checks, translates, and locks the specification. |
| `verleank pbt <dir>` | Runs the property-based tests. |
| `verleank prompt <dir>` | Writes the task for a coding agent. |
| `verleank translate <dir>` | Translates Rust code to Lean again after a change. |
| `verleank audit <dir>` | Checks the whole project. `--json` is useful for CI. |
| `verleank ffi <dir>` | Builds the Python module. |
| `verleank bench <dir>` | Measures the speed of the Python module. |
| `verleank hunt <dir>` | Looks for bugs in an existing library. |
| `verleank guide` | Shows the guide for writing specifications. |

The [reference](docs/REFERENCE.md#5-commands-and-options) has all options.

## Example projects

| Project | Languages | What it shows |
|---|---|---|
| [`kadane`](projects/kadane) | Python → Rust | The example above, with a time bound |
| [`sat_solver`](projects/sat_solver) | Python → Lean | A SAT solver, with its own types and a brute-force version to compare with |
| [`rust_isqrt`](projects/rust_isqrt) | Lean → Rust | An integer square root, specified in Lean |
| [`numpy_verified`](projects/numpy_verified) | Python → Rust | Replacements for two NumPy functions with bugs, with time bounds and benchmarks |
| [`yaml_verified`](projects/yaml_verified), [`yaml_verified_lean`](projects/yaml_verified_lean) | Python → Rust, Lean | One specification with two implementations: a YAML writer without a bug that PyYAML has |
| [`yaml_dump_verified`](projects/yaml_dump_verified) | Python → Lean | A small YAML writer for nested data, proved to read back as the same data |

There are six smaller examples in [`examples`](examples), such as sorting and binary search.

## Limits

- A proof is only as good as its specification. If the specification is wrong, the code can be wrong too.
- You still have to trust Lean, the reading of your Python specification, and the compilers. For Rust, you also have to
  trust Charon and Aeneas, which translate the code to Lean.
- Rust code can't use `unsafe`, other packages, or threads.
- Time bounds count how often a loop runs, not seconds. They work only for Rust functions with at most one loop.

## Learn more

- [Reference](docs/REFERENCE.md): all options, files, and checks, and a tutorial with a Lean implementation
- [Writing specifications](docs/spec_guide.md)
- [The Python subset](docs/pyspec_subset.md)
- [Rust and Aeneas](docs/rust_aeneas_guide.md)
- [Writing fast Lean code](docs/lean_style_guide.md)
- Case studies: [bugs in NumPy](docs/numpy_bug_hunt.md) and [writing YAML](docs/yaml_case_study.md)

## Development

```sh
./scripts/verify_lean.sh
uv run ty check --error-on-warning core/python/pyspec cli/verleank scripts tests
uv run pytest -v tests
```

`core/` contains the code that has to be trusted, and `cli/` everything else. Read [AGENTS.md](AGENTS.md) before you
change something. [DECISIONS.md](DECISIONS.md) explains why things are the way they are, and [STATUS.md](STATUS.md) what
is done.

## License

[MIT](LICENSE)
