# Case Study: A YAML String Writer That Never Changes the Text

PyYAML can silently change a string when it saves it. This case study proves a replacement for the part that
does this, twice: once written in Rust, once in Lean. Both are checked against the **same** Python contract.

| Project | Command | Implementation |
|---|---|---|
| [`projects/yaml_verified/`](../projects/yaml_verified) | `--spec python --impl rust --spec-mode direct` | `rust/src/lib.rs` |
| [`projects/yaml_verified_lean/`](../projects/yaml_verified_lean) | `--spec python --impl lean --spec-mode direct` | `lean/Impl.lean` |

---

## 1. The bug

`yaml.safe_dump` followed by `yaml.safe_load`, for the text `"a\n  b\tc"` stored 40 levels deep (PyYAML 6.0.5):

```text
saved:   'a\n  b\tc'
loaded:  'a\n\\   b\tc'      # a backslash and a space that were never there
```

`Emitter.write_double_quoted` breaks long lines. If the next line would start with a space, it writes a
backslash to protect that space. When the indentation alone is as wide as the line, it then breaks the line
again at the same place and writes a second backslash. Two backslashes mean a real backslash.

- **When it happens:** the indentation reaches the line width (by default 40 levels, or 20 with `indent=4`), and
  a space follows an escaped character such as a tab or line break. At normal depth it does not happen.
- **Which side is wrong:** the writer. PyYAML's two loaders and `ruamel.yaml` all read the same changed text.
- **Not affected:** `yaml.CSafeDumper`, which uses its own writer, was correct at every depth we tried.
- We found no existing report (searched December 2026); a draft is in [pyyaml_bug_report.md](pyyaml_bug_report.md). `verleank hunt projects/yaml_verified` finds the bug
  without help; its smallest example is the text `" \t  "`.

## 2. The contract

```python
@ensures(lambda text, column, indent, width, allow_unicode, res: read_quoted(res) == text)
def write_quoted(text: list[int], column: int, indent: int, width: int, allow_unicode: bool) -> list[int]: ...
```

`read_quoted`, also in `spec/spec.py`, defines how a loader reads a double-quoted string, one character at a
time. It is stricter than real loaders: it rejects whatever the writer does not need.

| Claim | Covered by |
|---|---|
| Every string that `write_quoted` writes reads back as the same text | **Proof** (total correctness: no crash, no overflow) |
| Whatever `read_quoted` accepts, PyYAML's loader reads the same way | Random tests, also on damaged strings |
| Lines are broken as in PyYAML: same output whenever PyYAML's output is right | Random tests |
| `verified_yaml.py`, which plugs the writer into PyYAML | Random tests on whole documents |
| The rest of PyYAML | Not covered |

The third row matters because a writer that never breaks a line would also meet the contract.

The proof assumes the `@requires` rules: Unicode code points, an indentation of at least 1, and fewer than 2^32
written characters.

## 3. Speed

AMD Ryzen 7 7735U, Python 3.13.5, one run of `projects/yaml_verified/compare_speed.py`. Lower is better.

| Python `str` in, `str` out | PyYAML | Rust | Lean |
|---|---|---|---|
| short text (27 characters) | 9.0 µs | **3.1 µs** | 12.7 µs |
| prose (10,000) | 3,117 µs | **53 µs** (59x faster) | 2,959 µs |
| accented text (10,000) | 5,544 µs | **104 µs** (54x) | 4,548 µs |
| prose, 30 levels deep (10,000) | 3,319 µs | **80 µs** (41x) | 5,231 µs |

**The Lean code is not the slow part; moving data between Python and Lean is.** For the 10,000 characters of prose:

| Step | Time |
|---|---|
| The verified Lean function itself, timed in a compiled Lean program | 113 µs |
| The whole call from Python, including conversion | about 2,600 µs |
| For comparison: the whole call to the Rust library | 38 µs |

The Rust library reads the NumPy array in place. The Lean library packs every number into bytes and unpacks it
again on the other side.

**Whole documents gain much less,** because PyYAML spends most of its time elsewhere:

| Whole document | PyYAML | PyYAML with the Rust writer | `yaml.CSafeDumper` |
|---|---|---|---|
| 500 records with short texts | 66 ms | 64 ms | **10 ms** |
| 50 records with long texts | 103 ms | 61 ms | **2.3 ms** |

So speed is not a reason to use this writer. If the C dumper is available, it is faster and does not have the bug.

## 4. Proof effort

Same contract, same algorithm, same proof idea. Lines are without comments and blank lines.

| | Rust | Lean |
|---|---|---|
| Implementation | 108 lines | 78 lines |
| Proof | 453 lines | **202 lines** |
| Theorems | 24 | 18 |
| Largest theorem (the main loop) | 158 lines | 46 lines |
| Arithmetic steps (`omega`, `scalar_tac`) | 77 | 23 |
| Time to check `Proof.lean` | about 17 s | **about 1.4 s** |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` | the same |

**Where the extra Rust lines come from:** every addition and every `push` needs a proof that it does not overflow,
so the main loop also tracks bounds on the length and the column. The Rust code also reaches Lean as a chain of
single steps that the proof has to follow. In Lean, numbers have no size limit, and the function is used as written.

**Read the comparison with care:** the Lean proof was written second and reuses the idea found for the Rust proof,
so its shorter development time says little. The line counts are a fairer measure. It is also only one example.

## 5. Which one to choose

- **Rust** when the function is called from Python and speed matters. Expect about twice the proof.
- **Lean** when the proof effort matters most, or when little data crosses between Python and Lean.

## 6. A small dumper for whole documents

[`projects/yaml_dump_verified/`](../projects/yaml_dump_verified) (`--spec python --impl lean --spec-mode direct`)
goes from one string to nested data: None, booleans, whole numbers, text, lists and dictionaries with text keys. It
writes everything on one line, such as `{"name": "Ada", "tags": ["x", "y"]}`.

```python
@requires(lambda value: loadable(value))
@ensures(lambda value, res: read_document(res) == value)
def dump(value: Value) -> list[int]: ...
```

**Why the contract reads the result back:** a naive dumper as the specification would be much shorter. But the proof
would then only say that two dumpers agree, and a mistake in the naive one would become part of the contract.

**The reader works in two steps:** `split` cuts the text into pieces, such as `{` `"a"` `:` `[` `1` `]` `}`. `add_part`
then builds the data: a closing bracket turns everything from its opening bracket on into one value.

| Claim | Covered by |
|---|---|
| Whatever `dump` writes, `read_document` reads back as the same data | **Proof** (69 lines of Lean, 477 lines of proof) |
| Whatever `read_document` accepts, PyYAML's loaders read the same way | Tests: every small document, every character and escape, and random damage |
| `small_yaml.py`, which converts Python data and offers `safe_dump(data)` | Random tests against PyYAML's loaders |

**The reader needs the most care, because the proof cannot find a mistake in it.** An early draft accepted a key that
continues on the next line, which PyYAML refuses to load. Only tests on damaged documents showed this. To check the
tests themselves, we planted six mistakes in the reader; the final tests catch all six.

**Limits:**
- Not a drop-in for `yaml.safe_dump`: no decimals, dates or indented layout.
- Keys have at most 100 characters, because PyYAML refuses to load very long ones.
- Python refuses to read numbers of more than 4,300 digits, although `dump` writes them.
- PyYAML's C loader rejects lone surrogates, which are not valid Unicode text.
- If a hand-made `Entries` value repeats a key, PyYAML keeps only the last one. A Python dictionary cannot do that.

## 7. Run it

```bash
uv run verleank ffi projects/yaml_verified && uv run verleank ffi projects/yaml_verified_lean
uv run --with numpy --with pyyaml python projects/yaml_verified/verified_yaml.py    # the bug and the fix
uv run --with numpy --with pyyaml python projects/yaml_verified/compare_speed.py    # section 3
uv run verleank audit projects/yaml_verified && uv run verleank audit projects/yaml_verified_lean

uv run verleank ffi projects/yaml_dump_verified
uv run python projects/yaml_dump_verified/small_yaml.py                             # section 6
uv run --with pyyaml python -m pytest projects/yaml_dump_verified/pbt               # tests against PyYAML
uv run verleank audit projects/yaml_dump_verified
```

```python
import yaml
from verified_yaml import VerifiedSafeDumper

yaml.dump(data, Dumper=VerifiedSafeDumper)
```
