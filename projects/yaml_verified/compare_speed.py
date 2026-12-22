"""Speed of three double-quoted string writers: PyYAML, `--impl rust` and `--impl lean`.

Build both libraries first (`verleank ffi projects/yaml_verified` and `projects/yaml_verified_lean`), then:
  uv run --with numpy --with pyyaml python projects/yaml_verified/compare_speed.py

In the first table every writer takes and returns a Python `str`, so converting the text counts. The second
table shows only the call into each library; for Lean that still includes encoding the numbers for the call.
The third table dumps whole documents, where writing double-quoted strings is only part of the work.
"""

from __future__ import annotations

import random
import sys
import time
from collections.abc import Callable
from pathlib import Path

import numpy as np
import yaml
from yaml.emitter import Emitter

PROJECT_DIR = Path(__file__).resolve().parent
sys.path[:0] = [str(PROJECT_DIR), str(PROJECT_DIR / "pbt"), str(PROJECT_DIR.parent / "yaml_verified_lean" / "dist")]

import yaml_verified_lean_ffi as lean
from sut import pyyaml_write_quoted
from verified_yaml import VerifiedSafeDumper
from verified_yaml import verified as rust
from verified_yaml import write_quoted as rust_write_quoted

Args = tuple[str, int, int, int, bool]


def lean_write_quoted(text: str, column: int, indent: int, width: int, allow_unicode: bool) -> str:
    return "".join(map(chr, lean.write_quoted(list(map(ord, text)), column, indent, width, allow_unicode)))


class Chunks(list[str]):
    """The cheapest stream PyYAML can write to."""

    write = list.append


def pyyaml_writer(column: int, indent: int, width: int, allow_unicode: bool) -> Callable[[str], str]:
    """PyYAML's writer with the emitter already set up, so that only the writing is timed."""
    chunks = Chunks()
    emitter = Emitter(chunks, allow_unicode=allow_unicode)
    emitter.indent = indent
    emitter.best_width = width

    def write(text: str) -> str:
        chunks.clear()
        emitter.column = column
        emitter.whitespace = True
        emitter.indention = False
        emitter.write_double_quoted(text)
        return "".join(chunks)

    return write


PROSE = 'She said "hello" and left.\tThe quick brown fox jumps over the lazy dog, again and again.\n'
CASES: dict[str, Args] = {
    "short (27 chars)": ('Hello\tworld, she said "hi"!', 6, 2, 80, False),
    "prose (10,000)": ((PROSE * 120)[:10_000], 6, 2, 80, False),
    "accents (10,000)": (("Größe naïve café Ελλάδα " * 420)[:10_000], 6, 2, 80, False),
    "prose, 30 levels deep (10,000)": ((PROSE * 120)[:10_000], 66, 60, 80, False),
}


def best(run: Callable[[], object], budget_s: float = 1.0) -> float:
    """Fastest average over batches of at least 5 ms, in microseconds."""
    n = 1
    while True:
        start = time.perf_counter()
        for _ in range(n):
            run()
        elapsed = time.perf_counter() - start
        if elapsed >= 0.005:
            break
        n *= 2
    fastest = elapsed / n
    end = time.perf_counter() + budget_s
    while time.perf_counter() < end:
        start = time.perf_counter()
        for _ in range(n):
            run()
        fastest = min(fastest, (time.perf_counter() - start) / n)
    return fastest * 1e6


def check_same_output(count: int = 20_000) -> int:
    """Rust and Lean must agree everywhere, also where PyYAML is wrong. Returns how often it was."""
    rng = random.Random(0)
    wrong = 0
    for _ in range(count):
        text = "".join(rng.choices(' \t\n"\\ab-é\x85\u2028\ufeff😀', k=rng.randrange(25)))
        args = (text, rng.randrange(60), rng.randrange(1, 40), rng.randrange(60), rng.random() < 0.5)
        written = rust_write_quoted(*args)
        assert lean_write_quoted(*args) == written, args
        wrong += pyyaml_write_quoted(*args) != written
    return wrong


def main() -> None:
    wrong = check_same_output()
    print(f"Rust and Lean wrote the same for 20,000 random texts; PyYAML differed on {wrong} (its bug).\n")

    print(f"{'str -> str, microseconds':<32}{'PyYAML':>10}{'Rust':>10}{'Lean':>10}")
    for name, args in CASES.items():
        text, *rest = args
        pyyaml = pyyaml_writer(*args[1:])
        assert pyyaml(text) == rust_write_quoted(*args) == lean_write_quoted(*args)
        times = [
            best(lambda: pyyaml(text)),
            best(lambda: rust_write_quoted(*args)),
            best(lambda: lean_write_quoted(*args)),
        ]
        ratio = f"   Rust {times[0] / times[1]:.1f}x, Lean {times[0] / times[2]:.1f}x PyYAML's speed"
        print(f"{name:<32}" + "".join(f"{t:>10.1f}" for t in times) + ratio)

    print(f"\n{'library call, microseconds':<32}{'Rust':>10}{'Lean':>10}")
    for name, (text, *rest) in CASES.items():
        points = np.array([ord(c) for c in text], dtype=np.uint32)
        numbers = points.tolist()
        times = [best(lambda: rust.write_quoted(points, *rest)), best(lambda: lean.write_quoted(numbers, *rest))]
        print(f"{name:<32}" + "".join(f"{t:>10.1f}" for t in times))

    print(f"\n{'whole document, milliseconds':<32}{'PyYAML':>10}{'Rust':>10}{'C dumper':>10}")
    documents = {
        "500 records with short texts": [
            {"id": i, "name": f"user {i}", "note": f"Hello\tworld, she said \"hi\" to {i}"} for i in range(500)
        ],
        "50 records with long texts": [{"id": i, "body": (PROSE * 30) + str(i)} for i in range(50)],
    }
    for name, data in documents.items():
        dumpers = (yaml.SafeDumper, VerifiedSafeDumper, yaml.CSafeDumper)
        times = [best(lambda: yaml.dump(data, Dumper=dumper), 2.0) / 1000 for dumper in dumpers]
        print(f"{name:<32}" + "".join(f"{t:>10.1f}" for t in times))


if __name__ == "__main__":
    main()
