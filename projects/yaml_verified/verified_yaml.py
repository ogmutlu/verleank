"""PyYAML with the verified string writer: `yaml.dump(data, Dumper=VerifiedSafeDumper)`.

Only `write_double_quoted` is replaced; the rest is PyYAML. The proof covers `write_quoted` in
`rust/src/lib.rs`. This file, which converts between `str` and code points, is tested but not proved.

Run it to see the PyYAML bug and the fix (after `verleank ffi projects/yaml_verified`):
  uv run --with numpy --with pyyaml python projects/yaml_verified/verified_yaml.py
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent / "dist"))

import yaml_verified_ffi as verified

# The contract asks for a width below 2^32. No line gets this long, so it also means "never break lines".
NO_LIMIT = (1 << 32) - 1


def write_quoted(text: str, column: int, indent: int, width: int, allow_unicode: bool) -> str:
    """The verified writer for `str`."""
    points = np.frombuffer(text.encode("utf-32-le", "surrogatepass"), dtype=np.uint32)
    written = verified.write_quoted(points, column, indent, width, allow_unicode)
    return written.tobytes().decode("utf-32-le", "surrogatepass")


class VerifiedSafeDumper(yaml.SafeDumper):
    """`yaml.SafeDumper` that never changes a double-quoted string."""

    def write_double_quoted(self, text: str, split: bool = True) -> None:
        separator = "" if self.whitespace else " "
        self.column += len(separator)
        data = write_quoted(
            text,
            self.column,
            self.indent or 1,
            int(min(self.best_width, NO_LIMIT)) if split else NO_LIMIT,
            bool(self.allow_unicode),
        )
        lines = data.split("\n")
        self.column = len(lines[-1]) + (self.column if len(lines) == 1 else 0)
        self.line += len(lines) - 1
        self.whitespace = False
        self.indention = False
        self.open_ended = False
        data = separator + self.best_line_break.join(lines)
        self.stream.write(data.encode(self.encoding) if self.encoding else data)


def main() -> None:
    text = "a\n  b\tc"
    data: object = text
    for _ in range(40):
        data = {"k": data}

    def innermost(value: object) -> object:
        while isinstance(value, dict):
            value = value["k"]
        return value

    print("Text, 40 levels deep:  ", repr(text))
    print("PyYAML reads back:     ", repr(innermost(yaml.safe_load(yaml.safe_dump(data)))))
    print("Verified writer:       ", repr(innermost(yaml.safe_load(yaml.dump(data, Dumper=VerifiedSafeDumper)))))


if __name__ == "__main__":
    main()
