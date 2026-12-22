"""A small verified YAML dumper: `safe_dump(data)` writes one line, such as `{"name": "Ada", "tags": ["x", "y"]}`.

It accepts None, bool, int, str, lists, tuples and dictionaries with text keys. The proof covers `dump` in
`lean/Impl.lean`. This file, which converts Python data to the types of `spec/spec.py`, is tested but not proved.

After `verleank ffi projects/yaml_dump_verified`, run:
  uv run python projects/yaml_dump_verified/small_yaml.py
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "dist"))

import yaml_dump_verified_ffi as verified

MAX_KEY_LENGTH = 100  # from the contract: YAML loaders refuse very long keys


def to_value(data: object) -> verified.Value:
    match data:
        case None:
            return verified.Null()
        case bool():
            return verified.Flag(data)
        case int():
            return verified.Number(data)
        case str():
            return verified.Text([ord(c) for c in data])
        case list() | tuple():
            return verified.Items([to_value(item) for item in data])
        case dict():
            for key in data:
                if not isinstance(key, str) or len(key) > MAX_KEY_LENGTH:
                    raise ValueError(f"keys must be text of at most {MAX_KEY_LENGTH} characters, not {key!r}")
            return verified.Entries([[ord(c) for c in key] for key in data], [to_value(v) for v in data.values()])
        case _:
            raise TypeError(f"cannot write {type(data).__name__}")


def safe_dump(data: object) -> str:
    return "".join(map(chr, verified.dump(to_value(data)))) + "\n"


if __name__ == "__main__":
    print(safe_dump({"name": "Ada", "note": 'Hello\tworld, she said "hi"', "tags": ["x", 3, None, True, []]}), end="")
