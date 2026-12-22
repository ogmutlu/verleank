"""The real PyYAML writer, for `verleank hunt`, `verleank bench` and `test_domain_pbt.py`.

Text is a list of Unicode code points, as in `spec/spec.py`.
"""

from __future__ import annotations

import io

from yaml.emitter import Emitter


def pyyaml_write_quoted(text: str, column: int, indent: int, width: int, allow_unicode: bool) -> str:
    """PyYAML's `Emitter.write_double_quoted`, started at `column` with nothing left to separate."""
    stream = io.StringIO()
    emitter = Emitter(stream, allow_unicode=allow_unicode)
    emitter.column = column
    emitter.indent = indent
    emitter.best_width = width
    emitter.whitespace = True
    emitter.write_double_quoted(text)
    return stream.getvalue()


def sut_write_quoted(text: list[int], column: int, indent: int, width: int, allow_unicode: bool) -> list[int]:
    written = pyyaml_write_quoted("".join(map(chr, text)), column, indent, width, allow_unicode)
    return [ord(c) for c in written]
