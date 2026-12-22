"""Specification of a YAML double-quoted string writer that never changes the text.

The contract: whatever `write_quoted` writes, a YAML loader reads back as the same text.

PyYAML's own writer (`Emitter.write_double_quoted`) breaks this promise: when the indentation is at least
as wide as the line, it can write two backslashes in a row, which means a real backslash.

Text is a list of Unicode code points (`[ord(c) for c in s]`). `read_quoted` defines how a loader reads a
double-quoted string. It is stricter than real loaders: it rejects anything that `write_quoted` does not
need, such as a line break without a backslash. So whatever it accepts, PyYAML's loader reads the same way
(tested in `pbt/test_domain_pbt.py`).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TypeAlias

from hypothesis import strategies as st
from pyspec import ensures, requires, spec, strategy, target

# ---------------------------------------------------------------------------
# 1. How a YAML loader reads a double-quoted string, one character at a time
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BeforeQuote:
    """Nothing read yet: the opening quote comes next."""


@dataclass(frozen=True)
class Inside:
    """Between two characters of the string; `text` is what has been read so far."""

    text: list[int]


@dataclass(frozen=True)
class AfterBackslash:
    """Just after a backslash: the next character says what it means."""

    text: list[int]


@dataclass(frozen=True)
class HexCode:
    r"""Inside `\xNN`, `\uNNNN` or `\UNNNNNNNN`, with `missing` digits still to come."""

    text: list[int]
    code: int
    missing: int


@dataclass(frozen=True)
class NextLine:
    """After a backslash and a line break: indentation is skipped, but there must be some."""

    text: list[int]
    indented: bool


@dataclass(frozen=True)
class Finished:
    """The closing quote has been read."""

    text: list[int]


@dataclass(frozen=True)
class Invalid:
    """Not a double-quoted string this reader accepts."""


Reader: TypeAlias = BeforeQuote | Inside | AfterBackslash | HexCode | NextLine | Finished | Invalid


@spec
def is_printable(ch: int) -> bool:
    """Characters that may appear unescaped (no control characters, line breaks or byte order mark)."""
    if ch == 0x2028 or ch == 0x2029 or ch == 0xFEFF:
        return False
    return 0x20 <= ch <= 0x7E or 0xA0 <= ch <= 0xD7FF or 0xE000 <= ch <= 0xFFFD


@spec
def named_escape(ch: int) -> int | None:
    r"""The character that a backslash followed by `ch` stands for, such as a tab for `\t`."""
    match ch:
        case 0x30:  # \0
            return 0x00
        case 0x61:  # \a
            return 0x07
        case 0x62:  # \b
            return 0x08
        case 0x74:  # \t
            return 0x09
        case 0x6E:  # \n
            return 0x0A
        case 0x76:  # \v
            return 0x0B
        case 0x66:  # \f
            return 0x0C
        case 0x72:  # \r
            return 0x0D
        case 0x65:  # \e
            return 0x1B
        case 0x20:  # backslash, space
            return 0x20
        case 0x22:  # \"
            return 0x22
        case 0x5C:  # \\
            return 0x5C
        case 0x4E:  # \N
            return 0x85
        case 0x5F:  # \_
            return 0xA0
        case 0x4C:  # \L
            return 0x2028
        case 0x50:  # \P
            return 0x2029
        case _:
            return None


@spec
def hex_value(ch: int) -> int | None:
    """The value of a hexadecimal digit."""
    if 0x30 <= ch <= 0x39:
        return ch - 0x30
    if 0x41 <= ch <= 0x46:
        return ch - 0x41 + 10
    if 0x61 <= ch <= 0x66:
        return ch - 0x61 + 10
    return None


@spec
def read_inside(text: list[int], ch: int) -> Reader:
    """Read `ch` between two characters of the string."""
    if ch == 0x22:
        return Finished(text)
    if ch == 0x5C:
        return AfterBackslash(text)
    if is_printable(ch):
        return Inside(text + [ch])
    return Invalid()


@spec
def read_escape(text: list[int], ch: int) -> Reader:
    """Read `ch` just after a backslash."""
    if ch == 0x0A:
        return NextLine(text, False)
    if ch == 0x78:  # \xNN
        return HexCode(text, 0, 2)
    if ch == 0x75:  # \uNNNN
        return HexCode(text, 0, 4)
    if ch == 0x55:  # \UNNNNNNNN
        return HexCode(text, 0, 8)
    meaning = named_escape(ch)
    if meaning is None:
        return Invalid()
    return Inside(text + [meaning])


@spec
def read_hex(text: list[int], code: int, missing: int, ch: int) -> Reader:
    """Read `ch` as the next digit of a character code."""
    digit = hex_value(ch)
    if digit is None:
        return Invalid()
    value = code * 16 + digit
    if missing > 1:
        return HexCode(text, value, missing - 1)
    if value > 0x10FFFF:
        return Invalid()
    return Inside(text + [value])


@spec
def read_char(reader: Reader, ch: int) -> Reader:
    """Read one more character."""
    match reader:
        case BeforeQuote():
            if ch == 0x22:
                return Inside([])
            return Invalid()
        case Inside(text):
            return read_inside(text, ch)
        case AfterBackslash(text):
            return read_escape(text, ch)
        case HexCode(text, code, missing):
            return read_hex(text, code, missing, ch)
        case NextLine(text, indented):
            if ch == 0x20:
                return NextLine(text, True)
            if indented:
                return read_inside(text, ch)
            return Invalid()
        case Finished(_):
            return Invalid()
        case Invalid():
            return Invalid()


@spec
def read_quoted(yaml: list[int]) -> list[int] | None:
    """The text a YAML loader gets from a complete double-quoted string, or None if it is not one."""
    reader: Reader = BeforeQuote()
    for ch in yaml:
        reader = read_char(reader, ch)
    match reader:
        case Finished(text):
            return text
        case _:
            return None


# ---------------------------------------------------------------------------
# 2. The contract
# ---------------------------------------------------------------------------


@spec
def fits(text: list[int], column: int, indent: int) -> bool:
    """The written string has fewer than 2^32 characters, even if every character starts a new line."""
    return column + 2 + len(text) * (indent + 13) < 0x100000000


@target
@requires(lambda text, column, indent, width, allow_unicode: all(0 <= c <= 0x10FFFF for c in text))
@requires(lambda text, column, indent, width, allow_unicode: column >= 0 and indent >= 1)
@requires(lambda text, column, indent, width, allow_unicode: 0 <= width < 0x100000000)
@requires(lambda text, column, indent, width, allow_unicode: fits(text, column, indent))
@ensures(lambda text, column, indent, width, allow_unicode, res: read_quoted(res) == text)
@strategy(
    text=st.lists(
        st.one_of(
            st.sampled_from([0x20, 0x61, 0x09, 0x0A, 0x22, 0x5C, 0xE9, 0x85, 0x2028, 0xFEFF, 0x1F600]),
            st.just(0x20),
            st.integers(min_value=0, max_value=0x10FFFF),
        ),
        max_size=24,
    ),
    column=st.integers(min_value=0, max_value=100),
    indent=st.integers(min_value=1, max_value=100),
    width=st.integers(min_value=0, max_value=100),
)
def write_quoted(text: list[int], column: int, indent: int, width: int, allow_unicode: bool) -> list[int]:
    """Write `text` as a YAML double-quoted string.

    The opening quote goes at `column`. Lines longer than `width` are broken where possible, and each new
    line starts with `indent` spaces. Non-ASCII characters are escaped unless `allow_unicode` is true.
    """
    ...
