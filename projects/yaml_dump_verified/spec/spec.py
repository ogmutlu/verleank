"""Specification of a small YAML dumper: loading what it writes gives back the same data.

The data is what JSON has, without decimals: None, booleans, whole numbers, text, lists and dictionaries.
Text is a list of Unicode code points (`[ord(c) for c in s]`).

`read_document` defines how a YAML loader reads a document that is written on one line. It works in two steps:

1. `split` cuts the text into pieces: `{"a": [1, 2]}` becomes `{` `"a"` `:` `[` `1` `,` `2` `]` `}`.
2. `add_part` builds the data: a closing bracket turns everything from its opening bracket on into one value.

It is stricter than real loaders and rejects whatever the dumper does not need. So whatever it accepts, PyYAML
reads the same way (tested in `pbt/test_domain_pbt.py`).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TypeAlias

from hypothesis import strategies as st
from pyspec import ensures, get_or, requires, slice_list, spec, strategy, target

# ---------------------------------------------------------------------------
# 1. The data
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Null:
    """None"""


@dataclass(frozen=True)
class Flag:
    value: bool


@dataclass(frozen=True)
class Number:
    value: int


@dataclass(frozen=True)
class Text:
    text: list[int]


@dataclass(frozen=True)
class Items:
    items: list[Value]


@dataclass(frozen=True)
class Entries:
    """A dictionary: `keys[i]` belongs to `values[i]`."""

    keys: list[list[int]]
    values: list[Value]


Value: TypeAlias = Null | Flag | Number | Text | Items | Entries

# ---------------------------------------------------------------------------
# 2. Strings in double quotes, one character at a time
# ---------------------------------------------------------------------------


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
class Finished:
    """The closing quote has been read."""

    text: list[int]


@dataclass(frozen=True)
class Invalid:
    """Not a string this reader accepts."""


Reader: TypeAlias = Inside | AfterBackslash | HexCode | Finished | Invalid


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
    """Read one more character of a string."""
    match reader:
        case Inside(text):
            return read_inside(text, ch)
        case AfterBackslash(text):
            return read_escape(text, ch)
        case HexCode(text, code, missing):
            return read_hex(text, code, missing, ch)
        case Finished(_):
            return Invalid()
        case Invalid():
            return Invalid()


# ---------------------------------------------------------------------------
# 3. Step 1: split the text into pieces
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Mark:
    """A bracket, comma or colon. Any other single character ends up here too, and is rejected in step 2."""

    ch: int


@dataclass(frozen=True)
class Word:
    """`null`, `true`, `false` or a number."""

    word: list[int]


@dataclass(frozen=True)
class Quoted:
    """A string in double quotes, or the part of it read so far."""

    reader: Reader


Piece: TypeAlias = Mark | Word | Quoted


@spec
def is_word_char(ch: int) -> bool:
    """A minus sign, a digit or a small letter."""
    return ch == 0x2D or 0x30 <= ch <= 0x39 or 0x61 <= ch <= 0x7A


@spec
def new_piece(ch: int) -> Piece:
    if ch == 0x22:
        return Quoted(Inside([]))
    if is_word_char(ch):
        return Word([ch])
    return Mark(ch)


@spec
def is_finished(reader: Reader) -> bool:
    match reader:
        case Finished(_):
            return True
        case _:
            return False


@spec
def add_char(pieces: list[Piece], ch: int) -> list[Piece]:
    """`ch` continues the last piece or starts a new one. Spaces after a comma or colon are skipped."""
    before = slice_list(pieces, 0, len(pieces) - 1)
    last = get_or(pieces, len(pieces) - 1, Mark(0))
    match last:
        case Quoted(reader):
            if not is_finished(reader):
                return before + [Quoted(read_char(reader, ch))]
        case Word(word):
            if is_word_char(ch):
                return before + [Word(word + [ch])]
        case Mark(mark):
            if ch == 0x20 and (mark == 0x2C or mark == 0x3A):
                return pieces
    return pieces + [new_piece(ch)]


@spec
def split(yaml: list[int]) -> list[Piece]:
    pieces: list[Piece] = []
    for ch in yaml:
        pieces = add_char(pieces, ch)
    return pieces


# ---------------------------------------------------------------------------
# 4. Step 2: build the data from the pieces
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Sign:
    ch: int


@dataclass(frozen=True)
class Data:
    value: Value


Part: TypeAlias = Sign | Data


@spec
def read_digits(digits: list[int]) -> int | None:
    """A whole number without extra zeros in front (YAML reads `010` as 8)."""
    if len(digits) == 0 or not all(0x30 <= ch <= 0x39 for ch in digits):
        return None
    if len(digits) > 1 and get_or(digits, 0, 0) == 0x30:
        return None
    value = 0
    for ch in digits:
        value = value * 10 + (ch - 0x30)
    return value


@spec
def read_word(word: list[int]) -> Value | None:
    if word == [0x6E, 0x75, 0x6C, 0x6C]:
        return Null()
    if word == [0x74, 0x72, 0x75, 0x65]:
        return Flag(True)
    if word == [0x66, 0x61, 0x6C, 0x73, 0x65]:
        return Flag(False)
    negative = get_or(word, 0, 0) == 0x2D
    number = read_digits(slice_list(word, 1, len(word)) if negative else word)
    if number is None:
        return None
    return Number(-number if negative else number)


@spec
def read_piece(piece: Piece) -> Part:
    """Words and strings are data. `Sign(0)` stands for a mistake, which no later step accepts."""
    match piece:
        case Mark(ch):
            return Sign(ch)
        case Word(word):
            value = read_word(word)
            if value is None:
                return Sign(0)
            return Data(value)
        case Quoted(reader):
            match reader:
                case Finished(text):
                    return Data(Text(text))
                case _:
                    return Sign(0)


@spec
def make_list(parts: list[Part]) -> Value | None:
    """`a, b, c`: a value and a comma take turns."""
    items: list[Value] = []
    turn = 0
    ok = True
    for part in parts:
        match part:
            case Data(value):
                items = items + [value]
                ok = ok and turn == 0
            case Sign(ch):
                ok = ok and turn == 1 and ch == 0x2C
        turn = 1 - turn
    return Items(items) if ok and (turn == 1 or len(parts) == 0) else None


@spec
def is_text(value: Value) -> bool:
    match value:
        case Text(_):
            return True
        case _:
            return False


@spec
def text_of(value: Value) -> list[int]:
    match value:
        case Text(text):
            return text
        case _:
            return []


@spec
def make_dict(parts: list[Part]) -> Value | None:
    """`"k": a, "m": b`: a key, a colon, a value and a comma take turns."""
    keys: list[list[int]] = []
    values: list[Value] = []
    turn = 0
    ok = True
    for part in parts:
        match part:
            case Data(value):
                if turn == 0:
                    keys = keys + [text_of(value)]
                    ok = ok and is_text(value)
                else:
                    values = values + [value]
                    ok = ok and turn == 2
            case Sign(ch):
                ok = ok and (turn == 1 and ch == 0x3A or turn == 3 and ch == 0x2C)
        turn = 0 if turn == 3 else turn + 1
    return Entries(keys, values) if ok and (turn == 3 or len(parts) == 0) else None


@spec
def last_open(parts: list[Part]) -> int:
    """Where the last opening bracket is, or -1."""
    found = -1
    for i in range(len(parts)):
        part = get_or(parts, i, Sign(0))
        if part == Sign(0x5B) or part == Sign(0x7B):
            found = i
    return found


@spec
def add_part(parts: list[Part], part: Part) -> list[Part]:
    """A closing bracket turns everything from its opening bracket on into one piece of data."""
    start = last_open(parts)
    opening = get_or(parts, start, Sign(0))
    inner = slice_list(parts, start + 1, len(parts))
    value: Value | None = None
    if opening == Sign(0x5B) and part == Sign(0x5D):
        value = make_list(inner)
    if opening == Sign(0x7B) and part == Sign(0x7D):
        value = make_dict(inner)
    if value is None:
        return parts + [part]
    return slice_list(parts, 0, start) + [Data(value)]


@spec
def read_document(yaml: list[int]) -> Value | None:
    """The data a YAML loader gets from `yaml`, or None if this reader does not accept it."""
    parts: list[Part] = []
    for piece in split(yaml):
        parts = add_part(parts, read_piece(piece))
    match get_or(parts, 0, Sign(0)):
        case Data(value):
            return value if len(parts) == 1 else None
        case Sign(_):
            return None


# ---------------------------------------------------------------------------
# 5. The contract
# ---------------------------------------------------------------------------


@spec
def is_text_list(text: list[int]) -> bool:
    """Every number is a Unicode code point."""
    return all(0 <= c <= 0x10FFFF for c in text)


@spec
def loadable(value: Value) -> bool:
    """Text is real text, and every key has a value and at most 100 characters.

    PyYAML refuses to load a key that takes more than 1024 characters in the file, and one character can take 10.
    """
    match value:
        case Text(text):
            return is_text_list(text)
        case Items(items):
            return all(loadable(item) for item in items)
        case Entries(keys, values):
            keys_ok = all(is_text_list(key) and len(key) <= 100 for key in keys)
            return len(keys) == len(values) and keys_ok and all(loadable(item) for item in values)
        case _:
            return True


@target
@requires(lambda value: loadable(value))
@ensures(lambda value, res: read_document(res) == value)
@strategy(
    value=st.recursive(
        st.one_of(
            st.just(Null()),
            st.builds(Flag, st.booleans()),
            st.builds(Number, st.integers()),
            st.builds(Text, st.lists(st.integers(min_value=0, max_value=0x10FFFF), max_size=6)),
            st.builds(Text, st.lists(st.sampled_from([0x20, 0x22, 0x2C, 0x3A, 0x5B, 0x5C, 0x5D, 0x7D]), max_size=6)),
        ),
        lambda inner: st.one_of(
            st.builds(Items, st.lists(inner, max_size=4)),
            st.lists(st.tuples(st.lists(st.integers(min_value=0, max_value=0x10FFFF), max_size=4), inner), max_size=4).map(
                lambda pairs: Entries([key for key, _ in pairs], [value for _, value in pairs])
            ),
        ),
        max_leaves=12,
    )
)
def dump(value: Value) -> list[int]:
    """Write `value` as one line of YAML, such as `{"name": "Ada", "tags": ["x", "y"]}`."""
    ...
