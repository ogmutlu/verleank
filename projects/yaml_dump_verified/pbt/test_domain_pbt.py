"""Tests against the real PyYAML: what the proof cannot cover.

The proof says that `read_document` gets the data back from whatever `dump` writes. These tests check that
`read_document` describes PyYAML's loaders, and that `small_yaml.py` converts Python data correctly.
"""

from __future__ import annotations

import importlib.util
import itertools
import os
import sys
from pathlib import Path
from types import ModuleType

import pytest

yaml = pytest.importorskip("yaml")

from hypothesis import example, given, settings
from hypothesis import strategies as st

PROJECT_DIR = Path(__file__).resolve().parent.parent
WRAPPER = PROJECT_DIR / "dist" / f"{PROJECT_DIR.name}_ffi.py"


def _load(path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"_{PROJECT_DIR.name}_{path.stem}", path)
    assert spec is not None and spec.loader is not None, f"Cannot import {path}"
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


SPEC = _load(PROJECT_DIR / "spec" / "spec.py")

SPECIAL = ' \t\n"\\,:[]{}#&*!|>%@`-?<=~0n\x85\u2028\ufeff\U0001f600'
TEXT = st.text(st.one_of(st.sampled_from(SPECIAL), st.characters()), max_size=8)
WORDS = st.sampled_from(["", "null", "true", "no", "010", "1e3", "<<", "=", "2026-12-22", " x ", "\\N", "---", "k" * 100])
DATA = st.recursive(
    st.one_of(st.none(), st.booleans(), st.integers(), TEXT, WORDS),
    lambda inner: st.one_of(st.lists(inner, max_size=4), st.dictionaries(st.one_of(TEXT, WORDS), inner, max_size=4)),
    max_leaves=15,
)
DAMAGE = st.sampled_from([*'[]{},:" 0-1nt\\#\n\t', "\\\n ", "  ", ", ", ": "])


def _as_python(value: object) -> object:
    match value:
        case SPEC.Null():
            return None
        case SPEC.Flag(x) | SPEC.Number(x):
            return x
        case SPEC.Text(text):
            return "".join(map(chr, text))
        case SPEC.Items(items):
            return [_as_python(item) for item in items]
        case SPEC.Entries(keys, values):
            return {"".join(map(chr, k)): _as_python(v) for k, v in zip(keys, values, strict=True)}
    raise AssertionError(value)


def _pyyaml_reads(written: str, expected: object) -> bool:
    """Whether PyYAML's loaders read `expected`. `repr` tells True from 1.

    The C loader rejects lone surrogates, which are not valid Unicode text.
    """
    loaders = [yaml.SafeLoader]
    if yaml.__with_libyaml__ and not any("\ud800" <= c <= "\udfff" for c in _text_in(expected)):
        loaders.append(yaml.CSafeLoader)
    return all(repr(yaml.load(written, loader)) == repr(expected) for loader in loaders)


def _text_in(data: object) -> str:
    match data:
        case str():
            return data
        case list():
            return "".join(map(_text_in, data))
        case dict():
            return "".join(k + _text_in(v) for k, v in data.items())
    return ""


@pytest.fixture(scope="module")
def small_yaml() -> ModuleType:
    if not WRAPPER.exists() or os.environ.get("VERLEANK_TEST_FFI", "1") == "0":
        pytest.skip("run `verleank ffi` first")
    return _load(PROJECT_DIR / "small_yaml.py")


@settings(max_examples=1000, deadline=None)
@given(data=DATA)
def test_ffi_pyyaml_loads_the_same_data(small_yaml: ModuleType, data: object) -> None:
    assert _pyyaml_reads(small_yaml.safe_dump(data), data)


@settings(max_examples=1000, deadline=None)
@example(data={"k": 0}, edits=[(3, 0, "\\\n ")])  # a key that continues on the next line
@example(data={"k": 0}, edits=[(4, 0, " " * 1100)])  # too far between a key and its colon
@example(data={"k": 0}, edits=[(5, 0, " " * 1100)])
@given(data=DATA, edits=st.lists(st.tuples(st.integers(0, 300), st.integers(0, 2), DAMAGE), min_size=1, max_size=2))
def test_ffi_whatever_the_spec_reads_pyyaml_reads_the_same(
    small_yaml: ModuleType, data: object, edits: list[tuple[int, int, str]]
) -> None:
    """Also on damaged documents, so that `read_document` is not more generous than PyYAML."""
    written = small_yaml.safe_dump(data).removesuffix("\n")
    for position, removed, added in edits:
        at = position % (len(written) + 1)
        written = written[:at] + added + written[at + removed :]
    value = SPEC.read_document([ord(c) for c in written])
    if value is not None and SPEC.loadable(value):
        assert _pyyaml_reads(written, _as_python(value)), written


def test_every_character_and_escape_the_spec_reads_pyyaml_reads_the_same() -> None:
    accepted = 0
    for point in [*range(0x3000), *range(0xD7F0, 0xE010), *range(0xFE00, 0x10010), 0x10FFFF]:
        for before in ["", "\\", "\\x4", "\\u004"]:
            written = f'"{before}{chr(point)}"'
            value = SPEC.read_document([ord(c) for c in written])
            if value is not None:
                accepted += 1
                assert _pyyaml_reads(written, _as_python(value)), ascii(written)
    assert accepted > 10000


def test_every_small_document_the_spec_reads_pyyaml_reads_the_same() -> None:
    """All documents of up to 3 of these pieces, and of up to 4 between brackets."""
    pieces = ["[", "]", "{", "}", ",", ":", ", ", ": ", '"a"', "1", "-", "010", "null", " ", "\n"]
    accepted = 0
    for before, after, most in [("", "", 3), ("[", "]", 4), ("{", "}", 4)]:
        for size in range(most + 1):
            for middle in itertools.product(pieces, repeat=size):
                written = before + "".join(middle) + after
                value = SPEC.read_document([ord(c) for c in written])
                if value is not None:
                    accepted += 1
                    assert _pyyaml_reads(written, _as_python(value)), written
    assert accepted > 100


def test_ffi_nested_data_and_refused_data(small_yaml: ModuleType) -> None:
    deep: object = "x"
    for _ in range(100):
        deep = [{"k": deep}]
    assert yaml.safe_load(small_yaml.safe_dump(deep)) == deep
    for bad in ({1: 2}, {"k" * 101: 0}):
        with pytest.raises(ValueError):
            small_yaml.safe_dump(bad)
    with pytest.raises(TypeError):
        small_yaml.safe_dump(1.5)
