"""Tests against the real PyYAML: what the proof cannot cover.

The proof says that `read_quoted` gets the text back from whatever `write_quoted` writes. These tests check
that `read_quoted` describes PyYAML's loader, and that the writer still breaks lines the way PyYAML does.
"""

from __future__ import annotations

import importlib.util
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
SUT = _load(PROJECT_DIR / "pbt" / "sut.py")


SPECIAL = [ord(c) for c in ' \t\n"\\ab-.#:\x85\xa0\xe9\u2028\ufeff\ufffd\U0001f600'] + [0x20] * 8
CHAR = st.one_of(st.sampled_from(SPECIAL), st.integers(min_value=0, max_value=0x10FFFF))
CALL = st.tuples(
    st.lists(CHAR, max_size=30),
    st.integers(min_value=0, max_value=100),
    st.integers(min_value=1, max_value=40),
    st.integers(min_value=0, max_value=80),
    st.booleans(),
)
# "a\n  b\tc" when the indentation is as wide as the line.
PYYAML_BUG = ([0x61, 0x0A, 0x20, 0x20, 0x62, 0x09, 0x63], 20, 20, 20, False)


def _pyyaml_reads(loader: type, written: list[int]) -> list[int] | None:
    try:
        text = yaml.load("".join(map(chr, written)), loader)
    except yaml.YAMLError:
        return None
    return [ord(c) for c in text]


@pytest.fixture(scope="module")
def verified() -> ModuleType:
    if not WRAPPER.exists() or os.environ.get("VERLEANK_TEST_FFI", "1") == "0":
        pytest.skip("run `verleank ffi` first")
    return _load(WRAPPER)


def test_pyyaml_breaks_the_contract() -> None:
    assert SPEC.read_quoted(SUT.sut_write_quoted(*PYYAML_BUG)) != PYYAML_BUG[0]


@settings(max_examples=1000, deadline=None)
@example(call=PYYAML_BUG)
@given(call=CALL)
def test_ffi_same_output_as_pyyaml_unless_pyyaml_is_wrong(verified: ModuleType, call: tuple) -> None:
    text = call[0]
    written = [int(c) for c in verified.write_quoted(*call)]
    pyyaml = SUT.sut_write_quoted(*call)
    assert SPEC.read_quoted(written) == text
    assert (written == pyyaml) == (SPEC.read_quoted(pyyaml) == text)


@settings(max_examples=1000, deadline=None)
@example(call=PYYAML_BUG)
@given(call=CALL)
def test_ffi_pyyaml_loaders_read_the_text_back(verified: ModuleType, call: tuple) -> None:
    text = call[0]
    written = [int(c) for c in verified.write_quoted(*call)]
    assert _pyyaml_reads(yaml.SafeLoader, written) == text
    # The C loader rejects lone surrogates, which are not valid Unicode text.
    if yaml.__with_libyaml__ and not any(0xD800 <= c <= 0xDFFF for c in text):
        assert _pyyaml_reads(yaml.CSafeLoader, written) == text


@settings(max_examples=2000, deadline=None)
@given(call=CALL, edits=st.lists(st.tuples(st.sampled_from("rid"), st.integers(0, 200), CHAR), max_size=3))
def test_whatever_the_spec_reads_pyyaml_reads_the_same(call: tuple, edits: list[tuple[str, int, int]]) -> None:
    """Also on damaged strings, so that every branch of `read_quoted` is compared."""
    written = SUT.sut_write_quoted(*call)
    for kind, position, ch in edits:
        k = position % (len(written) + 1)
        written[k : k + (kind != "i")] = [] if kind == "d" else [ch]
    text = SPEC.read_quoted(written)
    if text is not None:
        assert _pyyaml_reads(yaml.SafeLoader, written) == text
