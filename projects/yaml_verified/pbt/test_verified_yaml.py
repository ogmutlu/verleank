"""Tests of `verified_yaml.VerifiedSafeDumper` against `yaml.SafeDumper` on whole documents."""

from __future__ import annotations

import os
import sys
from pathlib import Path

import pytest

yaml = pytest.importorskip("yaml")
pytest.importorskip("numpy")

from hypothesis import given, settings
from hypothesis import strategies as st

PROJECT_DIR = Path(__file__).resolve().parent.parent


@pytest.fixture(scope="module")
def dumper() -> type:
    built = (PROJECT_DIR / "dist" / "yaml_verified_ffi.py").exists()
    if not built or os.environ.get("VERLEANK_TEST_FFI", "1") == "0":
        pytest.skip("run `verleank ffi` first")
    sys.path.insert(0, str(PROJECT_DIR))
    from verified_yaml import VerifiedSafeDumper

    return VerifiedSafeDumper


# Without "\x85": PyYAML loses it in single-quoted strings (yaml/pyyaml#997), which this project does not replace.
TEXT = st.lists(st.sampled_from(["a", "bc", " ", "  ", "\t", "\n", '"', "\\", "é", "\x07", "😀", "---", "#"]), max_size=14)
DATA = st.recursive(
    TEXT.map("".join),
    lambda inner: st.lists(inner, max_size=3) | st.dictionaries(st.sampled_from(["k", "a b", "\t x"]), inner, max_size=3),
    max_leaves=8,
)


def _nest(data: object, depth: int) -> object:
    for _ in range(depth):
        data = {"k": data}
    return data


@settings(max_examples=1500, deadline=None)
@given(
    data=DATA,
    depth=st.sampled_from([0, 0, 1, 5, 12]),
    options=st.fixed_dictionaries(
        {},
        optional={
            "width": st.sampled_from([20, 40, 80.5, float("inf")]),
            "indent": st.sampled_from([2, 4, 8]),
            "allow_unicode": st.booleans(),
            "default_flow_style": st.booleans(),
            "default_style": st.just('"'),
            "line_break": st.sampled_from(["\n", "\r\n", "\r"]),
            "encoding": st.sampled_from(["utf-8", "utf-16-le"]),
        },
    ),
)
def test_ffi_documents_load_back_and_match_pyyaml(
    dumper: type, data: object, depth: int, options: dict[str, object]
) -> None:
    data = _nest(data, depth)
    verified = yaml.dump(data, Dumper=dumper, **options)
    pyyaml = yaml.dump(data, Dumper=yaml.SafeDumper, **options)
    assert yaml.safe_load(verified) == data
    assert (verified == pyyaml) == (yaml.safe_load(pyyaml) == data)
