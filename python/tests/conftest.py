"""Shared fixtures for the transpiler backends in pyverean."""

import shutil
from collections.abc import Callable

import pytest

from pyspec.transpiler import TranspileBackend
from pyspec.transpiler_core import LeanModule, PyModule, transpile_module
from pyspec.transpiler_native import NativeTranspiler, build_native_transpiler


@pytest.fixture(scope="session")
def native_transpiler(tmp_path_factory: pytest.TempPathFactory) -> NativeTranspiler:
    if shutil.which("lake") is None or shutil.which("lean") is None:
        pytest.skip("Lean and Lake are required for native transpiler tests")
    if not any(shutil.which(name) for name in ("cc", "gcc", "clang")):
        pytest.skip("A C compiler is required for native transpiler tests")
    return build_native_transpiler(tmp_path_factory.mktemp("pyverean_transpiler"))


@pytest.fixture(params=["verified", "native"])
def transpiler_backend(request: pytest.FixtureRequest) -> TranspileBackend:
    if request.param == "native":
        backend: NativeTranspiler = request.getfixturevalue("native_transpiler")
        return backend
    return "verified"


@pytest.fixture
def lower_transpiler_module(transpiler_backend: TranspileBackend) -> Callable[[PyModule], LeanModule]:
    if isinstance(transpiler_backend, NativeTranspiler):
        return transpiler_backend.transpile_module
    return transpile_module
