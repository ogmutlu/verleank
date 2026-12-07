"""Python binding for the compiled verleank IR lowering pass (pure binary ADT FFI, zero JSON)."""

from __future__ import annotations

from collections.abc import Callable
from functools import cache
from pathlib import Path

from pyspec.ast_lower import lower_data_decls
from pyspec.ffi_gen import (
    LEAN_DIR,
    BuiltFFILibrary,
    FFIFuncSpec,
    FFIModuleSpec,
    build_shared_library,
    ffi_adts_from_py_data,
)
from pyspec.transpiler_core import LeanModule, PyModule

TRANSPILER_CORE_PY = Path(__file__).resolve().parent / "transpiler_core.py"


@cache
def transpiler_ffi_spec() -> FFIModuleSpec:
    """Build the binary ADT `FFIModuleSpec` for `FFI.Transpiler` (`PyModule -> LeanModule`)."""
    data_decls = lower_data_decls(TRANSPILER_CORE_PY.read_text(encoding="utf-8"))
    adts = ffi_adts_from_py_data(data_decls, lean_namespace="TranspilerCore")
    return FFIModuleSpec(
        module_name="verleank_transpiler",
        lean_module="FFI.Transpiler",
        lean_imports=("TranspilerCore",),
        funcs=(
            FFIFuncSpec(
                py_name="transpile_module",
                lean_fn="TranspilerCore.transpile_module_spec",
                params=(("source", "PyModule"),),
                ret_type="LeanModule",
                c_export_name="verleank_transpile_module",
                doc="Lower a `PyModule` directly into a `LeanModule` over binary ADT FFI.",
            ),
        ),
        adts=adts,
        py_types_module="pyspec.transpiler_core",
    )


class NativeTranspilerError(ValueError):
    """The native backend rejected its input or returned invalid Lean IR."""


class NativeTranspiler:
    """A loaded shared library implementing `PyModule -> LeanModule` over binary ADT FFI."""

    def __init__(self, library: BuiltFFILibrary) -> None:
        self.library = library
        self._transpile_module: Callable[[PyModule], LeanModule] = (
            library.load_module().transpile_module
        )

    def transpile_module(self, source: PyModule) -> LeanModule:
        try:
            result = self._transpile_module(source)
        except (TypeError, ValueError, RuntimeError) as error:
            raise NativeTranspilerError(str(error)) from error
        if not isinstance(result, LeanModule):
            raise NativeTranspilerError(f"Expected LeanModule, got {type(result).__name__}")
        return result


def build_native_transpiler(out_dir: Path, *, lean_project_dir: Path = LEAN_DIR) -> NativeTranspiler:
    """Build and load the verleank shared library in `out_dir`."""
    library = build_shared_library(
        transpiler_ffi_spec(), out_dir.resolve(), lean_project_dir=lean_project_dir.resolve()
    )
    return NativeTranspiler(library)
