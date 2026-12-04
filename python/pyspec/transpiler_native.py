"""Python binding for the compiled pyverean IR lowering pass."""

from __future__ import annotations

import json
from collections.abc import Callable
from dataclasses import fields, is_dataclass
from functools import cache
from pathlib import Path
from types import UnionType
from typing import TypeAlias, get_args, get_origin, get_type_hints

from pyspec.ffi_gen import LEAN_DIR, BuiltFFILibrary, FFIFuncSpec, FFIModuleSpec, build_shared_library
from pyspec.transpiler_core import LeanModule, PyModule

_TRANSPILER_FFI_SPEC = FFIModuleSpec(
    module_name="pyverean_transpiler",
    lean_module="FFI.Transpiler",
    lean_imports=("GeneratedSpecs.TranspilerCore",),
    uses_lean_library=True,
    funcs=(FFIFuncSpec(
        py_name="transpile_json",
        lean_fn="FFI.Transpiler.transpileJson",
        params=(("source", "str"),),
        ret_type="str",
        c_export_name="pyverean_transpile_json",
    ),),
)

_Json: TypeAlias = bool | int | str | list["_Json"] | dict[str, "_Json"]


class NativeTranspilerError(ValueError):
    """The native backend rejected its input or returned invalid Lean IR."""


@cache
def _field_types(cls: type[object]) -> dict[str, object]:
    if not is_dataclass(cls):
        raise NativeTranspilerError(f"Expected an IR dataclass, got {cls.__name__}")
    hints = get_type_hints(cls)
    return {field.name: hints[field.name] for field in fields(cls)}


def _encode(value: object, annotation: object) -> _Json:
    """Use Lean's derived JSON representation of records, sums, and products."""
    origin = get_origin(annotation)
    args = get_args(annotation)
    if type(value) is annotation and isinstance(value, (bool, int, str)):
        return value
    if origin is list and isinstance(value, list):
        return [_encode(item, args[0]) for item in value]
    if origin is tuple and isinstance(value, tuple) and len(value) == len(args):
        return [_encode(item, ty) for item, ty in zip(value, args, strict=True)]

    cls = type(value)
    if origin is UnionType and cls in args:
        payload = _encode(value, cls)
        return {cls.__name__: payload} if payload else cls.__name__
    if cls is annotation and is_dataclass(value):
        return {name: _encode(getattr(value, name), ty) for name, ty in _field_types(cls).items()}
    raise NativeTranspilerError(f"Expected {annotation}, got {cls.__name__}")


def _decode(value: object, annotation: object) -> object:
    origin = get_origin(annotation)
    args = get_args(annotation)
    if type(value) is annotation and isinstance(value, (bool, int, str)):
        return value
    if origin is list and isinstance(value, list):
        return [_decode(item, args[0]) for item in value]
    if origin is tuple and isinstance(value, list) and len(value) == len(args):
        return tuple(_decode(item, ty) for item, ty in zip(value, args, strict=True))
    if origin is UnionType:
        if isinstance(value, str):
            tag, payload = value, {}
        elif isinstance(value, dict) and len(value) == 1:
            tag, payload = next(iter(value.items()))
        else:
            raise NativeTranspilerError(f"Expected an IR constructor for {annotation}")
        for variant in args:
            if variant.__name__ == tag:
                return _decode(payload, variant)
        raise NativeTranspilerError(f"Unknown IR constructor {tag!r} for {annotation}")
    if isinstance(annotation, type) and is_dataclass(annotation) and isinstance(value, dict):
        field_types = _field_types(annotation)
        if value.keys() == field_types.keys():
            return annotation(**{name: _decode(value[name], ty) for name, ty in field_types.items()})
    raise NativeTranspilerError(f"Invalid native IR for {annotation}")


class NativeTranspiler:
    """A loaded shared library implementing `PyModule -> LeanModule`."""

    def __init__(self, library: BuiltFFILibrary) -> None:
        self.library = library
        self._transpile_json: Callable[[str], str] = library.load_module().transpile_json

    def transpile_module(self, source: PyModule) -> LeanModule:
        encoded = json.dumps(_encode(source, PyModule), separators=(",", ":"), ensure_ascii=False)
        raw_result = self._transpile_json(encoded)
        try:
            response: object = json.loads(raw_result)
        except json.JSONDecodeError as error:
            raise NativeTranspilerError("Native transpiler returned invalid JSON") from error
        if isinstance(response, dict):
            if response.keys() == {"error"} and isinstance(message := response["error"], str):
                raise NativeTranspilerError(message)
            if response.keys() == {"module"}:
                module = _decode(response["module"], LeanModule)
                if isinstance(module, LeanModule):
                    return module
        raise NativeTranspilerError("Native transpiler returned an invalid response")


def build_native_transpiler(out_dir: Path, *, lean_project_dir: Path = LEAN_DIR) -> NativeTranspiler:
    """Build and load the pyverean shared library in `out_dir`."""
    library = build_shared_library(
        _TRANSPILER_FFI_SPEC, out_dir.resolve(), lean_project_dir=lean_project_dir.resolve()
    )
    return NativeTranspiler(library)
