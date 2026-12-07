"""Checked Python-to-Lean entry points for the verleank transpiler."""

from __future__ import annotations

import ast
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from pyspec.ast_lower import LowerError, lower_module_strict
from pyspec.checker import FunctionEffects, check_file, check_source
from pyspec.lean_printer import print_module, print_types_module
from pyspec.transpiler_core import LeanModule, PyModule, transpile_module
from pyspec.transpiler_native import NativeTranspiler

TranspileBackend = Literal["verified"] | NativeTranspiler


class TranspileError(Exception):
    """Raised when verleank encounters an unchecked or unsupported construct."""


def _emit(
    source: str, effects: dict[str, FunctionEffects], namespace: str | None,
    emit_spec_suffix: bool, backend: TranspileBackend = "verified",
) -> str:
    try:
        py_module = lower_module_strict(
            ast.parse(source), module_name=namespace or "", effects=effects,
            emit_spec_suffix=emit_spec_suffix,
        )
        if isinstance(backend, NativeTranspiler):
            return print_module(backend.transpile_module(py_module))
        return print_module(transpile_module(py_module))
    except (LowerError, ValueError) as error:
        raise TranspileError(f"Verified core backend rejected source: {error}") from error


def transpile_source(
    source: str,
    *,
    namespace: str | None = None,
    emit_spec_suffix: bool = True,
    run_stage1: bool = True,
    backend: TranspileBackend = "verified",
) -> str:
    """Check Python source and emit Lean, optionally lowering with a loaded native backend."""
    if backend != "verified" and not isinstance(backend, NativeTranspiler):
        raise TranspileError(f"Unknown transpiler backend {backend!r}.")
    checked = check_source(source, run_stage1=run_stage1)
    if not checked.ok:
        formatted = "\n".join(str(error) for error in checked.all_errors)
        raise TranspileError(f"Checker rejected Python source:\n{formatted}")
    return _emit(source, checked.effects, namespace, emit_spec_suffix, backend)


def transpile_file(
    file_path: str | Path,
    *,
    namespace: str | None = None,
    emit_spec_suffix: bool = True,
    run_stage1: bool = True,
    backend: TranspileBackend = "verified",
) -> str:
    """Check a Python file and emit Lean, optionally lowering with a loaded native backend."""
    if backend != "verified" and not isinstance(backend, NativeTranspiler):
        raise TranspileError(f"Unknown transpiler backend {backend!r}.")
    path = Path(file_path)
    checked = check_file(path, run_stage1=run_stage1)
    if not checked.ok:
        formatted = "\n".join(str(error) for error in checked.all_errors)
        raise TranspileError(f"Checker rejected {path}:\n{formatted}")
    return _emit(
        path.read_text(encoding="utf-8"), checked.effects, namespace, emit_spec_suffix, backend,
    )


@dataclass(frozen=True)
class SplitTranspileResult:
    """Output of `transpile_file_split`: optional shared ADTs and pure `GeneratedSpec`."""

    types_lean: str | None
    spec_lean: str


def _lower_ir(py_module: PyModule, backend: TranspileBackend) -> LeanModule:
    if isinstance(backend, NativeTranspiler):
        return backend.transpile_module(py_module)
    return transpile_module(py_module)


def _emit_split(
    source: str,
    effects: dict[str, FunctionEffects],
    types_namespace: str,
    spec_namespace: str,
    emit_spec_suffix: bool,
    backend: TranspileBackend = "verified",
) -> SplitTranspileResult:
    try:
        tree = ast.parse(source)
        py_module = lower_module_strict(
            tree,
            module_name=spec_namespace,
            effects=effects,
            emit_spec_suffix=emit_spec_suffix,
        )

        # 1. Optional `GeneratedTypes.lean` containing ONLY pure ADT declarations (zero imports)
        types_lean: str | None = None
        spec_extra_imports: tuple[str, ...] = ()
        spec_extra_opens: tuple[str, ...] = ()
        remaining_data = py_module.data
        if py_module.data:
            types_py_mod = PyModule(
                name=types_namespace,
                funcs=[],
                data=py_module.data,
                logic=[],
                doc="Shared algebraic data types generated from `spec/spec.py` (LOCKED TCB).",
            )
            types_ir = _lower_ir(types_py_mod, backend)
            types_lean = print_types_module(
                types_ir.data,
                namespace=types_namespace,
                doc=types_ir.doc,
            )
            remaining_data = []
            spec_extra_imports = (types_namespace,)
            spec_extra_opens = (types_namespace,)

        spec_py_mod = PyModule(
            name=spec_namespace,
            funcs=py_module.funcs,
            data=remaining_data,
            logic=py_module.logic,
            doc=py_module.doc,
        )
        spec_ir = _lower_ir(spec_py_mod, backend)
        spec_lean = print_module(
            spec_ir,
            extra_imports=spec_extra_imports,
            extra_opens=spec_extra_opens,
        )
        return SplitTranspileResult(types_lean=types_lean, spec_lean=spec_lean)
    except (LowerError, ValueError) as error:
        raise TranspileError(f"Verified core backend rejected source: {error}") from error


def transpile_file_split(
    file_path: str | Path,
    *,
    types_namespace: str = "GeneratedTypes",
    spec_namespace: str = "GeneratedSpec",
    emit_spec_suffix: bool = True,
    run_stage1: bool = True,
    backend: TranspileBackend = "verified",
) -> SplitTranspileResult:
    """Check Python file and split into optional `GeneratedTypes` and pure `GeneratedSpec` (`@oracle` skipped)."""
    if backend != "verified" and not isinstance(backend, NativeTranspiler):
        raise TranspileError(f"Unknown transpiler backend {backend!r}.")
    path = Path(file_path)
    checked = check_file(path, run_stage1=run_stage1)
    if not checked.ok:
        formatted = "\n".join(str(error) for error in checked.all_errors)
        raise TranspileError(f"Checker rejected {path}:\n{formatted}")
    return _emit_split(
        path.read_text(encoding="utf-8"),
        checked.effects,
        types_namespace,
        spec_namespace,
        emit_spec_suffix,
        backend,
    )
