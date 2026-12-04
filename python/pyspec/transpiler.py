"""Checked Python-to-Lean entry points for the verleank transpiler."""

from __future__ import annotations

import ast
from pathlib import Path
from typing import Literal

from pyspec.ast_lower import LowerError, lower_module_strict
from pyspec.checker import CheckError, FunctionEffects, check_ast, check_file, check_source
from pyspec.lean_printer import print_module
from pyspec.transpiler_core import transpile_module
from pyspec.transpiler_native import NativeTranspiler

TranspileBackend = Literal["verified", "auto"] | NativeTranspiler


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
    if backend not in ("verified", "auto") and not isinstance(backend, NativeTranspiler):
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
    if backend not in ("verified", "auto") and not isinstance(backend, NativeTranspiler):
        raise TranspileError(f"Unknown transpiler backend {backend!r}.")
    path = Path(file_path)
    checked = check_file(path, run_stage1=run_stage1)
    if not checked.ok:
        formatted = "\n".join(str(error) for error in checked.all_errors)
        raise TranspileError(f"Checker rejected {path}:\n{formatted}")
    return _emit(
        path.read_text(encoding="utf-8"), checked.effects, namespace, emit_spec_suffix, backend,
    )


def transpile_verified_source(
    source: str, *, namespace: str | None = None, run_stage1: bool = True,
) -> str:
    return transpile_source(source, namespace=namespace, run_stage1=run_stage1)


def transpile_verified_file(
    file_path: str | Path, *, namespace: str | None = None, run_stage1: bool = True,
) -> str:
    return transpile_file(file_path, namespace=namespace, run_stage1=run_stage1)


def transpile_ast_unchecked(
    source: str, *, namespace: str | None = None, emit_spec_suffix: bool = True,
) -> tuple[str, list[CheckError]]:
    """Compile source after the Stage 2 AST check."""
    errors, effects = check_ast(source)
    if errors:
        return "", errors
    return _emit(source, effects, namespace, emit_spec_suffix), []
