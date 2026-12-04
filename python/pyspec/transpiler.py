"""Checked Python-to-Lean entry points for the verleank transpiler."""

from __future__ import annotations

import ast
from dataclasses import replace
from pathlib import Path
from typing import Literal

from pyspec.ast_lower import LowerError, lower_module_strict
from pyspec.checker import CheckError, FunctionEffects, check_ast, check_file, check_source
from pyspec.lean_printer import print_module
from pyspec.transpiler_core import PyModule, transpile_module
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


def _dec_name(dec: ast.expr) -> str:
    node = dec.func if isinstance(dec, ast.Call) else dec
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        return node.attr
    return ""


def _oracle_only_function_names(tree: ast.Module) -> set[str]:
    """Return `@oracle` functions and private helpers reachable ONLY from `@oracle` functions."""
    top_fns: dict[str, ast.FunctionDef] = {
        stmt.name: stmt for stmt in tree.body if isinstance(stmt, ast.FunctionDef)
    }
    oracle_roots: set[str] = set()
    spec_roots: set[str] = set()
    for name, fn in top_fns.items():
        decs = {_dec_name(d) for d in fn.decorator_list}
        if "oracle" in decs:
            oracle_roots.add(name)
        elif (decs & {"target", "spec", "inductive", "lean_spec"}) or not name.startswith("_"):
            spec_roots.add(name)
    if not oracle_roots:
        return set()

    refs: dict[str, set[str]] = {}
    for name, fn in top_fns.items():
        called: set[str] = set()
        for node in ast.walk(fn):
            if isinstance(node, ast.Name) and node.id in top_fns and node.id != name:
                called.add(node.id)
        refs[name] = called

    def _closure(roots: set[str]) -> set[str]:
        seen: set[str] = set(roots)
        work = list(roots)
        while work:
            cur = work.pop()
            for nxt in refs.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    work.append(nxt)
        return seen

    spec_reachable = _closure(spec_roots)
    return _closure(oracle_roots) - spec_reachable


def _lower_py_module(py_module: PyModule, backend: TranspileBackend) -> str:
    if isinstance(backend, NativeTranspiler):
        return print_module(backend.transpile_module(py_module))
    return print_module(transpile_module(py_module))


def _emit_split(
    source: str,
    effects: dict[str, FunctionEffects],
    spec_namespace: str,
    oracle_namespace: str,
    emit_spec_suffix: bool,
    backend: TranspileBackend = "verified",
) -> tuple[str, str | None]:
    try:
        tree = ast.parse(source)
        oracle_only = _oracle_only_function_names(tree)
        py_module = lower_module_strict(
            tree,
            module_name=spec_namespace,
            effects=effects,
            emit_spec_suffix=emit_spec_suffix,
        )
        if not oracle_only:
            return _lower_py_module(py_module, backend), None

        oracle_func_names = oracle_only | {f"{n}_spec" for n in oracle_only}
        oracle_logic_names = oracle_only | {f"{n}_pre" for n in oracle_only} | {f"{n}_post" for n in oracle_only}

        spec_funcs = []
        oracle_funcs = []
        kept_indices: set[int] = set()
        for idx, fn in enumerate(py_module.funcs):
            if fn.name in oracle_func_names:
                oracle_funcs.append(fn)
            else:
                kept_indices.add(idx)
                spec_funcs.append(fn)

        spec_logic = [
            replace(
                decl,
                before_func=sum(1 for i in range(decl.before_func) if i in kept_indices),
            )
            for decl in py_module.logic
            if decl.name not in oracle_logic_names
        ]

        spec_py_mod = PyModule(
            name=spec_namespace,
            funcs=spec_funcs,
            data=py_module.data,
            logic=spec_logic,
            doc=py_module.doc,
        )
        spec_lean = _lower_py_module(spec_py_mod, backend)

        if not oracle_funcs:
            return spec_lean, None

        oracle_py_mod = PyModule(
            name=oracle_namespace,
            funcs=oracle_funcs,
            data=[],
            logic=[],
            doc="Auto-generated non-TCB Lean PBT oracles (`@oracle` definitions from `spec/spec.py`).",
        )
        oracle_ir = (
            backend.transpile_module(oracle_py_mod)
            if isinstance(backend, NativeTranspiler)
            else transpile_module(oracle_py_mod)
        )
        oracle_lean = print_module(
            oracle_ir,
            extra_imports=(spec_namespace,),
            extra_opens=(spec_namespace,),
        )
        return spec_lean, oracle_lean
    except (LowerError, ValueError) as error:
        raise TranspileError(f"Verified core backend rejected source: {error}") from error


def transpile_file_split(
    file_path: str | Path,
    *,
    spec_namespace: str = "GeneratedSpec",
    oracle_namespace: str = "GeneratedOracle",
    emit_spec_suffix: bool = True,
    run_stage1: bool = True,
    backend: TranspileBackend = "verified",
) -> tuple[str, str | None]:
    """Check Python file and emit `(spec_lean, oracle_lean)` with `@oracle` defs separated."""
    if backend not in ("verified", "auto") and not isinstance(backend, NativeTranspiler):
        raise TranspileError(f"Unknown transpiler backend {backend!r}.")
    path = Path(file_path)
    checked = check_file(path, run_stage1=run_stage1)
    if not checked.ok:
        formatted = "\n".join(str(error) for error in checked.all_errors)
        raise TranspileError(f"Checker rejected {path}:\n{formatted}")
    return _emit_split(
        path.read_text(encoding="utf-8"),
        checked.effects,
        spec_namespace,
        oracle_namespace,
        emit_spec_suffix,
        backend,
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
