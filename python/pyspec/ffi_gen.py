"""Native C FFI exporter, shared-library builder, and typed Python drop-in generator.

Automates the final stage of verleank (Phase 4):
1. `generate_lean_exports`: emits Lean 4.36.0 `@[export <sym>]` wrappers around verified Lean defs.
2. `generate_c_shim`: emits a minimal refcount-safe C ABI shim built over `lean/FFI/verleank_runtime.h`.
3. `generate_python_wrapper`: emits a strictly typed (`ty`-clean) Python `ctypes` drop-in module
   matching original `spec.py` signatures and native Python exception types.
4. `build_shared_library`: runs `lake build`, discovers transitive project `.c` IR files, compiles
   and links a self-contained `.so`/`.dylib` with RPATH to Lean's shared runtime, and writes the
   typed Python wrapper ready for direct `pyspec.pbt` binary verification.
"""

from __future__ import annotations

import importlib.util
import platform
import re
import shutil
import subprocess
import sys
import tomllib
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Literal

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
LEAN_DIR = REPO_ROOT / "lean"
FFI_RUNTIME_DIR = LEAN_DIR / "FFI"

FFIType = Literal[
    "int",
    "nat",
    "bool",
    "str",
    "list[int]",
    "list[nat]",
    "Optional[int]",
    "Optional[nat]",
    "Graph",
]

_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")
_INIT_SYM_RE = re.compile(r"LEAN_EXPORT\s+lean_object\s*\*\s*(initialize_[A-Za-z0-9_]+)\s*\(")


class FFIBuildError(Exception):
    """Raised when compiling or linking a Lean FFI shared library fails."""


@dataclass(frozen=True)
class FFIFuncSpec:
    """Typed signature of a single Lean function exported to C and Python."""

    py_name: str
    lean_fn: str
    params: tuple[tuple[str, FFIType], ...]
    ret_type: FFIType
    fallible: bool = False
    c_export_name: str = ""
    doc: str = ""

    @property
    def export_symbol(self) -> str:
        return self.c_export_name or f"verleank_{self.py_name}"

    @property
    def c_wrapper_symbol(self) -> str:
        return f"verleank_c_{self.py_name}"


@dataclass(frozen=True)
class FFIModuleSpec:
    """Full FFI export bundle describing a Lean module, C shim, and Python wrapper."""

    module_name: str
    lean_module: str
    lean_imports: tuple[str, ...]
    funcs: tuple[FFIFuncSpec, ...]
    uses_pycompat: bool = False
    uses_lean_library: bool = False


@dataclass(frozen=True)
class BuiltFFILibrary:
    """Artifacts produced by `build_shared_library`."""

    module_name: str
    so_path: Path
    wrapper_path: Path
    c_shim_path: Path
    lean_export_path: Path | None
    init_symbol: str

    def load_module(self) -> ModuleType:
        """Dynamically import the generated Python `ctypes` drop-in wrapper."""
        mod_key = f"_verleank_ffi_{self.module_name}_{abs(hash(str(self.wrapper_path)))}"
        spec = importlib.util.spec_from_file_location(mod_key, self.wrapper_path)
        if spec is None or spec.loader is None:
            raise FFIBuildError(f"Unable to load generated wrapper: {self.wrapper_path}")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_key] = mod
        spec.loader.exec_module(mod)
        return mod


# ---------------------------------------------------------------------------
# Type mapping tables
# ---------------------------------------------------------------------------

_LEAN_TYPES: dict[FFIType, str] = {
    "int": "Int",
    "nat": "Nat",
    "bool": "Bool",
    "str": "String",
    "list[int]": "Array Int",
    "list[nat]": "Array Nat",
    "Optional[int]": "Option Int",
    "Optional[nat]": "Option Nat",
    "Graph": "Array (Array Nat)",
}

_PY_PARAM_TYPES: dict[FFIType, str] = {
    "int": "int",
    "nat": "int",
    "bool": "bool",
    "str": "str",
    "list[int]": "Sequence[int]",
    "list[nat]": "Sequence[int]",
    "Optional[int]": "int | None",
    "Optional[nat]": "int | None",
    "Graph": "Sequence[Sequence[int]] | _HasAdj",
}

_PY_RET_TYPES: dict[FFIType, str] = {
    "int": "int",
    "nat": "int",
    "bool": "bool",
    "str": "str",
    "list[int]": "list[int]",
    "list[nat]": "list[int]",
    "Optional[int]": "int | None",
    "Optional[nat]": "int | None",
    "Graph": "list[list[int]]",
}


def _lean_export_c_type(ty: FFIType, *, is_return: bool = False, fallible: bool = False) -> str:
    """C ABI type emitted by Lean 4.36.0 for `@[export]` parameters / return values."""
    if is_return and fallible:
        return "lean_object*"
    if ty == "bool":
        return "uint8_t"
    return "lean_object*"


def _uses_out_status_abi(fn: FFIFuncSpec) -> bool:
    """Return True if the C wrapper returns an `int` `VERLEANK_*` status code with out-parameters."""
    return fn.fallible or fn.ret_type in {"str", "list[int]", "list[nat]", "Optional[int]", "Optional[nat]"}


# ---------------------------------------------------------------------------
# 1. Lean `@[export]` wrapper code generator
# ---------------------------------------------------------------------------


def generate_lean_exports(spec: FFIModuleSpec) -> str:
    """Generate a Lean 4.36.0 module exporting all functions in `spec` via `@[export ...]`."""
    lines: list[str] = []
    if spec.uses_pycompat:
        lines.append("import PyCompat")
    for imp in spec.lean_imports:
        imp_line = imp if imp.startswith("import ") else f"import {imp}"
        if imp_line not in lines:
            lines.append(imp_line)
    lines.extend(["", f"namespace {spec.lean_module}", ""])
    if spec.uses_pycompat:
        lines.extend(["open PyCompat", ""])

    for fn in spec.funcs:
        if fn.doc:
            lines.append(f"/-- {fn.doc} -/")
        params_s = " ".join(f"({pname} : {_LEAN_TYPES[pty]})" for pname, pty in fn.params)
        ret_lean = _LEAN_TYPES[fn.ret_type]
        if fn.fallible:
            ret_lean = f"Except PyError ({ret_lean})"
        arg_exprs = [
            f"⟨{pname}⟩" if pty == "Graph" else pname for pname, pty in fn.params
        ]
        call_s = f"{fn.lean_fn} " + " ".join(arg_exprs) if arg_exprs else fn.lean_fn
        lines.extend(
            [
                f"@[export {fn.export_symbol}]",
                f"def export_{fn.py_name} {params_s} : {ret_lean} :=",
                f"  {call_s}",
                "",
            ]
        )

    lines.append(f"end {spec.lean_module}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 2. Minimal refcount-safe C shim generator
# ---------------------------------------------------------------------------


def _c_param_decls(fn: FFIFuncSpec) -> list[str]:
    decls: list[str] = []
    for pname, pty in fn.params:
        if pty == "int":
            decls.append(f"int64_t {pname}")
        elif pty == "nat":
            decls.append(f"uint64_t {pname}")
        elif pty == "bool":
            decls.append(f"uint8_t {pname}")
        elif pty == "str":
            decls.append(f"const char *{pname}")
        elif pty == "list[int]":
            decls.append(f"const int64_t *{pname}_data")
            decls.append(f"size_t {pname}_len")
        elif pty == "list[nat]":
            decls.append(f"const uint64_t *{pname}_data")
            decls.append(f"size_t {pname}_len")
        elif pty == "Graph":
            decls.append(f"const uint64_t *{pname}_offsets")
            decls.append(f"size_t {pname}_num_verts")
            decls.append(f"const uint64_t *{pname}_edges")
        else:
            raise FFIBuildError(f"Unsupported FFI parameter type: {pty}")
    return decls


def _c_out_param_decls(fn: FFIFuncSpec) -> list[str]:
    if not _uses_out_status_abi(fn):
        return []
    rt = fn.ret_type
    if rt == "int":
        return ["int64_t *out_val"]
    if rt == "nat":
        return ["uint64_t *out_val"]
    if rt == "bool":
        return ["uint8_t *out_val"]
    if rt == "str":
        return ["char **out_str"]
    if rt == "list[int]":
        return ["int64_t **out_data", "size_t *out_len"]
    if rt == "list[nat]":
        return ["uint64_t **out_data", "size_t *out_len"]
    if rt == "Optional[int]":
        return ["int8_t *out_is_some", "int64_t *out_val"]
    if rt == "Optional[nat]":
        return ["int8_t *out_is_some", "uint64_t *out_val"]
    raise FFIBuildError(f"Unsupported FFI return type: {rt}")


def _c_marshal_inputs(fn: FFIFuncSpec) -> tuple[list[str], list[str]]:
    stmts: list[str] = []
    call_args: list[str] = []
    for pname, pty in fn.params:
        var = f"l_{pname}"
        if pty == "int":
            stmts.append(f"    lean_object *{var} = lean_int64_to_int({pname});")
            call_args.append(var)
        elif pty == "nat":
            stmts.append(f"    lean_object *{var} = lean_uint64_to_nat({pname});")
            call_args.append(var)
        elif pty == "bool":
            call_args.append(f"(uint8_t)({pname} ? 1 : 0)")
        elif pty == "str":
            stmts.append(f"    lean_object *{var} = lean_mk_string({pname});")
            call_args.append(var)
        elif pty == "list[int]":
            stmts.append(f"    lean_object *{var} = verleank_array_int_from_i64({pname}_data, {pname}_len);")
            call_args.append(var)
        elif pty == "list[nat]":
            stmts.append(f"    lean_object *{var} = verleank_array_nat_from_u64({pname}_data, {pname}_len);")
            call_args.append(var)
        elif pty == "Graph":
            stmts.append(
                f"    lean_object *{var} = verleank_graph_adj_from_csr({pname}_offsets, {pname}_num_verts, {pname}_edges);"
            )
            call_args.append(var)
    return stmts, call_args


def generate_c_shim(spec: FFIModuleSpec, init_symbol: str) -> str:
    """Generate the C runtime-initialization and marshaling shim for `spec`."""
    init_helper = "verleank_init_lean_importing_module" if spec.uses_lean_library else "verleank_init_lean_module"
    lines: list[str] = [
        "/* Auto-generated by pyspec.ffi_gen — do not hand-edit. */",
        '#include "verleank_runtime.h"',
        "",
        f"extern lean_object *{init_symbol}(uint8_t builtin);",
    ]

    for fn in spec.funcs:
        lean_ret = _lean_export_c_type(fn.ret_type, is_return=True, fallible=fn.fallible)
        lean_params = ", ".join(
            _lean_export_c_type(pty) for _, pty in fn.params
        ) or "void"
        lines.append(f"extern {lean_ret} {fn.export_symbol}({lean_params});")

    lines.extend(
        [
            "",
            "static int g_verleank_initialized = 0;",
            "",
            "int verleank_ffi_init(void) {",
            f"    return {init_helper}(&g_verleank_initialized, {init_symbol});",
            "}",
            "",
            "void verleank_free_i64_buf(int64_t *ptr) { free(ptr); }",
            "void verleank_free_u64_buf(uint64_t *ptr) { free(ptr); }",
            "void verleank_free_cstr(char *ptr) { free(ptr); }",
            "",
        ]
    )

    for fn in spec.funcs:
        all_params = [*_c_param_decls(fn), *_c_out_param_decls(fn)]
        param_sig = ", ".join(all_params) if all_params else "void"
        in_stmts, call_args = _c_marshal_inputs(fn)
        lean_call = f"{fn.export_symbol}({', '.join(call_args)})"

        if not _uses_out_status_abi(fn):
            # Pure scalar direct return (`int`, `nat`, `bool`)
            if fn.ret_type == "int":
                lines.append(f"int64_t {fn.c_wrapper_symbol}({param_sig}) {{")
                lines.extend(in_stmts)
                lines.append(f"    lean_object *res = {lean_call};")
                lines.append("    int64_t out = (int64_t)lean_int64_of_int(res);")
                lines.append("    lean_dec(res);")
                lines.append("    return out;")
                lines.append("}")
            elif fn.ret_type == "nat":
                lines.append(f"uint64_t {fn.c_wrapper_symbol}({param_sig}) {{")
                lines.extend(in_stmts)
                lines.append(f"    lean_object *res = {lean_call};")
                lines.append("    uint64_t out = lean_uint64_of_nat(res);")
                lines.append("    lean_dec(res);")
                lines.append("    return out;")
                lines.append("}")
            elif fn.ret_type == "bool":
                lines.append(f"uint8_t {fn.c_wrapper_symbol}({param_sig}) {{")
                lines.extend(in_stmts)
                lines.append(f"    return {lean_call};")
                lines.append("}")
            lines.append("")
            continue

        # Status-code ABI (`int` returning `VERLEANK_OK` or `VERLEANK_ERR_*`)
        lines.append(f"int {fn.c_wrapper_symbol}({param_sig}) {{")
        lines.extend(in_stmts)
        lines.append(f"    lean_object *raw = {lean_call};")
        if fn.fallible:
            lines.append("    lean_object *val = NULL;")
            lines.append("    int err = verleank_unpack_except(raw, &val);")
            lines.append("    if (err != VERLEANK_OK) return err;")
            val_var = "val"
        else:
            val_var = "raw"

        rt = fn.ret_type
        if rt == "int":
            lines.append(f"    *out_val = (int64_t)lean_int64_of_int({val_var});")
            lines.append(f"    lean_dec({val_var});")
            lines.append("    return VERLEANK_OK;")
        elif rt == "nat":
            lines.append(f"    *out_val = lean_uint64_of_nat({val_var});")
            lines.append(f"    lean_dec({val_var});")
            lines.append("    return VERLEANK_OK;")
        elif rt == "bool":
            lines.append(f"    *out_val = (uint8_t)lean_unbox({val_var});")
            lines.append(f"    lean_dec({val_var});")
            lines.append("    return VERLEANK_OK;")
        elif rt == "str":
            lines.append(f"    return verleank_string_to_cstr({val_var}, out_str);")
        elif rt == "list[int]":
            lines.append(f"    return verleank_array_int_to_i64({val_var}, out_data, out_len);")
        elif rt == "list[nat]":
            lines.append(f"    return verleank_array_nat_to_u64({val_var}, out_data, out_len);")
        elif rt == "Optional[int]":
            lines.append(f"    verleank_option_int_to_i64({val_var}, out_is_some, out_val);")
            lines.append("    return VERLEANK_OK;")
        elif rt == "Optional[nat]":
            lines.append(f"    verleank_option_nat_to_u64({val_var}, out_is_some, out_val);")
            lines.append("    return VERLEANK_OK;")
        lines.append("}")
        lines.append("")

    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 3. Strictly typed Python `ctypes` drop-in wrapper generator
# ---------------------------------------------------------------------------


def _ctypes_param_types(fn: FFIFuncSpec) -> list[str]:
    out: list[str] = []
    for _, pty in fn.params:
        if pty == "int":
            out.append("ctypes.c_int64")
        elif pty == "nat":
            out.append("ctypes.c_uint64")
        elif pty == "bool":
            out.append("ctypes.c_uint8")
        elif pty == "str":
            out.append("ctypes.c_char_p")
        elif pty == "list[int]":
            out.extend(["ctypes.POINTER(ctypes.c_int64)", "ctypes.c_size_t"])
        elif pty == "list[nat]":
            out.extend(["ctypes.POINTER(ctypes.c_uint64)", "ctypes.c_size_t"])
        elif pty == "Graph":
            out.extend(
                [
                    "ctypes.POINTER(ctypes.c_uint64)",
                    "ctypes.c_size_t",
                    "ctypes.POINTER(ctypes.c_uint64)",
                ]
            )
    if _uses_out_status_abi(fn):
        rt = fn.ret_type
        if rt == "int":
            out.append("ctypes.POINTER(ctypes.c_int64)")
        elif rt == "nat":
            out.append("ctypes.POINTER(ctypes.c_uint64)")
        elif rt == "bool":
            out.append("ctypes.POINTER(ctypes.c_uint8)")
        elif rt == "str":
            out.append("ctypes.POINTER(ctypes.c_void_p)")
        elif rt == "list[int]":
            out.extend(["ctypes.POINTER(ctypes.POINTER(ctypes.c_int64))", "ctypes.POINTER(ctypes.c_size_t)"])
        elif rt == "list[nat]":
            out.extend(["ctypes.POINTER(ctypes.POINTER(ctypes.c_uint64))", "ctypes.POINTER(ctypes.c_size_t)"])
        elif rt == "Optional[int]":
            out.extend(["ctypes.POINTER(ctypes.c_int8)", "ctypes.POINTER(ctypes.c_int64)"])
        elif rt == "Optional[nat]":
            out.extend(["ctypes.POINTER(ctypes.c_int8)", "ctypes.POINTER(ctypes.c_uint64)"])
    return out


def _ctypes_ret_type(fn: FFIFuncSpec) -> str:
    if _uses_out_status_abi(fn):
        return "ctypes.c_int"
    if fn.ret_type == "int":
        return "ctypes.c_int64"
    if fn.ret_type == "nat":
        return "ctypes.c_uint64"
    if fn.ret_type == "bool":
        return "ctypes.c_uint8"
    return "ctypes.c_int"


def generate_python_wrapper(spec: FFIModuleSpec, lib_filename: str) -> str:
    """Generate a strictly typed (`ty`-clean) Python `ctypes` drop-in module."""
    lines: list[str] = [
        f'"""Auto-generated typed Python `ctypes` drop-in wrapper for `{spec.lean_module}`."""',
        "",
        "from __future__ import annotations",
        "",
        "import ctypes",
        "from collections.abc import Sequence",
        "from pathlib import Path",
        "from typing import Protocol, runtime_checkable",
        "",
        "",
        "@runtime_checkable",
        "class _HasAdj(Protocol):",
        "    @property",
        "    def adj(self) -> Sequence[Sequence[int]]: ...",
        "",
        "",
        f'_LIB_PATH = Path(__file__).resolve().parent / "{lib_filename}"',
        "_lib = ctypes.CDLL(str(_LIB_PATH))",
        "",
        "# Hold the GIL while Lean updates its process-wide module registries.",
        "_initialize = ctypes.PyDLL(str(_LIB_PATH)).verleank_ffi_init",
        "_initialize.argtypes = []",
        "_initialize.restype = ctypes.c_int",
        "_lib.verleank_free_i64_buf.argtypes = [ctypes.POINTER(ctypes.c_int64)]",
        "_lib.verleank_free_i64_buf.restype = None",
        "_lib.verleank_free_u64_buf.argtypes = [ctypes.POINTER(ctypes.c_uint64)]",
        "_lib.verleank_free_u64_buf.restype = None",
        "_lib.verleank_free_cstr.argtypes = [ctypes.c_void_p]",
        "_lib.verleank_free_cstr.restype = None",
        "",
        "if _initialize() != 0:",
        f'    raise RuntimeError("Failed to initialize Lean 4.36.0 FFI module `{spec.lean_module}`")',
        "",
        "",
        "def _check_status(code: int) -> None:",
        "    if code == 0:",
        "        return",
        "    if code == 1:",
        '        raise IndexError("list index out of range")',
        "    if code == 2:",
        '        raise ZeroDivisionError("integer division or modulo by zero")',
        "    if code == 3:",
        '        raise ValueError("Lean FFI ValueError")',
        "    if code == 4:",
        '        raise KeyError("Lean FFI KeyError")',
        "    if code == 6:",
        '        raise MemoryError("Lean FFI out of memory")',
        '    raise RuntimeError(f"Lean FFI error code {code}")',
        "",
    ]

    # Bind C function prototypes
    for fn in spec.funcs:
        arg_list = ", ".join(_ctypes_param_types(fn))
        lines.append(f"_lib.{fn.c_wrapper_symbol}.argtypes = [{arg_list}]")
        lines.append(f"_lib.{fn.c_wrapper_symbol}.restype = {_ctypes_ret_type(fn)}")
    lines.append("")

    # Emit typed Python functions
    for fn in spec.funcs:
        py_params = ", ".join(f"{pname}: {_PY_PARAM_TYPES[pty]}" for pname, pty in fn.params)
        py_ret = _PY_RET_TYPES[fn.ret_type]
        lines.append("")
        lines.append(f"def {fn.py_name}({py_params}) -> {py_ret}:")
        if fn.doc:
            lines.append(f'    """{fn.doc}"""')

        call_exprs: list[str] = []
        for pname, pty in fn.params:
            if pty == "int":
                call_exprs.append(f"ctypes.c_int64({pname})")
            elif pty == "nat":
                lines.append(f"    if {pname} < 0:")
                lines.append(f'        raise ValueError("{pname} must be non-negative")')
                call_exprs.append(f"ctypes.c_uint64({pname})")
            elif pty == "bool":
                call_exprs.append(f"ctypes.c_uint8(1 if {pname} else 0)")
            elif pty == "str":
                lines.append(f"    _{pname}_bytes = {pname}.encode('utf-8')")
                call_exprs.append(f"_{pname}_bytes")
            elif pty == "list[int]":
                lines.append(f"    _{pname}_n = len({pname})")
                lines.append(f"    _{pname}_buf = (ctypes.c_int64 * _{pname}_n)(*{pname})")
                call_exprs.extend([f"_{pname}_buf", f"ctypes.c_size_t(_{pname}_n)"])
            elif pty == "list[nat]":
                lines.append(f"    for _v in {pname}:")
                lines.append("        if _v < 0:")
                lines.append(f'            raise ValueError("{pname} elements must be non-negative")')
                lines.append(f"    _{pname}_n = len({pname})")
                lines.append(f"    _{pname}_buf = (ctypes.c_uint64 * _{pname}_n)(*{pname})")
                call_exprs.extend([f"_{pname}_buf", f"ctypes.c_size_t(_{pname}_n)"])
            elif pty == "Graph":
                lines.append(
                    f"    _{pname}_adj: Sequence[Sequence[int]] = "
                    f"{pname}.adj if isinstance({pname}, _HasAdj) else {pname}"
                )
                lines.append(f"    _{pname}_nv = len(_{pname}_adj)")
                lines.append(f"    _{pname}_offsets_py: list[int] = [0]")
                lines.append(f"    _{pname}_edges_py: list[int] = []")
                lines.append(f"    for _row in _{pname}_adj:")
                lines.append(f"        for _w in _row:")
                lines.append("            if _w < 0:")
                lines.append('                raise ValueError("Graph edge vertex must be non-negative")')
                lines.append(f"            _{pname}_edges_py.append(_w)")
                lines.append(f"        _{pname}_offsets_py.append(len(_{pname}_edges_py))")
                lines.append(
                    f"    _{pname}_off_buf = (ctypes.c_uint64 * (_{pname}_nv + 1))(*_{pname}_offsets_py)"
                )
                lines.append(
                    f"    _{pname}_edge_buf = (ctypes.c_uint64 * len(_{pname}_edges_py))(*_{pname}_edges_py)"
                )
                call_exprs.extend(
                    [f"_{pname}_off_buf", f"ctypes.c_size_t(_{pname}_nv)", f"_{pname}_edge_buf"]
                )

        if not _uses_out_status_abi(fn):
            call = f"_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)})"
            if fn.ret_type == "bool":
                lines.append(f"    return bool({call})")
            else:
                lines.append(f"    return int({call})")
            continue

        rt = fn.ret_type
        if rt == "int":
            lines.append("    _out = ctypes.c_int64(0)")
            call_exprs.append("ctypes.byref(_out)")
            lines.append(f"    _check_status(int(_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)})))")
            lines.append("    return int(_out.value)")
        elif rt == "nat":
            lines.append("    _out = ctypes.c_uint64(0)")
            call_exprs.append("ctypes.byref(_out)")
            lines.append(f"    _check_status(int(_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)})))")
            lines.append("    return int(_out.value)")
        elif rt == "bool":
            lines.append("    _out = ctypes.c_uint8(0)")
            call_exprs.append("ctypes.byref(_out)")
            lines.append(f"    _check_status(int(_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)})))")
            lines.append("    return bool(_out.value)")
        elif rt == "str":
            lines.append("    _ptr = ctypes.c_void_p(0)")
            call_exprs.append("ctypes.byref(_ptr)")
            lines.append(f"    _status = int(_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)}))")
            lines.append("    try:")
            lines.append("        _check_status(_status)")
            lines.append("        _raw = ctypes.cast(_ptr, ctypes.c_char_p).value")
            lines.append('        return _raw.decode("utf-8") if _raw is not None else ""')
            lines.append("    finally:")
            lines.append("        if _ptr.value is not None and _ptr.value != 0:")
            lines.append("            _lib.verleank_free_cstr(_ptr)")
        elif rt == "list[int]":
            lines.append("    _out_ptr = ctypes.POINTER(ctypes.c_int64)()")
            lines.append("    _out_len = ctypes.c_size_t(0)")
            call_exprs.extend(["ctypes.byref(_out_ptr)", "ctypes.byref(_out_len)"])
            lines.append(f"    _status = int(_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)}))")
            lines.append("    try:")
            lines.append("        _check_status(_status)")
            lines.append("        _n = int(_out_len.value)")
            lines.append("        return [int(_out_ptr[_i]) for _i in range(_n)] if _n > 0 else []")
            lines.append("    finally:")
            lines.append("        if bool(_out_ptr):")
            lines.append("            _lib.verleank_free_i64_buf(_out_ptr)")
        elif rt == "list[nat]":
            lines.append("    _out_ptr = ctypes.POINTER(ctypes.c_uint64)()")
            lines.append("    _out_len = ctypes.c_size_t(0)")
            call_exprs.extend(["ctypes.byref(_out_ptr)", "ctypes.byref(_out_len)"])
            lines.append(f"    _status = int(_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)}))")
            lines.append("    try:")
            lines.append("        _check_status(_status)")
            lines.append("        _n = int(_out_len.value)")
            lines.append("        return [int(_out_ptr[_i]) for _i in range(_n)] if _n > 0 else []")
            lines.append("    finally:")
            lines.append("        if bool(_out_ptr):")
            lines.append("            _lib.verleank_free_u64_buf(_out_ptr)")
        elif rt == "Optional[int]":
            lines.append("    _is_some = ctypes.c_int8(0)")
            lines.append("    _out_val = ctypes.c_int64(0)")
            call_exprs.extend(["ctypes.byref(_is_some)", "ctypes.byref(_out_val)"])
            lines.append(f"    _check_status(int(_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)})))")
            lines.append("    return int(_out_val.value) if _is_some.value != 0 else None")
        elif rt == "Optional[nat]":
            lines.append("    _is_some = ctypes.c_int8(0)")
            lines.append("    _out_val = ctypes.c_uint64(0)")
            call_exprs.extend(["ctypes.byref(_is_some)", "ctypes.byref(_out_val)"])
            lines.append(f"    _check_status(int(_lib.{fn.c_wrapper_symbol}({', '.join(call_exprs)})))")
            lines.append("    return int(_out_val.value) if _is_some.value != 0 else None")

    lines.append("")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 4. Transitive IR `.c` discovery & native `.so`/`.dylib` shared-library builder
# ---------------------------------------------------------------------------


def _module_to_rel_path(module_name: str, suffix: str) -> Path:
    parts = module_name.split(".")
    return Path(*parts[:-1], parts[-1] + suffix) if len(parts) > 1 else Path(parts[0] + suffix)


def _discover_local_dep_dirs(lean_project_dir: Path) -> list[Path]:
    """Read local `[[require]] path = ...` package roots from `lakefile.toml`."""
    lakefile = lean_project_dir / "lakefile.toml"
    if not lakefile.exists():
        return []
    try:
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    except ValueError:
        return []
    dirs: list[Path] = []
    for req in data.get("require", []):
        if isinstance(req, dict) and isinstance(req.get("path"), str):
            dep_dir = (lean_project_dir / req["path"]).resolve()
            if dep_dir.is_dir() and dep_dir not in dirs:
                dirs.append(dep_dir)
    return dirs


def collect_project_c_files(root_module: str, lean_project_dir: Path) -> list[Path]:
    """Transitively collect `.lake/build/ir/**/*.c` files for `root_module` and local deps."""
    search_roots = [lean_project_dir.resolve(), *_discover_local_dep_dirs(lean_project_dir)]
    visited: set[str] = set()
    ordered: list[Path] = []

    def _find_mod(mod: str) -> tuple[Path, Path] | None:
        rel_lean = _module_to_rel_path(mod, ".lean")
        for root in search_roots:
            src = root / rel_lean
            if src.exists():
                return root, src
        return None

    def _visit(mod: str) -> None:
        if mod in visited:
            return
        found = _find_mod(mod)
        if found is None:
            return  # stdlib / external dependency already in libleanshared / libInit_shared
        root, lean_src = found
        visited.add(mod)
        for line in lean_src.read_text(encoding="utf-8").splitlines():
            m = _IMPORT_RE.match(line)
            if m:
                _visit(m.group(1))
        c_file = root / ".lake" / "build" / "ir" / _module_to_rel_path(mod, ".c")
        if not c_file.exists():
            raise FFIBuildError(
                f"Expected Lean-generated C IR file missing for `{mod}`: {c_file}"
            )
        ordered.append(c_file)

    _visit(root_module)
    if not ordered:
        raise FFIBuildError(f"Could not find Lean source for module `{root_module}` in {lean_project_dir}")
    return ordered


def detect_init_symbol(root_c_file: Path) -> str:
    """Extract the Lean 4.36.0 `initialize_<pkg>_<Module>` C symbol from generated `.c` IR."""
    text = root_c_file.read_text(encoding="utf-8")
    matches = _INIT_SYM_RE.findall(text)
    if not matches:
        raise FFIBuildError(f"Could not detect `initialize_*` symbol in {root_c_file}")
    return str(matches[-1])


def _get_lean_prefix(lean_project_dir: Path) -> Path:
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        raise FFIBuildError("`lean` executable not found on PATH.")
    proc = subprocess.run(
        [lean_bin, "--print-prefix"],
        cwd=lean_project_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise FFIBuildError(f"`lean --print-prefix` failed: {proc.stderr}")
    return Path(proc.stdout.strip())


def build_shared_library(
    spec: FFIModuleSpec,
    out_dir: Path,
    *,
    lean_project_dir: Path = LEAN_DIR,
    emit_lean_exports: bool = False,
    build_lean: bool = True,
    extra_c_sources: Sequence[Path] = (),
    timeout_s: float = 180.0,
) -> BuiltFFILibrary:
    """Compile a verified Lean module + generated C shim into a native `.so`/`.dylib` + Python wrapper.

    When `emit_lean_exports=True`, writes `generate_lean_exports(spec)` to
    `<lean_project_dir>/<spec.lean_module>.lean` before running `lake build`.
    When `emit_lean_exports=False`, builds the existing `spec.lean_module` directly.
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    lean_export_path: Path | None = None
    if emit_lean_exports:
        lean_export_path = lean_project_dir / _module_to_rel_path(spec.lean_module, ".lean")
        lean_export_path.parent.mkdir(parents=True, exist_ok=True)
        lean_export_path.write_text(generate_lean_exports(spec), encoding="utf-8")

    lake_bin = shutil.which("lake")
    if build_lean:
        if lake_bin is None:
            raise FFIBuildError("`lake` executable not found on PATH.")
        build_proc = subprocess.run(
            [lake_bin, "build", spec.lean_module],
            cwd=lean_project_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if build_proc.returncode != 0:
            raise FFIBuildError(
                f"`lake build {spec.lean_module}` failed:\n{build_proc.stdout}\n{build_proc.stderr}"
            )

    c_files = collect_project_c_files(spec.lean_module, lean_project_dir)
    init_symbol = detect_init_symbol(c_files[-1])

    shim_path = out_dir / f"{spec.module_name}_shim.c"
    shim_path.write_text(generate_c_shim(spec, init_symbol), encoding="utf-8")

    is_macos = platform.system() == "Darwin"
    ext = ".dylib" if is_macos else ".so"
    lib_filename = f"lib{spec.module_name}{ext}"
    so_path = out_dir / lib_filename

    lean_prefix = _get_lean_prefix(lean_project_dir)
    lean_include = lean_prefix / "include"
    lean_lib = lean_prefix / "lib" / "lean"

    cc_bin = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc_bin is None:
        raise FFIBuildError("No C compiler (`cc`/`gcc`/`clang`) found on PATH.")

    shared_flag = "-dynamiclib" if is_macos else "-shared"
    cmd = [
        cc_bin,
        shared_flag,
        "-fPIC",
        "-O2",
        f"-I{lean_include}",
        f"-I{FFI_RUNTIME_DIR}",
        *(str(p) for p in c_files),
        str(shim_path),
        *(str(p) for p in extra_c_sources),
        f"-L{lean_lib}",
        f"-Wl,-rpath,{lean_lib}",
        "-lleanshared",
        "-lInit_shared",
        "-o",
        str(so_path),
    ]
    cc_proc = subprocess.run(
        cmd,
        cwd=out_dir,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if cc_proc.returncode != 0:
        raise FFIBuildError(
            f"C shared library link failed:\nCMD: {' '.join(cmd)}\n"
            f"STDOUT:\n{cc_proc.stdout}\nSTDERR:\n{cc_proc.stderr}"
        )

    wrapper_path = out_dir / f"{spec.module_name}_ffi.py"
    wrapper_path.write_text(generate_python_wrapper(spec, lib_filename), encoding="utf-8")

    return BuiltFFILibrary(
        module_name=spec.module_name,
        so_path=so_path,
        wrapper_path=wrapper_path,
        c_shim_path=shim_path,
        lean_export_path=lean_export_path,
        init_symbol=init_symbol,
    )


# ---------------------------------------------------------------------------
# Built-in preset exporting all 6 verified Phase 1 benchmarks (`lean/FFI/Exports.lean`)
# ---------------------------------------------------------------------------

BENCHMARKS_FFI_SPEC = FFIModuleSpec(
    module_name="verleank_benchmarks",
    lean_module="FFI.Exports",
    lean_imports=(
        "Benchmarks.ISqrt.Impl",
        "Benchmarks.BinarySearch.Impl",
        "Benchmarks.Sort.Impl",
        "Benchmarks.PrefixSums.Impl",
        "Benchmarks.PyDivIndexing.Spec",
        "Benchmarks.PyDivIndexing.Impl",
        "Benchmarks.PyDivIndexing.Proof",
        "Benchmarks.GraphReachability.Spec",
        "Benchmarks.GraphReachability.Impl",
    ),
    uses_pycompat=True,
    funcs=(
        FFIFuncSpec(
            py_name="isqrt",
            lean_fn="Benchmarks.ISqrt.isqrtImpl",
            params=(("n", "nat"),),
            ret_type="nat",
            c_export_name="verleank_isqrt",
            doc="Verified O(log n) floor integer square root.",
        ),
        FFIFuncSpec(
            py_name="binary_search",
            lean_fn="Benchmarks.BinarySearch.binarySearchImpl",
            params=(("a", "list[int]"), ("target", "int")),
            ret_type="Optional[nat]",
            c_export_name="verleank_binary_search",
            doc="Verified O(log n) lower-bound binary search on a sorted list.",
        ),
        FFIFuncSpec(
            py_name="sort",
            lean_fn="Benchmarks.Sort.sortImpl",
            params=(("a", "list[int]"),),
            ret_type="list[int]",
            c_export_name="verleank_sort",
            doc="Verified in-place Perceus array sort satisfying Sorted and Perm.",
        ),
        FFIFuncSpec(
            py_name="prefix_sums",
            lean_fn="Benchmarks.PrefixSums.prefixSumsImpl",
            params=(("a", "list[int]"),),
            ret_type="list[int]",
            c_export_name="verleank_prefix_sums",
            doc="Verified O(n) running prefix sums.",
        ),
        FFIFuncSpec(
            py_name="max_window_sum",
            lean_fn="Benchmarks.PrefixSums.maxWindowSumImpl",
            params=(("a", "list[int]"), ("k", "nat")),
            ret_type="Optional[int]",
            c_export_name="verleank_max_window_sum",
            doc="Verified O(n) sliding-window maximum sum over windows of length k.",
        ),
        FFIFuncSpec(
            py_name="py_transform",
            lean_fn="FFI.Exports.verleankPyTransform",
            params=(("xs", "list[int]"), ("d", "int")),
            ret_type="list[int]",
            fallible=True,
            c_export_name="verleank_py_transform",
            doc="Verified UInt64-accelerated transform_with_tail with exact Python IndexError/ZeroDivisionError parity.",
        ),
        FFIFuncSpec(
            py_name="reach",
            lean_fn="Benchmarks.GraphReachability.reachImpl",
            params=(("g", "Graph"), ("src", "nat"), ("dst", "nat")),
            ret_type="bool",
            c_export_name="verleank_reach",
            doc="Verified O(V + E) DFS reachability over directed graphs.",
        ),
    ),
)
