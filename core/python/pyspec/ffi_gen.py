"""Minimal single-`bytes` CPython C-API (`<Python.h>`) FFI exporter and extension builder.

Automates the final stage of verleank (Phase 4 + Generic Binary ADT FFI):
1. `generate_lean_exports`: emits Lean 4.36.0 `@[export <sym>]` `ByteArray -> ByteArray`
   wrappers backed by the kernel-verified binary codec in `FFI.Codec`, including total
   zero-`partial` binary encoders/decoders for arbitrary records, tagged sums, tuples,
   lists, options, and recursive ADTs.
2. `generate_c_shim`: emits a tiny `METH_O` CPython C-API (`<Python.h>`) extension built
   over the ~45-line `core/lean/FFI/verleank_runtime.h` (`PyBytes <-> Lean ByteArray`).
3. `generate_python_wrapper`: emits a self-contained, strictly typed (`ty`-clean) Python
   facade with binary wire encoding/decoding (fast `struct` packed 64-bit array path +
   lossless arbitrary-precision `int`/`nat` bignums + NUL-preserving UTF-8 strings +
   generic frozen dataclass / tagged-union ADT codecs).
4. `build_shared_library`: runs `lake build`, discovers transitive project `.c` IR files,
   compiles and links the native CPython extension with RPATH to Lean's shared runtime,
   and writes the typed Python facade ready for direct `verleank.pbt` binary verification.
"""

from __future__ import annotations

import importlib.util
import platform
import re
import shutil
import subprocess
import sys
import sysconfig
import tomllib
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import TYPE_CHECKING, Literal, TypeAlias

if TYPE_CHECKING:
    from pyspec.transpiler_core import PyDataDecl, PyType

REPO_ROOT = Path(__file__).resolve().parent.parent.parent.parent
LEAN_DIR = REPO_ROOT / "core" / "lean"
FFI_RUNTIME_DIR = LEAN_DIR / "FFI"

FFIType: TypeAlias = str

_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")
_INIT_SYM_RE = re.compile(r"LEAN_EXPORT\s+lean_object\s*\*\s*(initialize_[A-Za-z0-9_]+)\s*\(")


class FFIBuildError(Exception):
    """Raised when compiling or linking a Lean FFI shared library fails."""


@dataclass(frozen=True)
class FFICtorSpec:
    """One constructor of a record (`is_sum=False`) or tagged sum (`is_sum=True`)."""

    name: str
    fields: tuple[tuple[str, FFIType], ...] = ()


@dataclass(frozen=True)
class FFIAdtSpec:
    """Algebraic data type marshaled across the binary FFI boundary."""

    name: str
    is_sum: bool
    constructors: tuple[FFICtorSpec, ...]
    lean_name: str = ""

    @property
    def lean_type_name(self) -> str:
        return self.lean_name or self.name


@dataclass(frozen=True)
class FFIFuncSpec:
    """Typed signature of a single pure total Lean function exported to C and Python."""

    py_name: str
    lean_fn: str
    params: tuple[tuple[str, FFIType], ...]
    ret_type: FFIType
    c_export_name: str = ""
    doc: str = ""
    pre_check_fn: str = ""
    pre_assumption_fn: str = ""
    py_pre_check: bool = False
    py_pre_expr: str = ""
    sound_spec_kind: Literal["none", "post", "eq_spec"] = "none"
    sound_spec_fn: str = ""
    sound_proof_thm: str = ""
    sound_pre_bridge: str = ""
    sound_pre_bridge_kind: Literal["none", "iff", "imp"] = "none"

    @property
    def export_symbol(self) -> str:
        return self.c_export_name or f"verleank_{self.py_name}"


@dataclass(frozen=True)
class FFIModuleSpec:
    """Full FFI export bundle describing a Lean module, C shim, and Python wrapper."""

    module_name: str
    lean_module: str
    lean_imports: tuple[str, ...]
    funcs: tuple[FFIFuncSpec, ...]
    adts: tuple[FFIAdtSpec, ...] = ()
    py_types_module: str = ""
    py_spec_relpath: str = ""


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
        """Dynamically import the generated Python C-API facade."""
        mod_key = f"_verleank_ffi_{self.module_name}_{abs(hash(str(self.wrapper_path)))}"
        spec = importlib.util.spec_from_file_location(mod_key, self.wrapper_path)
        if spec is None or spec.loader is None:
            raise FFIBuildError(f"Unable to load generated wrapper: {self.wrapper_path}")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_key] = mod
        spec.loader.exec_module(mod)
        return mod


# ---------------------------------------------------------------------------
# Compositional binary wire-type AST & parser (Python + Lean type syntax)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _WPrim:
    kind: Literal["int", "nat", "bool", "str", "unit"]


@dataclass(frozen=True)
class _WList:
    elem: _WireType


@dataclass(frozen=True)
class _WOption:
    elem: _WireType


@dataclass(frozen=True)
class _WTuple:
    items: tuple[_WireType, ...]


@dataclass(frozen=True)
class _WGraph:
    pass


@dataclass(frozen=True)
class _WAdt:
    name: str


_WireType: TypeAlias = _WPrim | _WList | _WOption | _WTuple | _WGraph | _WAdt


def _pytype_to_ffi_str(ty: PyType) -> str:
    """Convert a `PyIR` `PyType` into a canonical FFI type expression string."""
    from pyspec.transpiler_core import (
        PTBool,
        PTInt,
        PTList,
        PTNamed,
        PTOption,
        PTPair,
        PTProp,
        PTStr,
        PTUnit,
    )

    if isinstance(ty, PTInt):
        return "int"
    if isinstance(ty, PTBool):
        return "bool"
    if isinstance(ty, PTStr):
        return "str"
    if isinstance(ty, PTUnit):
        return "None"
    if isinstance(ty, PTList):
        return f"list[{_pytype_to_ffi_str(ty.elem)}]"
    if isinstance(ty, PTOption):
        return f"Optional[{_pytype_to_ffi_str(ty.elem)}]"
    if isinstance(ty, PTNamed):
        return ty.name
    if isinstance(ty, PTPair):
        items: list[str] = [_pytype_to_ffi_str(ty.left)]
        cur: PyType = ty.right
        while isinstance(cur, PTPair):
            items.append(_pytype_to_ffi_str(cur.left))
            cur = cur.right
        items.append(_pytype_to_ffi_str(cur))
        return "tuple[" + ", ".join(items) + "]"
    if isinstance(ty, PTProp):
        return "Prop"
    raise FFIBuildError(f"Unsupported PyType in ADT declaration: {ty!r}")


def ffi_adts_from_py_data(
    data: Sequence[PyDataDecl], *, lean_namespace: str = ""
) -> tuple[FFIAdtSpec, ...]:
    """Convert `PyDataDecl`s (from `ast_lower` / `transpiler_core`) into `FFIAdtSpec`s."""
    prefix = f"{lean_namespace}." if lean_namespace else ""
    out: list[FFIAdtSpec] = []
    for decl in data:
        ctors = tuple(
            FFICtorSpec(
                name=c.name,
                fields=tuple((f.name, _pytype_to_ffi_str(f.ty)) for f in c.fields),
            )
            for c in decl.constructors
        )
        out.append(
            FFIAdtSpec(
                name=decl.name,
                is_sum=decl.is_sum,
                constructors=ctors,
                lean_name=f"{prefix}{decl.name}",
            )
        )
    return tuple(out)


def _strip_outer_parens(s: str) -> str:
    text = s.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        wraps = True
        for idx, ch in enumerate(text):
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
                if depth == 0 and idx < len(text) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            text = text[1:-1].strip()
        else:
            break
    return text


def _split_top_level(text: str, sep: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(text)
    sep_len = len(sep)
    while i < n:
        ch = text[i]
        if ch in "([":
            depth += 1
            i += 1
        elif ch in ")]":
            depth -= 1
            i += 1
        elif depth == 0 and text[i : i + sep_len] == sep:
            parts.append(text[start:i].strip())
            i += sep_len
            start = i
        else:
            i += 1
    parts.append(text[start:].strip())
    return parts


def _build_adt_map(adts: Sequence[FFIAdtSpec]) -> dict[str, FFIAdtSpec]:
    adt_map: dict[str, FFIAdtSpec] = {}
    for adt in adts:
        if adt.name in adt_map:
            raise FFIBuildError(f"Duplicate FFI ADT declaration `{adt.name}`.")
        if adt.is_sum:
            if not (1 <= len(adt.constructors) <= 255):
                raise FFIBuildError(
                    f"Sum ADT `{adt.name}` must have 1..255 constructors, got {len(adt.constructors)}."
                )
        elif len(adt.constructors) != 1:
            raise FFIBuildError(
                f"Record ADT `{adt.name}` must have exactly 1 constructor, got {len(adt.constructors)}."
            )
        adt_map[adt.name] = adt
    return adt_map


def _resolve_adt_name(raw: str, adt_map: Mapping[str, FFIAdtSpec]) -> str | None:
    if raw in adt_map:
        return raw
    for name, adt in adt_map.items():
        if raw == adt.lean_type_name:
            return name
    if "." in raw:
        short = raw.rsplit(".", 1)[-1]
        if short in adt_map:
            return short
    return None


# Maximum nesting depth of recursive ADT values accepted by generated Lean decoders.
FFI_MAX_ADT_DEPTH = 1000


def _option_wire(elem: _WireType, raw: str) -> _WireType:
    """`Option elem`, rejecting element types whose `none`/`some` Python's single `None` cannot separate."""
    if isinstance(elem, _WOption) or elem == _WPrim("unit"):
        raise FFIBuildError(
            f"FFI type `{raw}` nests `Option` inside `Option` (or wraps `Unit`): Python's `None` cannot "
            "distinguish `none` from `some none` / `some ()`; use a tagged sum ADT instead."
        )
    return _WOption(elem)


def parse_ffi_type(raw: str, adt_map: Mapping[str, FFIAdtSpec] | None = None) -> _WireType:
    """Parse a Python or Lean FFI type expression into a compositional `_WireType`."""
    adts = adt_map or {}
    text = _strip_outer_parens(raw)
    if not text:
        raise FFIBuildError("Empty FFI type expression.")

    # Python union optional: `T | None` or `None | T`
    bar_parts = _split_top_level(text, "|")
    if len(bar_parts) > 1:
        if len(bar_parts) == 2 and "None" in bar_parts:
            other = bar_parts[0] if bar_parts[1] == "None" else bar_parts[1]
            return _option_wire(parse_ffi_type(other, adts), raw)
        raise FFIBuildError(
            f"Unsupported union type `{raw}` in FFI; declare named tagged sums via `FFIAdtSpec`."
        )

    # Lean product syntax: `A × B × C`
    prod_parts = _split_top_level(text, "×")
    if len(prod_parts) > 1:
        return _WTuple(tuple(parse_ffi_type(p, adts) for p in prod_parts))

    # Python subscript constructors: `list[T]`, `Optional[T]`, `tuple[T1, T2, ...]`
    bracket_idx = text.find("[")
    if bracket_idx > 0 and text.endswith("]"):
        # Verify the opening `[` matches the final `]`
        depth = 0
        matches_end = True
        for idx in range(bracket_idx, len(text)):
            if text[idx] in "([":
                depth += 1
            elif text[idx] in ")]":
                depth -= 1
                if depth == 0 and idx < len(text) - 1:
                    matches_end = False
                    break
        if matches_end and depth == 0:
            head = text[:bracket_idx].strip()
            inner = text[bracket_idx + 1 : -1].strip()
            if head in ("list", "Sequence"):
                return _WList(parse_ffi_type(inner, adts))
            if head == "Optional":
                return _option_wire(parse_ffi_type(inner, adts), raw)
            if head == "tuple":
                if inner == "()":
                    return _WPrim("unit")
                elem_strs = _split_top_level(inner, ",")
                if len(elem_strs) < 2:
                    raise FFIBuildError(
                        f"Tuple type `{raw}` must have at least 2 elements (or `tuple[()]`)."
                    )
                return _WTuple(tuple(parse_ffi_type(e, adts) for e in elem_strs))
            raise FFIBuildError(f"Unsupported generic container `{head}[...]` in FFI type `{raw}`.")

    # Lean application constructors: `Array T`, `Option T`
    if text.startswith("Array ") or text.startswith("Array\t"):
        return _WList(parse_ffi_type(text[5:].strip(), adts))
    if text.startswith("Option ") or text.startswith("Option\t"):
        return _option_wire(parse_ffi_type(text[6:].strip(), adts), raw)

    # Named user ADTs take precedence over legacy built-in `Graph`
    resolved_adt = _resolve_adt_name(text, adts)
    if resolved_adt is not None:
        return _WAdt(resolved_adt)

    if text in ("int", "Int"):
        return _WPrim("int")
    if text in ("nat", "Nat"):
        return _WPrim("nat")
    if text in ("bool", "Bool"):
        return _WPrim("bool")
    if text in ("str", "String"):
        return _WPrim("str")
    if text in ("None", "Unit", "unit"):
        return _WPrim("unit")
    if text == "Graph":
        return _WGraph()

    raise FFIBuildError(f"Unsupported FFI type `{raw}`.")


def is_supported_ffi_type(raw: str, adts: Sequence[FFIAdtSpec] = ()) -> bool:
    """Return True iff `raw` parses as a valid FFI wire type given `adts`."""
    try:
        adt_map = _build_adt_map(adts)
        parse_ffi_type(raw, adt_map)
        return True
    except FFIBuildError:
        return False


def _collect_adt_refs(wt: _WireType, out: list[str]) -> None:
    if isinstance(wt, _WAdt):
        if wt.name not in out:
            out.append(wt.name)
    elif isinstance(wt, (_WList, _WOption)):
        _collect_adt_refs(wt.elem, out)
    elif isinstance(wt, _WTuple):
        for item in wt.items:
            _collect_adt_refs(item, out)


def _mentions_any(wt: _WireType, names: frozenset[str]) -> bool:
    if isinstance(wt, _WAdt):
        return wt.name in names
    if isinstance(wt, (_WList, _WOption)):
        return _mentions_any(wt.elem, names)
    if isinstance(wt, _WTuple):
        return any(_mentions_any(item, names) for item in wt.items)
    return False


def _closure_and_sccs(
    roots: Sequence[str],
    adt_map: Mapping[str, FFIAdtSpec],
    parsed_fields: Mapping[str, tuple[tuple[str, tuple[tuple[str, _WireType], ...]], ...]],
) -> tuple[list[str], list[tuple[list[str], bool]]]:
    """Compute transitive ADT closure and dependency-ordered SCCs `(members, is_recursive)`."""
    closure: list[str] = []
    deps: dict[str, list[str]] = {}

    def _visit(name: str) -> None:
        if name in deps:
            return
        cur_deps: list[str] = []
        deps[name] = cur_deps
        for _, fields in parsed_fields[name]:
            for _, fwt in fields:
                _collect_adt_refs(fwt, cur_deps)
        for d in cur_deps:
            _visit(d)
        closure.append(name)

    for r in roots:
        _visit(r)

    # Tarjan's SCC over `closure` yields components in reverse topological order (dependencies first).
    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    sccs: list[tuple[list[str], bool]] = []

    def _strongconnect(v: str) -> None:
        nonlocal index_counter
        indices[v] = index_counter
        lowlink[v] = index_counter
        index_counter += 1
        stack.append(v)
        on_stack.add(v)

        for w in deps[v]:
            if w not in indices:
                _strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])

        if lowlink[v] == indices[v]:
            comp: list[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            comp.reverse()
            is_rec = len(comp) > 1 or (comp[0] in deps[comp[0]])
            sccs.append((comp, is_rec))

    for node in closure:
        if node not in indices:
            _strongconnect(node)

    return closure, sccs


def _parse_module_types(
    spec: FFIModuleSpec,
) -> tuple[
    dict[str, FFIAdtSpec],
    dict[str, tuple[tuple[str, tuple[tuple[str, _WireType], ...]], ...]],
    list[tuple[list[tuple[str, _WireType]], _WireType]],
]:
    adt_map = _build_adt_map(spec.adts)

    parsed_funcs: list[tuple[list[tuple[str, _WireType]], _WireType]] = []
    encode_roots: list[str] = []
    decode_roots: list[str] = []
    for fn in spec.funcs:
        p_wts = [(pname, parse_ffi_type(pty, adt_map)) for pname, pty in fn.params]
        r_wt = parse_ffi_type(fn.ret_type, adt_map)
        parsed_funcs.append((p_wts, r_wt))
        for _, wt in p_wts:
            _collect_adt_refs(wt, encode_roots)
        _collect_adt_refs(r_wt, decode_roots)

    # Parse ADT fields lazily for reachable ADTs so unreferenced `Prop` types don't break FFI.
    parsed_fields: dict[str, tuple[tuple[str, tuple[tuple[str, _WireType], ...]], ...]] = {}
    queue: list[str] = [*encode_roots, *decode_roots]
    idx = 0
    while idx < len(queue):
        name = queue[idx]
        idx += 1
        if name in parsed_fields:
            continue
        adt = adt_map[name]
        ctors_parsed: list[tuple[str, tuple[tuple[str, _WireType], ...]]] = []
        for ctor in adt.constructors:
            f_parsed = tuple((fname, parse_ffi_type(fty, adt_map)) for fname, fty in ctor.fields)
            ctors_parsed.append((ctor.name, f_parsed))
            for _, fwt in f_parsed:
                _collect_adt_refs(fwt, queue)
        parsed_fields[name] = tuple(ctors_parsed)

    return adt_map, parsed_fields, parsed_funcs


# ---------------------------------------------------------------------------
# Extension naming & platform helpers
# ---------------------------------------------------------------------------


def extension_module_name(module_name: str) -> str:
    """Return the CPython C-API extension module name (`PyInit_<name>`) for `module_name`."""
    safe = re.sub(r"[^A-Za-z0-9_]", "_", module_name)
    return f"_{safe}_capi"


def extension_filename(module_name: str) -> str:
    """Return the platform-native CPython extension filename for `module_name`."""
    ext_suffix = sysconfig.get_config_var("EXT_SUFFIX")
    if not isinstance(ext_suffix, str) or not ext_suffix:
        ext_suffix = ".so"
    return f"{extension_module_name(module_name)}{ext_suffix}"


def _get_python_include_dir() -> Path:
    """Locate CPython's `<Python.h>` include directory for compiling native extensions."""
    inc = sysconfig.get_path("include")
    if not inc:
        raise FFIBuildError("Could not locate Python C-API include directory (`Python.h`).")
    inc_path = Path(inc)
    if not (inc_path / "Python.h").is_file():
        raise FFIBuildError(
            f"Python C-API header `Python.h` not found in {inc_path}. "
            "Install Python development headers (e.g. `python3-dev`)."
        )
    return inc_path


def _c_escape(text: str) -> str:
    return (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )


# ---------------------------------------------------------------------------
# 1. Lean `@[export]` single-`bytes` wrapper & binary ADT codec generator
# ---------------------------------------------------------------------------


def _lean_wrap_arg(expr: str) -> str:
    return f"({expr})" if (" " in expr or "×" in expr) else expr


def _lean_type_str(wt: _WireType, adt_map: Mapping[str, FFIAdtSpec]) -> str:
    if isinstance(wt, _WPrim):
        return {
            "int": "Int",
            "nat": "Nat",
            "bool": "Bool",
            "str": "String",
            "unit": "Unit",
        }[wt.kind]
    if isinstance(wt, _WGraph):
        return "Array (Array Nat)"
    if isinstance(wt, _WAdt):
        return adt_map[wt.name].lean_type_name
    if isinstance(wt, _WList):
        inner = _lean_type_str(wt.elem, adt_map)
        return f"Array {_lean_wrap_arg(inner)}"
    if isinstance(wt, _WOption):
        inner = _lean_type_str(wt.elem, adt_map)
        return f"Option {_lean_wrap_arg(inner)}"
    # Right-nested Lean `Prod` (`A × B × C`)
    parts = [_lean_wrap_arg(_lean_type_str(it, adt_map)) for it in wt.items]
    return " × ".join(parts)


def _lean_enc_fn(wt: _WireType) -> str:
    if isinstance(wt, _WPrim):
        return {
            "int": "FFI.Codec.encInt",
            "nat": "FFI.Codec.encNat",
            "bool": "FFI.Codec.encBool",
            "str": "FFI.Codec.encString",
            "unit": "FFI.Codec.encUnit",
        }[wt.kind]
    if isinstance(wt, _WGraph):
        return "FFI.Codec.encGraph"
    if isinstance(wt, _WAdt):
        return f"enc_{wt.name}"
    if isinstance(wt, _WList):
        if isinstance(wt.elem, _WPrim) and wt.elem.kind == "int":
            return "FFI.Codec.encArrayInt"
        if isinstance(wt.elem, _WPrim) and wt.elem.kind == "nat":
            return "FFI.Codec.encArrayNat"
        return f"FFI.Codec.encArray {_lean_wrap_arg(_lean_enc_fn(wt.elem))}"
    if isinstance(wt, _WOption):
        return f"FFI.Codec.encOption {_lean_wrap_arg(_lean_enc_fn(wt.elem))}"
    acc = _lean_enc_fn(wt.items[-1])
    for item in reversed(wt.items[:-1]):
        acc = f"FFI.Codec.encProd {_lean_wrap_arg(_lean_enc_fn(item))} {_lean_wrap_arg(acc)}"
    return acc


def _lean_dec_fn(wt: _WireType, fuel_scc: frozenset[str] = frozenset()) -> str:
    if isinstance(wt, _WPrim):
        return {
            "int": "FFI.Codec.decInt",
            "nat": "FFI.Codec.decNat",
            "bool": "FFI.Codec.decBool",
            "str": "FFI.Codec.decString",
            "unit": "FFI.Codec.decUnit",
        }[wt.kind]
    if isinstance(wt, _WGraph):
        return "FFI.Codec.decGraph"
    if isinstance(wt, _WAdt):
        if wt.name in fuel_scc:
            return f"dec_{wt.name}_go fuel"
        return f"dec_{wt.name}"
    if isinstance(wt, _WList):
        if isinstance(wt.elem, _WPrim) and wt.elem.kind == "int":
            return "FFI.Codec.decArrayInt"
        if isinstance(wt.elem, _WPrim) and wt.elem.kind == "nat":
            return "FFI.Codec.decArrayNat"
        return f"FFI.Codec.decArray {_lean_wrap_arg(_lean_dec_fn(wt.elem, fuel_scc))}"
    if isinstance(wt, _WOption):
        return f"FFI.Codec.decOption {_lean_wrap_arg(_lean_dec_fn(wt.elem, fuel_scc))}"
    acc = _lean_dec_fn(wt.items[-1], fuel_scc)
    for item in reversed(wt.items[:-1]):
        acc = f"FFI.Codec.decProd {_lean_wrap_arg(_lean_dec_fn(item, fuel_scc))} {_lean_wrap_arg(acc)}"
    return acc


def _lean_record_ctor(adt: FFIAdtSpec) -> str:
    cname = adt.constructors[0].name
    if cname in (adt.name, "mk"):
        return f"{adt.lean_type_name}.mk"
    return f"{adt.lean_type_name}.{cname}"


def _lean_record_pat_ctor(adt: FFIAdtSpec) -> str:
    cname = adt.constructors[0].name
    if cname in (adt.name, "mk"):
        return ".mk"
    return f".{cname}"


def _emit_lean_enc_value(
    wt: _WireType,
    val_expr: str,
    scc_set: frozenset[str],
    depth: int,
    indent: str,
) -> list[str]:
    """Emit a Lean expression updating `acc : ByteArray` with encoded `val_expr : wt`."""
    if not scc_set or not _mentions_any(wt, scc_set):
        fn = _lean_enc_fn(wt)
        return [f"{indent}{_lean_wrap_arg(fn)} acc {val_expr}"]

    if isinstance(wt, _WAdt):
        return [f"{indent}enc_{wt.name} acc {val_expr}"]

    if isinstance(wt, _WList):
        xv = f"_x{depth}"
        hxv = f"_hx{depth}"
        body = _emit_lean_enc_value(wt.elem, xv, scc_set, depth + 1, indent + "  ")
        lines = [
            f"{indent}({val_expr}).attach.foldl (fun acc ⟨{xv}, {hxv}⟩ =>",
            f"{indent}  have _ : sizeOf {xv} < sizeOf ({val_expr}) := Array.sizeOf_lt_of_mem {hxv}",
            *body,
        ]
        lines[-1] = lines[-1] + f") (FFI.Codec.encU32 acc ({val_expr}).size)"
        return lines

    if isinstance(wt, _WOption):
        xv = f"_x{depth}"
        body = _emit_lean_enc_value(wt.elem, xv, scc_set, depth + 1, indent + "  ")
        return [
            f"{indent}match {val_expr} with",
            f"{indent}| none => acc.push 0",
            f"{indent}| some {xv} =>",
            f"{indent}  let acc := acc.push 1",
            *body,
        ]

    if isinstance(wt, _WTuple):
        a = f"_a{depth}"
        b = f"_b{depth}"
        tail_wt: _WireType = wt.items[1] if len(wt.items) == 2 else _WTuple(wt.items[1:])
        head_lines = _emit_lean_enc_value(wt.items[0], a, scc_set, depth + 1, indent + "    ")
        tail_lines = _emit_lean_enc_value(tail_wt, b, scc_set, depth + 1, indent + "  ")
        if len(head_lines) == 1:
            let_head = [f"{indent}  let acc := {head_lines[0].strip()}"]
        else:
            let_head = [f"{indent}  let acc :=", *head_lines]
        return [
            f"{indent}match {val_expr} with",
            f"{indent}| ({a}, {b}) =>",
            *let_head,
            *tail_lines,
        ]

    fn = _lean_enc_fn(wt)
    return [f"{indent}{_lean_wrap_arg(fn)} acc {val_expr}"]


def _emit_lean_enc_fields(
    fields: tuple[tuple[str, _WireType], ...],
    init_acc_expr: str,
    scc_set: frozenset[str],
    indent: str,
) -> list[str]:
    if not fields:
        return [f"{indent}{init_acc_expr}"]
    lines: list[str] = []
    if init_acc_expr != "acc":
        lines.append(f"{indent}let acc := {init_acc_expr}")
    for idx, (_, fwt) in enumerate(fields):
        fvar = f"f{idx}"
        is_last = idx == len(fields) - 1
        expr_lines = _emit_lean_enc_value(
            fwt, fvar, scc_set, 0, indent if is_last else indent + "  "
        )
        if is_last:
            lines.extend(expr_lines)
        elif len(expr_lines) == 1:
            lines.append(f"{indent}let acc := {expr_lines[0].strip()}")
        else:
            lines.append(f"{indent}let acc :=")
            lines.extend(expr_lines)
    return lines


def _emit_lean_enc_scc(
    scc: list[str],
    is_rec: bool,
    adt_map: Mapping[str, FFIAdtSpec],
    parsed_fields: Mapping[str, tuple[tuple[str, tuple[tuple[str, _WireType], ...]], ...]],
) -> list[str]:
    scc_set = frozenset(scc) if is_rec else frozenset()
    lines: list[str] = []
    use_mutual = is_rec and len(scc) > 1
    if use_mutual:
        lines.append("mutual")
    for name in scc:
        adt = adt_map[name]
        ctors = parsed_fields[name]
        lines.append(f"def enc_{name} (acc : ByteArray) (v : {adt.lean_type_name}) : ByteArray :=")
        lines.append("  match v with")
        if not adt.is_sum:
            _, fields = ctors[0]
            fvars = " ".join(f"f{i}" for i in range(len(fields)))
            pat = f"{_lean_record_pat_ctor(adt)} {fvars}".strip()
            lines.append(f"  | {pat} =>")
            lines.extend(_emit_lean_enc_fields(fields, "acc", scc_set, "    "))
        else:
            for tag, (cname, fields) in enumerate(ctors):
                fvars = " ".join(f"f{i}" for i in range(len(fields)))
                pat = f".{cname} {fvars}".strip()
                if not fields:
                    lines.append(f"  | {pat} => acc.push {tag}")
                else:
                    lines.append(f"  | {pat} =>")
                    lines.extend(_emit_lean_enc_fields(fields, f"acc.push {tag}", scc_set, "    "))
        if is_rec:
            lines.append("termination_by sizeOf v")
            lines.append("decreasing_by")
            lines.append("  all_goals first")
            lines.append("    | (decreasing_trivial; done)")
            lines.append("    | (simp_wf; simp +arith at *; omega)")
        lines.append("")
    if use_mutual:
        lines.append("end")
        lines.append("")
    return lines


def _emit_lean_dec_ctor_body(
    ctor_expr: str,
    fields: tuple[tuple[str, _WireType], ...],
    fuel_scc: frozenset[str],
    indent: str,
) -> list[str]:
    if not fields:
        return [f"{indent}pure ({ctor_expr}, c)"]
    lines: list[str] = []
    for idx, (_, fwt) in enumerate(fields):
        dec = _lean_dec_fn(fwt, fuel_scc)
        lines.append(f"{indent}let (f{idx}, c) ← {_lean_wrap_arg(dec)} c")
    fvars = " ".join(f"f{i}" for i in range(len(fields)))
    lines.append(f"{indent}pure ({ctor_expr} {fvars}, c)")
    return lines


def _emit_lean_dec_sum_branches(
    lean_type_name: str,
    ctors: tuple[tuple[str, tuple[tuple[str, _WireType], ...]], ...],
    fuel_scc: frozenset[str],
    indent: str,
) -> list[str]:
    """Emit `if tag == 0 then ... else if tag == 1 then ... else none` (avoids O(n^2) UInt8 match splitters)."""
    lines: list[str] = []
    for tag, (cname, fields) in enumerate(ctors):
        kw = "if" if tag == 0 else "else if"
        ctor_expr = f"{lean_type_name}.{cname}"
        lines.append(f"{indent}{kw} tag == {tag} then")
        lines.extend(_emit_lean_dec_ctor_body(ctor_expr, fields, fuel_scc, indent + "  "))
    lines.append(f"{indent}else")
    lines.append(f"{indent}  none")
    return lines


def _emit_lean_dec_scc(
    scc: list[str],
    is_rec: bool,
    adt_map: Mapping[str, FFIAdtSpec],
    parsed_fields: Mapping[str, tuple[tuple[str, tuple[tuple[str, _WireType], ...]], ...]],
) -> list[str]:
    lines: list[str] = []
    if not is_rec:
        name = scc[0]
        adt = adt_map[name]
        ctors = parsed_fields[name]
        lines.append(
            f"def dec_{name} (c : FFI.Codec.Cursor) : Option ({adt.lean_type_name} × FFI.Codec.Cursor) := do"
        )
        if not adt.is_sum:
            _, fields = ctors[0]
            lines.extend(_emit_lean_dec_ctor_body(_lean_record_ctor(adt), fields, frozenset(), "  "))
        else:
            lines.append("  let (tag, c) ← FFI.Codec.decByte c")
            lines.extend(_emit_lean_dec_sum_branches(adt.lean_type_name, ctors, frozenset(), "  "))
        lines.append("")
        return lines

    fuel_scc = frozenset(scc)
    use_mutual = len(scc) > 1
    if use_mutual:
        lines.append("mutual")
    for name in scc:
        adt = adt_map[name]
        ctors = parsed_fields[name]
        lines.append(
            f"def dec_{name}_go : Nat → FFI.Codec.Cursor → Option ({adt.lean_type_name} × FFI.Codec.Cursor)"
        )
        lines.append("  | 0, _ => none")
        lines.append("  | fuel + 1, c => do")
        if not adt.is_sum:
            _, fields = ctors[0]
            lines.extend(_emit_lean_dec_ctor_body(_lean_record_ctor(adt), fields, fuel_scc, "    "))
        else:
            lines.append("    let (tag, c) ← FFI.Codec.decByte c")
            lines.extend(_emit_lean_dec_sum_branches(adt.lean_type_name, ctors, fuel_scc, "    "))
        lines.append("")
    if use_mutual:
        lines.append("end")
        lines.append("")
    # `fuel` bounds the nesting depth of recursive values (each recursive call consumes one unit and
    # one wire byte). It is additionally capped at `FFI_MAX_ADT_DEPTH` so a crafted request cannot
    # recurse deep enough to overflow the native C stack; deeper values are a protocol error.
    remaining = f"(min (c.buf.size - c.pos + 1) {FFI_MAX_ADT_DEPTH})"
    fuel_expr = remaining if len(scc) == 1 else f"({remaining} * {len(scc)})"
    for name in scc:
        adt = adt_map[name]
        lines.append(
            f"def dec_{name} (c : FFI.Codec.Cursor) : Option ({adt.lean_type_name} × FFI.Codec.Cursor) :="
        )
        lines.append(f"  dec_{name}_go {fuel_expr} c")
        lines.append("")
    return lines


def _lean_prod_type(types: Sequence[str]) -> str:
    if not types:
        return "Unit"
    if len(types) == 1:
        return types[0]
    return " × ".join(_lean_wrap_arg(t) for t in types)


def _lean_tuple_pat(names: Sequence[str]) -> str:
    if not names:
        return "()"
    if len(names) == 1:
        return names[0]
    return "(" + ", ".join(names) + ")"


def _lean_rcases_pat(names: Sequence[str]) -> str:
    return "⟨" + ", ".join(names) + "⟩"


def generate_lean_exports(spec: FFIModuleSpec) -> str:
    """Generate a Lean 4.36.0 module exporting functions via `ByteArray -> ByteArray`.

    Emits total, zero-`partial` binary ADT codecs for all user ADTs reachable from
    `spec.funcs`. Preconditions are the caller's responsibility and are not checked
    inside Lean (the Python wrapper can check them, off by default): when `sound_proof_thm` and `sound_spec_kind` are set,
    a kernel-checked `export_<name>_sound` theorem is emitted proving every `ok`
    response satisfies the spec (assuming `pre_assumption_fn` / `pre_check_fn` as
    an implication hypothesis whenever the function has a precondition).
    """
    adt_map, parsed_fields, parsed_funcs = _parse_module_types(spec)

    dec_roots: list[str] = []
    enc_roots: list[str] = []
    for p_wts, r_wt in parsed_funcs:
        for _, wt in p_wts:
            _collect_adt_refs(wt, dec_roots)
        _collect_adt_refs(r_wt, enc_roots)

    _, dec_sccs = _closure_and_sccs(dec_roots, adt_map, parsed_fields)
    _, enc_sccs = _closure_and_sccs(enc_roots, adt_map, parsed_fields)

    lines: list[str] = ["import FFI.Codec"]
    for imp in spec.lean_imports:
        imp_line = imp if imp.startswith("import ") else f"import {imp}"
        if imp_line not in lines:
            lines.append(imp_line)
    lines.extend(["", f"namespace {spec.lean_module}", ""])

    for scc, is_rec in dec_sccs:
        lines.extend(_emit_lean_dec_scc(scc, is_rec, adt_map, parsed_fields))
    for scc, is_rec in enc_sccs:
        lines.extend(_emit_lean_enc_scc(scc, is_rec, adt_map, parsed_fields))

    for fn, (p_wts, r_wt) in zip(spec.funcs, parsed_funcs):
        n_params = len(p_wts)
        raw_vars = [f"_verleank_arg_{idx}" for idx in range(n_params)]
        raw_types = [_lean_type_str(wt, adt_map) for _, wt in p_wts]
        call_args = [
            f"⟨_verleank_arg_{idx}⟩" if isinstance(wt, _WGraph) else f"_verleank_arg_{idx}"
            for idx, (_, wt) in enumerate(p_wts)
        ]
        call_args_s = " ".join(call_args)
        decode_ty = _lean_prod_type(raw_types)
        decode_pat = _lean_tuple_pat(raw_vars)
        call_s = f"{fn.lean_fn} {call_args_s}".strip() if call_args else fn.lean_fn
        enc = _lean_wrap_arg(_lean_enc_fn(r_wt))
        enc_ok_expr = f"FFI.Codec.encOk ({enc} ByteArray.empty ({call_s}))"

        # 1. Pure total wire decoder
        lines.append(f"def decode_{fn.py_name} (req : ByteArray) : Option ({decode_ty}) := do")
        lines.append("  let _verleank_c : FFI.Codec.Cursor := ⟨req, 0⟩")
        for idx, (_, wt) in enumerate(p_wts):
            dec = _lean_wrap_arg(_lean_dec_fn(wt))
            lines.append(f"  let ({raw_vars[idx]}, _verleank_c) ← {dec} _verleank_c")
        lines.append("  FFI.Codec.ensureEOF _verleank_c")
        lines.append(f"  pure {decode_pat}")
        lines.append("")

        # 2. Exported `ByteArray -> ByteArray` entry point (no runtime precondition checks in Lean)
        eff_pre_fn = fn.pre_assumption_fn or fn.pre_check_fn
        if fn.doc:
            lines.append(f"/-- {fn.doc} -/")
        lines.append(f"@[export {fn.export_symbol}]")
        lines.append(f"def export_{fn.py_name} (req : ByteArray) : ByteArray :=")
        lines.append(f"  match decode_{fn.py_name} req with")
        lines.append('  | none => FFI.Codec.encProtocolError "verleank FFI binary decode error"')
        lines.append(f"  | some {decode_pat} =>")
        lines.append(f"      {enc_ok_expr}")
        lines.append("")

        # 3. Kernel-checked soundness theorem linking `export_<fn>` back to `<fn>_correct`
        if fn.sound_proof_thm and fn.sound_spec_kind != "none" and fn.sound_spec_fn:
            if fn.sound_spec_kind == "post":
                spec_prop = (
                    f"{fn.sound_spec_fn} {call_args_s} ({call_s})"
                    if call_args
                    else f"{fn.sound_spec_fn} ({call_s})"
                )
            else:
                ref_s = f"{fn.sound_spec_fn} {call_args_s}".strip() if call_args else fn.sound_spec_fn
                spec_prop = f"({call_s}) = ({ref_s})"

            base_thm_app = f"{fn.sound_proof_thm} {call_args_s}".strip() if call_args else fn.sound_proof_thm
            if eff_pre_fn:
                if fn.sound_pre_bridge_kind == "iff" and fn.sound_pre_bridge:
                    bridge_app = (
                        f"({fn.sound_pre_bridge} {call_args_s}).mpr hpre"
                        if call_args
                        else f"({fn.sound_pre_bridge}).mpr hpre"
                    )
                    proof_app = f"fun hpre => {base_thm_app} ({bridge_app})"
                elif fn.sound_pre_bridge_kind == "imp" and fn.sound_pre_bridge:
                    bridge_app = (
                        f"{fn.sound_pre_bridge} {call_args_s} hpre"
                        if call_args
                        else f"{fn.sound_pre_bridge} hpre"
                    )
                    proof_app = f"fun hpre => {base_thm_app} ({bridge_app})"
                else:
                    proof_app = f"fun hpre => {base_thm_app} hpre"
                pre_assume = f"{eff_pre_fn} {call_args_s}".strip() if call_args else eff_pre_fn
                body_clauses = [
                    f"decode_{fn.py_name} req = some {decode_pat}",
                    f"export_{fn.py_name} req = {enc_ok_expr}",
                    f"(({pre_assume}) → ({spec_prop}))",
                ]
            else:
                proof_app = base_thm_app
                body_clauses = [
                    f"decode_{fn.py_name} req = some {decode_pat}",
                    f"export_{fn.py_name} req = {enc_ok_expr}",
                    f"({spec_prop})",
                ]

            conj = " ∧\n      ".join(body_clauses)
            if raw_vars:
                quant = f"∃ {' '.join(raw_vars)},\n      {conj}"
            else:
                quant = conj

            lines.append(
                f"theorem export_{fn.py_name}_sound (req : ByteArray)\n"
                f"    (h_ok : FFI.Codec.respTag (export_{fn.py_name} req) = some 0) :\n"
                f"    {quant} := by"
            )
            lines.append(f"  unfold export_{fn.py_name} at h_ok ⊢")
            lines.append(f"  cases hdec : decode_{fn.py_name} req with")
            lines.append("  | none =>")
            lines.append("    simp only [hdec, FFI.Codec.respTag_encProtocolError] at h_ok")
            lines.append("    cases h_ok")
            if n_params == 0:
                lines.append("  | some _verleank_args =>")
                lines.append("    cases _verleank_args")
                witness_prefix = ""
            elif n_params == 1:
                lines.append(f"  | some {raw_vars[0]} =>")
                witness_prefix = f"{raw_vars[0]}, "
            else:
                lines.append("  | some _verleank_args =>")
                lines.append(f"    rcases _verleank_args with {_lean_rcases_pat(raw_vars)}")
                witness_prefix = ", ".join(raw_vars) + ", "
            lines.append("    rw [hdec] at h_ok")
            lines.append("    dsimp only at h_ok ⊢")
            lines.append(f"    exact ⟨{witness_prefix}rfl, rfl, {proof_app}⟩")
            lines.append("")

    lines.append(f"end {spec.lean_module}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 2. Minimal single-`bytes` CPython C-API (`<Python.h>`) extension generator
# ---------------------------------------------------------------------------


def generate_c_shim(spec: FFIModuleSpec, init_symbol: str) -> str:
    """Generate a minimal single-`bytes` CPython C-API extension for `spec`."""
    ext_name = extension_module_name(spec.module_name)
    lines: list[str] = [
        "/* Auto-generated by pyspec.ffi_gen (single-`bytes` `<Python.h>` C-API) — do not hand-edit. */",
        '#include "verleank_runtime.h"',
        "",
        f"extern lean_object *{init_symbol}(uint8_t builtin);",
    ]

    for fn in spec.funcs:
        lines.append(f"extern lean_object *{fn.export_symbol}(lean_object *);")

    lines.extend(["", "static int g_verleank_initialized = 0;", ""])

    for fn in spec.funcs:
        lines.extend(
            [
                f"static PyObject *verleank_py_{fn.py_name}(PyObject *self, PyObject *arg) {{",
                "    (void)self;",
                f"    return verleank_call_bytes({fn.export_symbol}, arg);",
                "}",
                "",
            ]
        )

    lines.append("static PyMethodDef g_verleank_methods[] = {")
    for fn in spec.funcs:
        doc_c = f'"{_c_escape(fn.doc)}"' if fn.doc else "NULL"
        lines.append(
            f'    {{"{_c_escape(fn.py_name)}", verleank_py_{fn.py_name}, METH_O, {doc_c}}},'
        )
    lines.extend(
        [
            "    {NULL, NULL, 0, NULL}",
            "};",
            "",
            "static struct PyModuleDef g_verleank_module = {",
            "    PyModuleDef_HEAD_INIT,",
            f'    "{ext_name}",',
            "    NULL,",
            "    -1,",
            "    g_verleank_methods",
            "};",
            "",
            f"PyMODINIT_FUNC PyInit_{ext_name}(void) {{",
            f"    if (verleank_init_lean_module(&g_verleank_initialized, {init_symbol}) != 0) {{",
            "        return NULL;",
            "    }",
            "    return PyModule_Create(&g_verleank_module);",
            "}",
            "",
        ]
    )
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 3. Self-contained strictly typed Python binary-codec facade generator
# ---------------------------------------------------------------------------


def _py_type_str(wt: _WireType, *, for_param: bool) -> str:
    if isinstance(wt, _WPrim):
        return {
            "int": "int",
            "nat": "int",
            "bool": "bool",
            "str": "str",
            "unit": "None",
        }[wt.kind]
    if isinstance(wt, _WGraph):
        return "Sequence[Sequence[int]] | _HasAdj" if for_param else "list[list[int]]"
    if isinstance(wt, _WAdt):
        return wt.name
    if isinstance(wt, _WList):
        inner = _py_type_str(wt.elem, for_param=for_param)
        return f"Sequence[{inner}]" if for_param else f"list[{inner}]"
    if isinstance(wt, _WOption):
        inner = _py_type_str(wt.elem, for_param=for_param)
        return f"{inner} | None"
    parts = [_py_type_str(it, for_param=for_param) for it in wt.items]
    return "tuple[" + ", ".join(parts) + "]"


def _py_uses_sequence(wt: _WireType) -> bool:
    if isinstance(wt, (_WList, _WGraph)):
        return True
    if isinstance(wt, _WOption):
        return _py_uses_sequence(wt.elem)
    if isinstance(wt, _WTuple):
        return any(_py_uses_sequence(it) for it in wt.items)
    return False


def _py_uses_graph(wt: _WireType) -> bool:
    if isinstance(wt, _WGraph):
        return True
    if isinstance(wt, (_WList, _WOption)):
        return _py_uses_graph(wt.elem)
    if isinstance(wt, _WTuple):
        return any(_py_uses_graph(it) for it in wt.items)
    return False


class _PyCodecEmitter:
    """Collects minimal primitive, container, tuple, and ADT codecs for a Python wrapper."""

    def __init__(
        self,
        spec: FFIModuleSpec,
        adt_map: Mapping[str, FFIAdtSpec],
        parsed_fields: Mapping[str, tuple[tuple[str, tuple[tuple[str, _WireType], ...]], ...]],
        parsed_funcs: Sequence[tuple[list[tuple[str, _WireType]], _WireType]],
    ) -> None:
        self.spec = spec
        self.adt_map = adt_map
        self.parsed_fields = parsed_fields
        self.parsed_funcs = parsed_funcs
        self.needed: set[str] = {"dec_str"}  # always needed for 0xFF protocol error payloads
        self.enc_helpers: dict[_WireType, str] = {}
        self.dec_helpers: dict[_WireType, str] = {}
        self.enc_helper_defs: list[tuple[str, _WireType]] = []
        self.dec_helper_defs: list[tuple[str, _WireType]] = []
        self._enc_counter = 0
        self._dec_counter = 0

        enc_roots: list[str] = []
        dec_roots: list[str] = []
        for p_wts, r_wt in parsed_funcs:
            for _, wt in p_wts:
                _collect_adt_refs(wt, enc_roots)
            _collect_adt_refs(r_wt, dec_roots)

        self.enc_adts, _ = _closure_and_sccs(enc_roots, adt_map, parsed_fields)
        self.dec_adts, _ = _closure_and_sccs(dec_roots, adt_map, parsed_fields)
        self.all_adts: list[str] = []
        for name in [*self.enc_adts, *self.dec_adts]:
            if name not in self.all_adts:
                self.all_adts.append(name)

        for p_wts, r_wt in parsed_funcs:
            for _, wt in p_wts:
                self._need_enc(wt)
            self._need_dec(r_wt)
        for name in self.enc_adts:
            for _, fields in parsed_fields[name]:
                for _, fwt in fields:
                    self._need_enc(fwt)
        for name in self.dec_adts:
            for _, fields in parsed_fields[name]:
                for _, fwt in fields:
                    self._need_dec(fwt)

    def _need_enc(self, wt: _WireType) -> None:
        if isinstance(wt, _WPrim):
            self.needed.add(f"enc_{wt.kind}")
        elif isinstance(wt, _WGraph):
            self.needed.update({"enc_nat", "enc_list_nat", "enc_graph"})
        elif isinstance(wt, _WList):
            if isinstance(wt.elem, _WPrim) and wt.elem.kind == "int":
                self.needed.update({"enc_int", "enc_list_int"})
            elif isinstance(wt.elem, _WPrim) and wt.elem.kind == "nat":
                self.needed.update({"enc_nat", "enc_list_nat"})
            else:
                self.needed.add("enc_list")
                self._need_enc(wt.elem)
                self._register_enc_helper(wt)
        elif isinstance(wt, _WOption):
            self.needed.add("enc_opt")
            self._need_enc(wt.elem)
            self._register_enc_helper(wt)
        elif isinstance(wt, _WTuple):
            for it in wt.items:
                self._need_enc(it)
            self._register_enc_helper(wt)

    def _need_dec(self, wt: _WireType) -> None:
        if isinstance(wt, _WPrim):
            self.needed.add(f"dec_{wt.kind}")
        elif isinstance(wt, _WGraph):
            self.needed.update({"dec_nat", "dec_list_nat", "dec_graph"})
        elif isinstance(wt, _WList):
            if isinstance(wt.elem, _WPrim) and wt.elem.kind == "int":
                self.needed.update({"dec_int", "dec_list_int"})
            elif isinstance(wt.elem, _WPrim) and wt.elem.kind == "nat":
                self.needed.update({"dec_nat", "dec_list_nat"})
            else:
                self.needed.add("dec_list")
                self._need_dec(wt.elem)
                self._register_dec_helper(wt)
        elif isinstance(wt, _WOption):
            self.needed.add("dec_opt")
            self._need_dec(wt.elem)
            self._register_dec_helper(wt)
        elif isinstance(wt, _WTuple):
            for it in wt.items:
                self._need_dec(it)
            self._register_dec_helper(wt)

    def _register_enc_helper(self, wt: _WireType) -> str:
        if wt in self.enc_helpers:
            return self.enc_helpers[wt]
        # Ensure inner composite helpers are registered first (dependency order)
        if isinstance(wt, (_WList, _WOption)):
            self.enc_fn_name(wt.elem)
        elif isinstance(wt, _WTuple):
            for it in wt.items:
                self.enc_fn_name(it)
        hname = f"_enc_t{self._enc_counter}"
        self._enc_counter += 1
        self.enc_helpers[wt] = hname
        self.enc_helper_defs.append((hname, wt))
        return hname

    def _register_dec_helper(self, wt: _WireType) -> str:
        if wt in self.dec_helpers:
            return self.dec_helpers[wt]
        if isinstance(wt, (_WList, _WOption)):
            self.dec_fn_name(wt.elem)
        elif isinstance(wt, _WTuple):
            for it in wt.items:
                self.dec_fn_name(it)
        hname = f"_dec_t{self._dec_counter}"
        self._dec_counter += 1
        self.dec_helpers[wt] = hname
        self.dec_helper_defs.append((hname, wt))
        return hname

    def enc_fn_name(self, wt: _WireType) -> str:
        if isinstance(wt, _WPrim):
            return f"_enc_{wt.kind}"
        if isinstance(wt, _WGraph):
            return "_enc_graph"
        if isinstance(wt, _WAdt):
            return f"_enc_{wt.name}"
        if isinstance(wt, _WList):
            if isinstance(wt.elem, _WPrim) and wt.elem.kind == "int":
                return "_enc_list_int"
            if isinstance(wt.elem, _WPrim) and wt.elem.kind == "nat":
                return "_enc_list_nat"
            return self._register_enc_helper(wt)
        return self._register_enc_helper(wt)

    def dec_fn_name(self, wt: _WireType) -> str:
        if isinstance(wt, _WPrim):
            return f"_dec_{wt.kind}"
        if isinstance(wt, _WGraph):
            return "_dec_graph"
        if isinstance(wt, _WAdt):
            return f"_dec_{wt.name}"
        if isinstance(wt, _WList):
            if isinstance(wt.elem, _WPrim) and wt.elem.kind == "int":
                return "_dec_list_int"
            if isinstance(wt.elem, _WPrim) and wt.elem.kind == "nat":
                return "_dec_list_nat"
            return self._register_dec_helper(wt)
        return self._register_dec_helper(wt)


# Shared by the Lean and Rust wrappers. The exported theorem assumes the precondition, so it is the caller's
# responsibility. The optional check turns a caller's mistake into an error instead of a meaningless result.
PY_CHECK_FLAG = """CHECK_REQUIRES: bool = False
\"\"\"Set to `True` to raise `ValueError` when a call violates `@requires`, for example while debugging.\"\"\"
"""

PY_CHECK_REQUIRES = f"""{PY_CHECK_FLAG}

def _check_requires(fn_name: str, args: tuple[Any, ...]) -> None:
    clauses = _PRE_CACHE.get(fn_name)
    if clauses is None:
        meta = getattr(getattr(_load_spec_mod(), fn_name, None), "__pyspec__", None)
        if meta is None:
            warnings.warn(
                f"`@requires` of `{{fn_name}}` is not checked: `{{fn_name}}` not found in {{_SPEC_PATH}}",
                RuntimeWarning,
                stacklevel=3,
            )
        clauses = tuple((c.predicate, c.label or "requires") for c in meta.requires) if meta is not None else ()
        _PRE_CACHE[fn_name] = clauses
    for pred, lbl in clauses:
        verdict = pred(*args)
        if verdict is True or type(verdict).__name__ == "Prop":
            continue
        if not bool(verdict):
            raise ValueError(f"Precondition `{{lbl}}` violated for `{{fn_name}}`")
"""

# `_to_spec` prepares the arguments of that check. Lean and the proof read `@requires` over exact integers, lists and
# the types of `spec.py`. The caller may pass NumPy integers (which overflow), tuples for lists (never equal
# to a list), or dataclasses from another module (which `match` does not recognise), so an unconverted value
# could pass a false precondition. `ty` mirrors the declared type: `int`, `[elem]`, `(a, b)`, a class name,
# or `None` for a value that needs no conversion.
PY_TO_SPEC = """def _to_spec(value: Any, ty: Any) -> Any:
    \"\"\"Convert an argument to the exact values that `@requires` is about.\"\"\"
    if value is None or ty is None:
        return value
    if ty is int:
        return operator.index(value)
    if isinstance(ty, list):
        return list(value) if ty[0] is None else [_to_spec(item, ty[0]) for item in value]
    if isinstance(ty, tuple):
        if not isinstance(value, tuple) or len(value) != len(ty):
            raise TypeError(f"expected a tuple of length {len(ty)}")
        return tuple(_to_spec(item, item_ty) for item, item_ty in zip(value, ty))
    name = type(value).__name__
    if name not in _SPEC_FIELDS:
        raise TypeError(f"expected `{ty}`, got `{name}`")
    cls = getattr(_load_spec_mod(), name, type(value))
    return cls(**{f: _to_spec(getattr(value, f), f_ty) for f, f_ty in _SPEC_FIELDS[name].items()})
"""


def render_spec_fields(classes: Mapping[str, Sequence[tuple[str, str]]]) -> list[str]:
    """The `_SPEC_FIELDS` table that `_to_spec` uses: the field types of every dataclass."""
    lines = ["_SPEC_FIELDS: dict[str, dict[str, Any]] = {"]
    for name, class_fields in classes.items():
        lines.append(f"    {name!r}: {{{', '.join(f'{f!r}: {ty}' for f, ty in class_fields)}}},")
    return [*lines, "}"]


def _py_spec_type(wt: _WireType) -> str:
    """The `ty` argument of `_to_spec`; encoding has already checked that integers are Python `int`s."""
    if isinstance(wt, _WGraph):
        return "[[None]]"
    if isinstance(wt, _WAdt):
        return repr(wt.name)
    if isinstance(wt, _WList):
        return f"[{_py_spec_type(wt.elem)}]"
    if isinstance(wt, _WOption):
        return _py_spec_type(wt.elem)
    if isinstance(wt, _WTuple):
        items = [_py_spec_type(it) for it in wt.items]
        return "None" if all(it == "None" for it in items) else f"({', '.join(items)})"
    return "None"


def generate_python_wrapper(spec: FFIModuleSpec, lib_filename: str) -> str:
    """Generate a self-contained, strictly typed (`ty`-clean) Python facade over `bytes -> bytes`."""
    adt_map, parsed_fields, parsed_funcs = _parse_module_types(spec)
    em = _PyCodecEmitter(spec, adt_map, parsed_fields, parsed_funcs)
    ext_name = extension_module_name(spec.module_name)
    needed = em.needed

    standalone_adts = bool(em.all_adts) and not spec.py_types_module
    uses_any_adt = bool(em.all_adts)
    uses_seq = (
        "enc_list_int" in needed
        or "enc_list_nat" in needed
        or "enc_list" in needed
        or "enc_graph" in needed
        or any(_py_uses_sequence(wt) for p_wts, _ in parsed_funcs for _, wt in p_wts)
    )
    uses_graph = any(_py_uses_graph(wt) for p_wts, _ in parsed_funcs for _, wt in p_wts)
    uses_i64 = "enc_int" in needed or "enc_list_int" in needed
    uses_u64 = "enc_nat" in needed or "enc_list_nat" in needed
    uses_type_alias = standalone_adts and any(adt_map[n].is_sum for n in em.all_adts)
    uses_spec_pre = bool(spec.py_spec_relpath) and any(fn.py_pre_check for fn in spec.funcs)
    uses_to_spec = uses_spec_pre and any(
        fn.py_pre_check and any(_py_spec_type(wt) != "None" for _, wt in p_wts)
        for fn, (p_wts, _) in zip(spec.funcs, parsed_funcs)
    )
    uses_any_typing = (standalone_adts and bool(em.dec_adts)) or uses_spec_pre

    lines: list[str] = [
        f'"""Auto-generated typed Python single-`bytes` C-API facade for `{spec.lean_module}`."""',
        "",
        "from __future__ import annotations",
        "",
        "import importlib.machinery",
        "import importlib.util",
        *(["import operator"] if uses_to_spec else []),
        "import struct",
    ]
    if uses_spec_pre:
        lines.extend(["import sys", "import warnings"])
    if uses_seq:
        lines.append("from collections.abc import Callable, Sequence")
    else:
        lines.append("from collections.abc import Callable")
    dataclass_imports = [
        *(["dataclass"] if standalone_adts else []),
        *(["is_dataclass"] if standalone_adts and em.enc_adts else []),
    ]
    if dataclass_imports:
        lines.append(f"from dataclasses import {', '.join(dataclass_imports)}")
    lines.append("from pathlib import Path")
    lines.append("from types import ModuleType")

    uses_typevar = any(k in needed for k in ("enc_list", "enc_opt", "dec_list", "dec_opt"))
    typing_imports: list[str] = []
    if uses_any_typing:
        typing_imports.append("Any")
    if uses_graph:
        typing_imports.extend(["Protocol", "runtime_checkable"])
    if uses_type_alias:
        typing_imports.append("TypeAlias")
    if uses_typevar:
        typing_imports.append("TypeVar")
    if typing_imports:
        lines.append(f"from typing import {', '.join(sorted(typing_imports))}")

    if spec.py_types_module and uses_any_adt:
        import_names: list[str] = []
        for name in em.all_adts:
            adt = adt_map[name]
            if adt.is_sum:
                for ctor in adt.constructors:
                    if ctor.name not in import_names:
                        import_names.append(ctor.name)
            if name not in import_names:
                import_names.append(name)
        lines.append(f"from {spec.py_types_module} import (")
        for sym in sorted(import_names):
            lines.append(f"    {sym},")
        lines.append(")")

    lines.append("")

    # Python class names must be unique across the ADT closure: two Lean ADTs that share a constructor
    # short name (e.g. `A.leaf` and `B.leaf`) would otherwise shadow each other in the wrapper.
    seen_py_names: dict[str, str] = {}
    for name in em.all_adts:
        adt = adt_map[name]
        py_names = [adt.name] + ([c.name for c in adt.constructors] if adt.is_sum else [])
        for py_name in dict.fromkeys(py_names):
            owner = seen_py_names.get(py_name)
            if owner is not None and owner != name:
                raise FFIBuildError(
                    f"FFI ADTs `{owner}` and `{name}` both define a Python class named `{py_name}`; "
                    "rename one constructor/type so the generated wrapper is unambiguous."
                )
            seen_py_names[py_name] = name

    # Standalone ADT dataclasses & TypeAliases
    if standalone_adts:
        for name in em.all_adts:
            adt = adt_map[name]
            ctors = parsed_fields[name]
            if not adt.is_sum:
                _, fields = ctors[0]
                lines.extend(["", "@dataclass(frozen=True)", f"class {adt.name}:"])
                if not fields:
                    lines.append("    pass")
                else:
                    for fname, fwt in fields:
                        lines.append(f"    {fname}: {_py_type_str(fwt, for_param=False)}")
                lines.append("")
            else:
                for cname, fields in ctors:
                    lines.extend(["", "@dataclass(frozen=True)", f"class {cname}:"])
                    if not fields:
                        lines.append("    pass")
                    else:
                        for fname, fwt in fields:
                            lines.append(f"    {fname}: {_py_type_str(fwt, for_param=False)}")
                    lines.append("")
                variants_s = " | ".join(cname for cname, _ in ctors)
                lines.append(f"{adt.name}: TypeAlias = {variants_s}")
                lines.append("")

        # Optional constructor rebinding so `verleank pbt` / callers using `spec.spec` get exact classes
        if em.dec_adts:
            dec_ctor_names: list[str] = []
            for name in em.dec_adts:
                adt = adt_map[name]
                if not adt.is_sum:
                    if adt.name not in dec_ctor_names:
                        dec_ctor_names.append(adt.name)
                else:
                    for ctor in adt.constructors:
                        if ctor.name not in dec_ctor_names:
                            dec_ctor_names.append(ctor.name)
            lines.append("")
            for cname in dec_ctor_names:
                lines.append(f"_ctor_{cname}: Callable[..., Any] = {cname}")
            lines.extend(
                [
                    "",
                    "",
                    "def use_types(module: ModuleType) -> None:",
                    '    """Bind decoded ADT constructors to identically-named dataclasses from `module`."""',
                    "    global " + ", ".join(f"_ctor_{cname}" for cname in dec_ctor_names),
                ]
            )
            for cname in dec_ctor_names:
                lines.append(f'    _ctor_{cname} = getattr(module, "{cname}", {cname})')
            lines.append("")

    if uses_graph:
        lines.extend(
            [
                "",
                "@runtime_checkable",
                "class _HasAdj(Protocol):",
                "    @property",
                "    def adj(self) -> Sequence[Sequence[int]]: ...",
                "",
            ]
        )

    if uses_typevar:
        lines.append('_T = TypeVar("_T")')
        lines.append("")

    if uses_i64 or uses_u64:
        lines.append("")
        if uses_i64:
            lines.append("_I64_MIN = -(1 << 63)")
            lines.append("_I64_MAX = (1 << 63) - 1")
        if uses_u64:
            lines.append("_U64_MAX = (1 << 64) - 1")

    lines.extend(
        [
            "",
            f'_EXT_NAME = "{ext_name}"',
            f'_EXT_PATH = Path(__file__).resolve().parent / "{lib_filename}"',
            "",
            "",
            "def _load_native() -> ModuleType:",
            "    loader = importlib.machinery.ExtensionFileLoader(_EXT_NAME, str(_EXT_PATH))",
            "    spec = importlib.util.spec_from_file_location(_EXT_NAME, str(_EXT_PATH), loader=loader)",
            "    if spec is None or spec.loader is None:",
            '        raise ImportError(f"Unable to load Lean CPython extension: {_EXT_PATH}")',
            "    mod = importlib.util.module_from_spec(spec)",
            "    spec.loader.exec_module(mod)",
            "    return mod",
            "",
            "",
            "_ext: ModuleType = _load_native()",
        ]
    )

    for fn in spec.funcs:
        lines.append(f'_native_{fn.py_name}: Callable[[bytes], bytes] = getattr(_ext, "{fn.py_name}")')

    # Emit primitive encoders (writing into shared `out: bytearray`)
    if "enc_unit" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_unit(out: bytearray, v: None) -> None:",
                "    if v is not None:",
                '        raise TypeError("expected None")',
                "    _ = out",
            ]
        )

    if "enc_bool" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_bool(out: bytearray, v: bool) -> None:",
                "    if type(v) is not bool:",
                '        raise TypeError("expected a bool")',
                "    out.append(1 if v else 0)",
            ]
        )

    if "enc_nat" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_nat(out: bytearray, v: int) -> None:",
                "    if isinstance(v, bool) or not isinstance(v, int):",
                '        raise TypeError("expected an int, not bool")',
                "    if v < 0:",
                '        raise ValueError("expected a non-negative int")',
                "    if v <= _U64_MAX:",
                '        out.extend(struct.pack("<BQ", 0, v))',
                "        return",
                '    mag = v.to_bytes((v.bit_length() + 7) // 8, "little")',
                '    out.extend(struct.pack("<BI", 1, len(mag)))',
                "    out.extend(mag)",
            ]
        )

    if "enc_int" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_int(out: bytearray, v: int) -> None:",
                "    if isinstance(v, bool) or not isinstance(v, int):",
                '        raise TypeError("expected an int, not bool")',
                "    if _I64_MIN <= v <= _I64_MAX:",
                '        out.extend(struct.pack("<Bq", 0, v))',
                "        return",
                "    if v >= 0:",
                '        mag = v.to_bytes((v.bit_length() + 7) // 8, "little")',
                '        out.extend(struct.pack("<BI", 1, len(mag)))',
                "        out.extend(mag)",
                "        return",
                "    a = -v",
                '    mag = a.to_bytes((a.bit_length() + 7) // 8, "little")',
                '    out.extend(struct.pack("<BI", 2, len(mag)))',
                "    out.extend(mag)",
            ]
        )

    if "enc_str" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_str(out: bytearray, s: str) -> None:",
                "    if not isinstance(s, str):",
                '        raise TypeError("expected a str")',
                '    raw = s.encode("utf-8")',
                '    out.extend(struct.pack("<I", len(raw)))',
                "    out.extend(raw)",
            ]
        )

    if "enc_list_int" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_list_int(out: bytearray, xs: Sequence[int]) -> None:",
                "    if isinstance(xs, (str, bytes, bytearray)) or not isinstance(xs, Sequence):",
                '        raise TypeError("expected a sequence of ints")',
                "    n = len(xs)",
                "    if n == 0:",
                '        out.extend(b"\\x00\\x00\\x00\\x00\\x00")',
                "        return",
                "    all_i64 = True",
                "    for v in xs:",
                "        if type(v) is int:",
                "            if v < _I64_MIN or v > _I64_MAX:",
                "                all_i64 = False",
                "        elif isinstance(v, bool) or not isinstance(v, int):",
                '            raise TypeError("sequence elements must be int, not bool")',
                "        elif v < _I64_MIN or v > _I64_MAX:",
                "            all_i64 = False",
                "    if all_i64:",
                '        out.extend(struct.pack(f"<BI{n}q", 0, n, *xs))',
                "        return",
                '    out.extend(struct.pack("<BI", 1, n))',
                "    for v in xs:",
                "        _enc_int(out, v)",
            ]
        )

    if "enc_list_nat" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_list_nat(out: bytearray, xs: Sequence[int]) -> None:",
                "    if isinstance(xs, (str, bytes, bytearray)) or not isinstance(xs, Sequence):",
                '        raise TypeError("expected a sequence of non-negative ints")',
                "    n = len(xs)",
                "    if n == 0:",
                '        out.extend(b"\\x00\\x00\\x00\\x00\\x00")',
                "        return",
                "    all_u64 = True",
                "    for v in xs:",
                "        if type(v) is int:",
                "            if v < 0:",
                '                raise ValueError("sequence elements must be non-negative")',
                "            if v > _U64_MAX:",
                "                all_u64 = False",
                "        elif isinstance(v, bool) or not isinstance(v, int):",
                '            raise TypeError("sequence elements must be int, not bool")',
                "        elif v < 0:",
                '            raise ValueError("sequence elements must be non-negative")',
                "        elif v > _U64_MAX:",
                "            all_u64 = False",
                "    if all_u64:",
                '        out.extend(struct.pack(f"<BI{n}Q", 0, n, *xs))',
                "        return",
                '    out.extend(struct.pack("<BI", 1, n))',
                "    for v in xs:",
                "        _enc_nat(out, v)",
            ]
        )

    if "enc_list" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_list(out: bytearray, xs: Sequence[_T], enc_elem: Callable[[bytearray, _T], None]) -> None:",
                "    if isinstance(xs, (str, bytes, bytearray)) or not isinstance(xs, Sequence):",
                '        raise TypeError("expected a sequence")',
                '    out.extend(struct.pack("<I", len(xs)))',
                "    for item in xs:",
                "        enc_elem(out, item)",
            ]
        )

    if "enc_opt" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_opt(out: bytearray, v: _T | None, enc_elem: Callable[[bytearray, _T], None]) -> None:",
                "    if v is None:",
                "        out.append(0)",
                "        return",
                "    out.append(1)",
                "    enc_elem(out, v)",
            ]
        )

    if "enc_graph" in needed:
        lines.extend(
            [
                "",
                "",
                "def _enc_graph(out: bytearray, g: Sequence[Sequence[int]] | _HasAdj) -> None:",
                "    adj: Sequence[Sequence[int]] = g.adj if isinstance(g, _HasAdj) else g",
                '    out.extend(struct.pack("<I", len(adj)))',
                "    for row in adj:",
                "        _enc_list_nat(out, row)",
            ]
        )

    # Composite container/tuple encoders
    for hname, wt in em.enc_helper_defs:
        lines.extend(["", ""])
        if isinstance(wt, _WList):
            pty = _py_type_str(wt, for_param=True)
            elem_fn = em.enc_fn_name(wt.elem)
            lines.append(f"def {hname}(out: bytearray, xs: {pty}) -> None:")
            lines.append(f"    _enc_list(out, xs, {elem_fn})")
        elif isinstance(wt, _WOption):
            pty = _py_type_str(wt, for_param=True)
            elem_fn = em.enc_fn_name(wt.elem)
            lines.append(f"def {hname}(out: bytearray, v: {pty}) -> None:")
            lines.append(f"    _enc_opt(out, v, {elem_fn})")
        elif isinstance(wt, _WTuple):
            pty = _py_type_str(wt, for_param=True)
            lines.append(f"def {hname}(out: bytearray, v: {pty}) -> None:")
            lines.append(f"    if not isinstance(v, tuple) or len(v) != {len(wt.items)}:")
            lines.append(f'        raise TypeError("expected a {len(wt.items)}-tuple")')
            for idx, it in enumerate(wt.items):
                lines.append(f"    {em.enc_fn_name(it)}(out, v[{idx}])")

    # ADT encoders
    for name in em.enc_adts:
        adt = adt_map[name]
        ctors = parsed_fields[name]
        lines.extend(["", ""])
        if standalone_adts:
            lines.append(f"def _enc_{name}(out: bytearray, v: object) -> None:")
        else:
            lines.append(f"def _enc_{name}(out: bytearray, v: {name}) -> None:")
        if not adt.is_sum:
            _, fields = ctors[0]
            if standalone_adts:
                lines.append(f"    if type(v) is {name}:")
                if not fields:
                    lines.append("        return")
                else:
                    for fname, fwt in fields:
                        lines.append(f"        {em.enc_fn_name(fwt)}(out, v.{fname})")
                    lines.append("        return")
                field_tuple = repr(tuple(fname for fname, _ in fields))
                lines.append(
                    f'    if is_dataclass(v) and not isinstance(v, type) and type(v).__name__ == "{name}"'
                    f' and tuple(getattr(type(v), "__dataclass_fields__", ())) == {field_tuple}:'
                )
                if not fields:
                    lines.append("        return")
                else:
                    for fname, fwt in fields:
                        lines.append(f'        {em.enc_fn_name(fwt)}(out, getattr(v, "{fname}"))')
                    lines.append("        return")
                lines.append(f'    raise TypeError(f"expected {name}, got {{type(v).__name__}}")')
            else:
                lines.append(f"    if type(v) is not {name}:")
                lines.append(f'        raise TypeError(f"expected {name}, got {{type(v).__name__}}")')
                if not fields:
                    lines.append("    _ = out")
                else:
                    for fname, fwt in fields:
                        lines.append(f"    {em.enc_fn_name(fwt)}(out, v.{fname})")
        else:
            for tag, (cname, fields) in enumerate(ctors):
                lines.append(f"    if type(v) is {cname}:")
                lines.append(f"        out.append({tag})")
                for fname, fwt in fields:
                    lines.append(f"        {em.enc_fn_name(fwt)}(out, v.{fname})")
                lines.append("        return")
            if standalone_adts:
                lines.append("    if is_dataclass(v) and not isinstance(v, type):")
                lines.append("        _cls_name = type(v).__name__")
                lines.append('        _cls_fields = tuple(getattr(type(v), "__dataclass_fields__", ()))')
                for tag, (cname, fields) in enumerate(ctors):
                    kw = "if" if tag == 0 else "elif"
                    field_tuple = repr(tuple(fname for fname, _ in fields))
                    lines.append(f'        {kw} _cls_name == "{cname}" and _cls_fields == {field_tuple}:')
                    lines.append(f"            out.append({tag})")
                    for fname, fwt in fields:
                        lines.append(f'            {em.enc_fn_name(fwt)}(out, getattr(v, "{fname}"))')
                    lines.append("            return")
            lines.append(f'    raise TypeError(f"expected {name}, got {{type(v).__name__}}")')

    # Decoders (always include `_dec_str` for 0xFF protocol error payloads)
    lines.extend(
        [
            "",
            "",
            "def _dec_str(buf: bytes, pos: int) -> tuple[str, int]:",
            '    (n,) = struct.unpack_from("<I", buf, pos)',
            "    end = pos + 4 + n",
            '    return buf[pos + 4 : end].decode("utf-8"), end',
        ]
    )

    if "dec_unit" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_unit(buf: bytes, pos: int) -> tuple[None, int]:",
                "    _ = buf",
                "    return None, pos",
            ]
        )

    if "dec_bool" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_bool(buf: bytes, pos: int) -> tuple[bool, int]:",
                "    tag = buf[pos]",
                "    if tag == 0:",
                "        return False, pos + 1",
                "    if tag == 1:",
                "        return True, pos + 1",
                '    raise RuntimeError(f"Invalid bool tag {tag}")',
            ]
        )

    if "dec_nat" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_nat(buf: bytes, pos: int) -> tuple[int, int]:",
                "    tag = buf[pos]",
                "    if tag == 0:",
                '        return int(struct.unpack_from("<Q", buf, pos + 1)[0]), pos + 9',
                "    if tag == 1:",
                '        (k,) = struct.unpack_from("<I", buf, pos + 1)',
                "        end = pos + 5 + k",
                '        return int.from_bytes(buf[pos + 5 : end], "little"), end',
                '    raise RuntimeError(f"Invalid nat tag {tag}")',
            ]
        )

    if "dec_int" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_int(buf: bytes, pos: int) -> tuple[int, int]:",
                "    tag = buf[pos]",
                "    if tag == 0:",
                '        return int(struct.unpack_from("<q", buf, pos + 1)[0]), pos + 9',
                "    if tag == 1:",
                '        (k,) = struct.unpack_from("<I", buf, pos + 1)',
                "        end = pos + 5 + k",
                '        return int.from_bytes(buf[pos + 5 : end], "little"), end',
                "    if tag == 2:",
                '        (k,) = struct.unpack_from("<I", buf, pos + 1)',
                "        end = pos + 5 + k",
                '        return -int.from_bytes(buf[pos + 5 : end], "little"), end',
                '    raise RuntimeError(f"Invalid int tag {tag}")',
            ]
        )

    if "dec_list_int" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_list_int(buf: bytes, pos: int) -> tuple[list[int], int]:",
                "    tag = buf[pos]",
                '    (n,) = struct.unpack_from("<I", buf, pos + 1)',
                "    cur = pos + 5",
                "    if tag == 0:",
                '        vals = list(struct.unpack_from(f"<{n}q", buf, cur)) if n > 0 else []',
                "        return vals, cur + 8 * n",
                "    if tag == 1:",
                "        out: list[int] = []",
                "        for _ in range(n):",
                "            v, cur = _dec_int(buf, cur)",
                "            out.append(v)",
                "        return out, cur",
                '    raise RuntimeError(f"Invalid list[int] tag {tag}")',
            ]
        )

    if "dec_list_nat" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_list_nat(buf: bytes, pos: int) -> tuple[list[int], int]:",
                "    tag = buf[pos]",
                '    (n,) = struct.unpack_from("<I", buf, pos + 1)',
                "    cur = pos + 5",
                "    if tag == 0:",
                '        vals = list(struct.unpack_from(f"<{n}Q", buf, cur)) if n > 0 else []',
                "        return vals, cur + 8 * n",
                "    if tag == 1:",
                "        out: list[int] = []",
                "        for _ in range(n):",
                "            v, cur = _dec_nat(buf, cur)",
                "            out.append(v)",
                "        return out, cur",
                '    raise RuntimeError(f"Invalid list[nat] tag {tag}")',
            ]
        )

    if "dec_list" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_list(buf: bytes, pos: int, dec_elem: Callable[[bytes, int], tuple[_T, int]]) -> tuple[list[_T], int]:",
                '    (n,) = struct.unpack_from("<I", buf, pos)',
                "    cur = pos + 4",
                "    out: list[_T] = []",
                "    for _ in range(n):",
                "        v, cur = dec_elem(buf, cur)",
                "        out.append(v)",
                "    return out, cur",
            ]
        )

    if "dec_opt" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_opt(buf: bytes, pos: int, dec_elem: Callable[[bytes, int], tuple[_T, int]]) -> tuple[_T | None, int]:",
                "    tag = buf[pos]",
                "    if tag == 0:",
                "        return None, pos + 1",
                "    if tag == 1:",
                "        return dec_elem(buf, pos + 1)",
                '    raise RuntimeError(f"Invalid Option tag {tag}")',
            ]
        )

    if "dec_graph" in needed:
        lines.extend(
            [
                "",
                "",
                "def _dec_graph(buf: bytes, pos: int) -> tuple[list[list[int]], int]:",
                '    (nv,) = struct.unpack_from("<I", buf, pos)',
                "    cur = pos + 4",
                "    rows: list[list[int]] = []",
                "    for _ in range(nv):",
                "        row, cur = _dec_list_nat(buf, cur)",
                "        rows.append(row)",
                "    return rows, cur",
            ]
        )

    # Composite container/tuple decoders
    for hname, wt in em.dec_helper_defs:
        lines.extend(["", ""])
        rty = _py_type_str(wt, for_param=False)
        if isinstance(wt, _WList):
            elem_fn = em.dec_fn_name(wt.elem)
            lines.append(f"def {hname}(buf: bytes, pos: int) -> tuple[{rty}, int]:")
            lines.append(f"    return _dec_list(buf, pos, {elem_fn})")
        elif isinstance(wt, _WOption):
            elem_fn = em.dec_fn_name(wt.elem)
            lines.append(f"def {hname}(buf: bytes, pos: int) -> tuple[{rty}, int]:")
            lines.append(f"    return _dec_opt(buf, pos, {elem_fn})")
        elif isinstance(wt, _WTuple):
            lines.append(f"def {hname}(buf: bytes, pos: int) -> tuple[{rty}, int]:")
            lines.append("    cur = pos")
            vars_list: list[str] = []
            for idx, it in enumerate(wt.items):
                vname = f"_v{idx}"
                vars_list.append(vname)
                lines.append(f"    {vname}, cur = {em.dec_fn_name(it)}(buf, cur)")
            lines.append(f"    return ({', '.join(vars_list)}), cur")

    # ADT decoders
    for name in em.dec_adts:
        adt = adt_map[name]
        ctors = parsed_fields[name]
        lines.extend(["", ""])
        lines.append(f"def _dec_{name}(buf: bytes, pos: int) -> tuple[{name}, int]:")
        if not adt.is_sum:
            _, fields = ctors[0]
            ctor_call = f"_ctor_{name}" if standalone_adts else name
            if not fields:
                lines.append("    _ = buf")
                lines.append(f"    return {ctor_call}(), pos")
            else:
                lines.append("    cur = pos")
                fvars: list[str] = []
                for idx, (_, fwt) in enumerate(fields):
                    fvar = f"_f{idx}"
                    fvars.append(fvar)
                    lines.append(f"    {fvar}, cur = {em.dec_fn_name(fwt)}(buf, cur)")
                lines.append(f"    return {ctor_call}({', '.join(fvars)}), cur")
        else:
            lines.append("    tag = buf[pos]")
            lines.append("    cur = pos + 1")
            for tag, (cname, fields) in enumerate(ctors):
                ctor_call = f"_ctor_{cname}" if standalone_adts else cname
                lines.append(f"    if tag == {tag}:")
                if not fields:
                    lines.append(f"        return {ctor_call}(), cur")
                else:
                    fvars = []
                    for idx, (_, fwt) in enumerate(fields):
                        fvar = f"_f{idx}"
                        fvars.append(fvar)
                        lines.append(f"        {fvar}, cur = {em.dec_fn_name(fwt)}(buf, cur)")
                    lines.append(f"        return {ctor_call}({', '.join(fvars)}), cur")
            lines.append(f'    raise RuntimeError(f"Invalid {name} tag {{tag}}")')

    lines.extend(
        [
            "",
            "",
            "def _check_envelope(resp: bytes) -> None:",
            "    if not resp:",
            '        raise RuntimeError("Empty Lean FFI response")',
            "    status = resp[0]",
            "    if status == 0:",
            "        return",
            "    if status == 3:",
            '        raise ValueError("Precondition failed for Lean FFI call")',
            "    if status == 255:",
            "        msg, _ = _dec_str(resp, 1)",
            "        raise RuntimeError(msg)",
            '    raise RuntimeError(f"Lean FFI status code {status}")',
        ]
    )

    if uses_spec_pre:
        lines.extend(
            [
                "",
                "",
                f"_SPEC_PATH = Path(__file__).resolve().parent / {spec.py_spec_relpath!r}",
                "_SPEC_MOD: ModuleType | None = None",
                "_PRE_CACHE: dict[str, tuple[tuple[Any, str], ...]] = {}",
                "",
                "",
                "def _load_spec_mod() -> ModuleType | None:",
                "    global _SPEC_MOD",
                "    if _SPEC_MOD is not None:",
                "        return _SPEC_MOD",
                "    if not _SPEC_PATH.exists():",
                "        return None",
                f'    _mod_name = "_verleank_ffi_spec_{spec.module_name}"',
                "    _sp = importlib.util.spec_from_file_location(_mod_name, _SPEC_PATH)",
                "    if _sp is None or _sp.loader is None:",
                "        return None",
                "    _mod = importlib.util.module_from_spec(_sp)",
                "    sys.modules[_mod_name] = _mod",
                "    _sp.loader.exec_module(_mod)",
                "    _SPEC_MOD = _mod",
                "    return _mod",
                "",
                "",
                *PY_CHECK_REQUIRES.splitlines(),
            ]
        )
    elif any(fn.py_pre_expr for fn in spec.funcs):
        lines.extend(["", "", *PY_CHECK_FLAG.splitlines()])
    if uses_to_spec:
        spec_fields = {
            ctor if adt_map[name].is_sum else name: [(f, _py_spec_type(wt)) for f, wt in ctor_fields]
            for name in em.enc_adts
            for ctor, ctor_fields in parsed_fields[name]
        }
        lines.extend(["", "", *render_spec_fields(spec_fields), "", "", *PY_TO_SPEC.splitlines()])

    for fn, (p_wts, r_wt) in zip(spec.funcs, parsed_funcs):
        py_params = ", ".join(
            f"{pname}: {_py_type_str(wt, for_param=True)}" for pname, wt in p_wts
        )
        py_ret = _py_type_str(r_wt, for_param=False)
        lines.append("")
        lines.append("")
        lines.append(f"def {fn.py_name}({py_params}) -> {py_ret}:")
        if fn.doc:
            lines.append(f'    """{fn.doc}"""')
        if not p_wts:
            lines.append('    _req = b""')
        else:
            lines.append("    _buf = bytearray()")
            for pname, wt in p_wts:
                lines.append(f"    {em.enc_fn_name(wt)}(_buf, {pname})")
            lines.append("    _req = bytes(_buf)")
        if fn.py_pre_check and spec.py_spec_relpath:
            pre_args = [
                pname if _py_spec_type(wt) == "None" else f"_to_spec({pname}, {_py_spec_type(wt)})"
                for pname, wt in p_wts
            ]
            arg_tup = f"({pre_args[0]},)" if len(pre_args) == 1 else f"({', '.join(pre_args)})"
            lines.append("    if CHECK_REQUIRES:")
            lines.append(f"        _check_requires({fn.py_name!r}, {arg_tup})")
        elif fn.py_pre_expr:
            lines.append(f"    if CHECK_REQUIRES and not ({fn.py_pre_expr}):")
            lines.append(f'        raise ValueError("Precondition violated for `{fn.py_name}`")')
        lines.append(f"    _resp = _native_{fn.py_name}(_req)")
        lines.append("    _check_envelope(_resp)")
        dec_fn = em.dec_fn_name(r_wt)
        lines.append(f"    _val, _end = {dec_fn}(_resp, 1)")
        lines.append("    if _end != len(_resp):")
        lines.append('        raise RuntimeError("Trailing bytes in Lean FFI response")')
        lines.append("    return _val")

    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 4. Transitive IR `.c` discovery & native CPython extension builder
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


def link_extension_module(
    spec: FFIModuleSpec,
    out_dir: Path,
    *,
    lean_project_dir: Path = LEAN_DIR,
    extra_c_sources: Sequence[Path] = (),
    timeout_s: float = 180.0,
) -> tuple[Path, Path, str]:
    """Write the C shim into `out_dir` and link the CPython extension from the already-built Lean C files.

    The shim and output are passed to the compiler relative to `cwd=out_dir`, so relinking the same
    Lean build into a fresh directory reproduces the extension byte-for-byte (used by `verleank audit`).
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    c_files = collect_project_c_files(spec.lean_module, lean_project_dir)
    init_symbol = detect_init_symbol(c_files[-1])

    shim_path = out_dir / f"{spec.module_name}_shim.c"
    shim_path.write_text(generate_c_shim(spec, init_symbol), encoding="utf-8")

    is_macos = platform.system() == "Darwin"
    lib_filename = extension_filename(spec.module_name)
    so_path = out_dir / lib_filename

    python_include = _get_python_include_dir()
    lean_prefix = _get_lean_prefix(lean_project_dir)
    lean_include = lean_prefix / "include"
    lean_lib = lean_prefix / "lib" / "lean"

    cc_bin = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc_bin is None:
        raise FFIBuildError("No C compiler (`cc`/`gcc`/`clang`) found on PATH.")

    shared_flags = ["-bundle", "-undefined", "dynamic_lookup"] if is_macos else ["-shared"]
    cmd = [
        cc_bin,
        *shared_flags,
        "-fPIC",
        "-O2",
        f"-I{python_include}",
        f"-I{lean_include}",
        f"-I{FFI_RUNTIME_DIR}",
        *(str(p) for p in c_files),
        shim_path.name,
        *(str(p) for p in extra_c_sources),
        f"-L{lean_lib}",
        f"-Wl,-rpath,{lean_lib}",
        "-lleanshared",
        "-lInit_shared",
        "-o",
        so_path.name,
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

    return so_path, shim_path, init_symbol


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
    """Compile a verified Lean module + minimal single-`bytes` C extension + typed Python facade."""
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

    so_path, shim_path, init_symbol = link_extension_module(
        spec,
        out_dir,
        lean_project_dir=lean_project_dir,
        extra_c_sources=extra_c_sources,
        timeout_s=timeout_s,
    )
    lib_filename = so_path.name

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
