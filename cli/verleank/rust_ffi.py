"""Rust + Aeneas -> Python/NumPy FFI builder (`verleank ffi` for `--impl rust` projects, M4).

Generates a thin, auditable PyO3 (+ `rust-numpy` when slice/`Vec` targets exist) `cdylib`
wrapper crate under `<project>/dist/py_bridge/` that depends on the verified safe-Rust crate
`../../rust` by path:
- Zero-copy NumPy input slices (`PyReadonlyArray1<'py, T>::as_slice()`)
- Zero-copy NumPy output arrays (`Vec<T>::into_pyarray(py)`)
- Optional runtime precondition checks in the generated Python drop-in facade (`dist/<pkg>_ffi.py`)
  so Python callers get `ValueError` rather than violating verified preconditions.
- The verified crate (`rust/`) remains 100% dependency-free and compiled with `-F unsafe-code`.
"""

from __future__ import annotations

import ast
import keyword
import os
import platform
import re
import shutil
import subprocess
import sys
import sysconfig
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

from pyspec.ffi_gen import (
    PY_CHECK_REQUIRES,
    PY_TO_SPEC,
    BuiltFFILibrary,
    FFIBuildError,
    extension_filename,
    render_spec_fields,
)
from verleank.aeneas import TranslationReport
from verleank.manifest import ProjectManifest, TargetSpec
from verleank.rust_types import (
    SCALAR_INTS,
    RustAdt,
    RustAdts,
    RustCtor,
    RustType,
    RustTypeError,
    named_fields,
    parse_rust_type,
)

PYO3_VERSION = "0.25"
RUST_NUMPY_VERSION = "0.25"

_NUMPY_SCALAR_MAP: dict[str, tuple[str, str]] = {
    # rust_ty -> (numpy dtype name, python check range expr)
    "i8": ("np.int8", "-(1 << 7) <= v <= (1 << 7) - 1"),
    "i16": ("np.int16", "-(1 << 15) <= v <= (1 << 15) - 1"),
    "i32": ("np.int32", "-(1 << 31) <= v <= (1 << 31) - 1"),
    "i64": ("np.int64", "-(1 << 63) <= v <= (1 << 63) - 1"),
    "u8": ("np.uint8", "0 <= v <= (1 << 8) - 1"),
    "u16": ("np.uint16", "0 <= v <= (1 << 16) - 1"),
    "u32": ("np.uint32", "0 <= v <= (1 << 32) - 1"),
    "u64": ("np.uint64", "0 <= v <= (1 << 64) - 1"),
    "isize": ("np.intp", "-(1 << 63) <= v <= (1 << 63) - 1"),
    "usize": ("np.uintp", "0 <= v <= (1 << 64) - 1"),
    "bool": ("np.bool_", "isinstance(v, bool)"),
}

_PLAIN_SCALARS: frozenset[str] = frozenset({*_NUMPY_SCALAR_MAP.keys(), "i128", "u128"})

_SLICE_RE = re.compile(r"^&\s*\[\s*([A-Za-z0-9_]+)\s*\]$")
_VEC_RE = re.compile(r"^Vec<\s*([A-Za-z0-9_]+)\s*>$")
_OPT_RE = re.compile(r"^Option<\s*(.+)\s*>$")


@dataclass(frozen=True)
class _RustFFIType:
    kind: str  # "scalar" | "slice" | "vec" | "opt_scalar" | "opt_vec" | "unit"
    elem: str  # Rust scalar name or ""


def _parse_rust_ffi_type(ty: str) -> _RustFFIType:
    s = " ".join(ty.strip().split())
    if s == "()":
        return _RustFFIType("unit", "")
    if s in _PLAIN_SCALARS:
        return _RustFFIType("scalar", s)
    m = _SLICE_RE.fullmatch(s)
    if m and m.group(1) in _NUMPY_SCALAR_MAP:
        return _RustFFIType("slice", m.group(1))
    m = _VEC_RE.fullmatch(s)
    if m and m.group(1) in _NUMPY_SCALAR_MAP:
        return _RustFFIType("vec", m.group(1))
    m = _OPT_RE.fullmatch(s)
    if m:
        inner = _parse_rust_ffi_type(m.group(1))
        if inner.kind == "scalar":
            return _RustFFIType("opt_scalar", inner.elem)
        if inner.kind == "vec":
            return _RustFFIType("opt_vec", inner.elem)
    raise FFIBuildError(
        f"Rust type `{ty}` is not supported by automatic PyO3/NumPy FFI "
        "(supported: integer/bool scalars, `&[T]`, `Vec<T>`, `Option<T>`, `Option<Vec<T>>`, `()`)."
    )


def _direct_type(ty: str, *, param: bool) -> _RustFFIType | None:
    """The scalar / NumPy representation of `ty`, or `None` when it needs the by-name type bridge."""
    try:
        parsed = _parse_rust_ffi_type(ty)
    except FFIBuildError:
        return None
    return None if parsed.kind in (("unit", "opt_vec") if param else ("slice",)) else parsed


def _uses_numpy(targets: Sequence[TargetSpec]) -> bool:
    direct = [_direct_type(pty, param=True) for t in targets for _, pty in t.params]
    direct += [_direct_type(t.ret_type, param=False) for t in targets]
    return any(d is not None and d.kind in ("slice", "vec", "opt_vec") for d in direct)


def needs_type_bridge(t: TargetSpec) -> bool:
    """Whether `t` passes structs, enums, tuples or nested containers across the Python boundary."""
    return any(_direct_type(pty, param=True) is None for _, pty in t.params) or (
        _direct_type(t.ret_type, param=False) is None
    )


# ---------------------------------------------------------------------------
# By-name bridge for structs, enums, tuples and nested containers
# ---------------------------------------------------------------------------

_MAX_TUPLE = 6
_RUST_KEYWORDS: frozenset[str] = frozenset(
    "abstract as async await become box break const continue do dyn else enum extern false final fn for "
    "if impl in let loop macro match mod move mut override priv pub ref return static struct trait true "
    "try type typeof unsafe unsized use virtual where while yield".split()
)

_BRIDGE_PRELUDE_RS = """/// Strict conversion between Python values and Rust values. Fields are matched by name.
trait Bridge: Sized {
    fn from_py(v: &Bound<'_, PyAny>, types: &Bound<'_, PyDict>) -> PyResult<Self>;
    fn into_py<'py>(self, types: &Bound<'py, PyDict>) -> PyResult<Bound<'py, PyAny>>;
}

fn wrong_type<T>(expected: &str, v: &Bound<'_, PyAny>) -> PyResult<T> {
    Err(PyTypeError::new_err(format!("expected {expected}, got {}", v.get_type().name()?)))
}

/// Whether `v` is a `name` dataclass: the registered class, or one with that name and exactly `fields`.
#[allow(dead_code)]
fn is_class(v: &Bound<'_, PyAny>, types: &Bound<'_, PyDict>, name: &str, fields: &[&str]) -> PyResult<bool> {
    let class = v.get_type();
    if types.get_item(name)?.is_some_and(|c| c.is(&class)) {
        return Ok(true);
    }
    if class.name()?.to_cow()? != name {
        return Ok(false);
    }
    let Ok(declared) = class.getattr("__dataclass_fields__") else {
        return Ok(false);
    };
    let mut found = declared.downcast::<PyDict>()?.keys().extract::<Vec<String>>()?;
    found.sort();
    let mut expected = fields.to_vec();
    expected.sort_unstable();
    Ok(found == expected)
}

#[allow(dead_code)]
fn new_class<'py>(
    types: &Bound<'py, PyDict>,
    name: &str,
    fields: Vec<(&str, Bound<'py, PyAny>)>,
) -> PyResult<Bound<'py, PyAny>> {
    let Some(class) = types.get_item(name)? else {
        return Err(PyTypeError::new_err(format!("no Python class registered for `{name}`")));
    };
    let kwargs = PyDict::new(types.py());
    for (key, value) in fields {
        kwargs.set_item(key, value)?;
    }
    class.call((), Some(&kwargs))
}

macro_rules! bridge_int {
    ($($t:ty),*) => {$(
        impl Bridge for $t {
            fn from_py(v: &Bound<'_, PyAny>, _types: &Bound<'_, PyDict>) -> PyResult<Self> {
                if v.is_instance_of::<PyBool>() {
                    return wrong_type("an int", v);
                }
                v.extract()
            }
            fn into_py<'py>(self, types: &Bound<'py, PyDict>) -> PyResult<Bound<'py, PyAny>> {
                Ok(self.into_pyobject(types.py())?.into_any())
            }
        }
    )*};
}
bridge_int!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);

impl Bridge for bool {
    fn from_py(v: &Bound<'_, PyAny>, _types: &Bound<'_, PyDict>) -> PyResult<Self> {
        match v.downcast::<PyBool>() {
            Ok(b) => Ok(b.is_true()),
            Err(_) => wrong_type("a bool", v),
        }
    }
    fn into_py<'py>(self, types: &Bound<'py, PyDict>) -> PyResult<Bound<'py, PyAny>> {
        Ok(PyBool::new(types.py(), self).to_owned().into_any())
    }
}

impl<T: Bridge> Bridge for Vec<T> {
    fn from_py(v: &Bound<'_, PyAny>, types: &Bound<'_, PyDict>) -> PyResult<Self> {
        match v.downcast::<PySequence>() {
            Ok(seq) if !v.is_instance_of::<PyString>() => {
                seq.try_iter()?.map(|item| T::from_py(&item?, types)).collect()
            }
            _ => wrong_type("a list", v),
        }
    }
    fn into_py<'py>(self, types: &Bound<'py, PyDict>) -> PyResult<Bound<'py, PyAny>> {
        let items = self.into_iter().map(|item| item.into_py(types)).collect::<PyResult<Vec<_>>>()?;
        Ok(PyList::new(types.py(), items)?.into_any())
    }
}

impl<T: Bridge> Bridge for Option<T> {
    fn from_py(v: &Bound<'_, PyAny>, types: &Bound<'_, PyDict>) -> PyResult<Self> {
        if v.is_none() {
            return Ok(None);
        }
        Ok(Some(T::from_py(v, types)?))
    }
    fn into_py<'py>(self, types: &Bound<'py, PyDict>) -> PyResult<Bound<'py, PyAny>> {
        match self {
            Some(value) => value.into_py(types),
            None => Ok(types.py().None().into_bound(types.py())),
        }
    }
}

impl<T: Bridge> Bridge for Box<T> {
    fn from_py(v: &Bound<'_, PyAny>, types: &Bound<'_, PyDict>) -> PyResult<Self> {
        Ok(Box::new(T::from_py(v, types)?))
    }
    fn into_py<'py>(self, types: &Bound<'py, PyDict>) -> PyResult<Bound<'py, PyAny>> {
        (*self).into_py(types)
    }
}

macro_rules! bridge_tuple {
    ($n:literal: $($t:ident $i:tt),+) => {
        impl<$($t: Bridge),+> Bridge for ($($t,)+) {
            fn from_py(v: &Bound<'_, PyAny>, types: &Bound<'_, PyDict>) -> PyResult<Self> {
                match v.downcast::<PyTuple>() {
                    Ok(items) if items.len() == $n => Ok(($($t::from_py(&items.get_item($i)?, types)?,)+)),
                    _ => wrong_type(concat!("a tuple of length ", $n), v),
                }
            }
            fn into_py<'py>(self, types: &Bound<'py, PyDict>) -> PyResult<Bound<'py, PyAny>> {
                Ok(PyTuple::new(types.py(), [$(self.$i.into_py(types)?),+])?.into_any())
            }
        }
    };
}
bridge_tuple!(2: A 0, B 1);
bridge_tuple!(3: A 0, B 1, C 2);
bridge_tuple!(4: A 0, B 1, C 2, D 3);
bridge_tuple!(5: A 0, B 1, C 2, D 3, E 4);
bridge_tuple!(6: A 0, B 1, C 2, D 3, E 4, F 5);
"""


@dataclass(frozen=True)
class _PyClass:
    """One Python dataclass: a Rust struct or one variant of a Rust enum."""

    name: str
    fields: tuple[tuple[str, RustType], ...]


@dataclass(frozen=True)
class _TypeBridge:
    adts: tuple[RustAdt, ...]
    classes: tuple[_PyClass, ...]


def _checked_type(ty: RustType, *, nested: bool = False) -> None:
    if ty.head == "slice" and nested:
        raise RustTypeError(f"nested slice `{ty}` is not supported.")
    if ty.head == "tuple" and not 2 <= len(ty.args) <= _MAX_TUPLE:
        raise RustTypeError(f"tuple `{ty}` is not supported (use 2 to {_MAX_TUPLE} elements).")
    if ty.head == "Option":
        inner = ty.args[0]
        while inner.head == "Box":
            inner = inner.args[0]
        if inner.head == "Option":
            raise RustTypeError(f"`{ty}` is ambiguous: Python has only one `None`.")
    if ty.head == "unsupported":
        raise RustTypeError(f"`{ty}` is not supported.")
    for arg in ty.args:
        _checked_type(arg, nested=True)


def _collect_type_bridge(targets: Sequence[TargetSpec], adts: RustAdts) -> _TypeBridge:
    """Every user-defined type reachable from the bridged parameters and results of `targets`."""
    found: dict[str, RustAdt] = {}
    classes: dict[str, _PyClass] = {}

    def add_class(name: str, fields: tuple[tuple[str, RustType], ...]) -> None:
        for ident in (name, *(f for f, _ in fields)):
            if keyword.iskeyword(ident):
                raise RustTypeError(f"`{ident}` (in Rust type `{name}`) is a Python keyword; rename it.")
        new = _PyClass(name, fields)
        if classes.setdefault(name, new) != new:
            raise RustTypeError(f"two different Rust types or enum variants are named `{name}`; rename one.")

    def visit(ty: RustType, *, nested: bool = True) -> None:
        _checked_type(ty, nested=nested)
        for arg in ty.args:
            visit(arg)
        if ty.head != "adt" or ty.path in found:
            return
        adt = adts.get(ty.path)
        if adt is None or adt.is_generic:
            raise RustTypeError(f"`{ty}` is not a monomorphic struct or enum of this crate.")
        found[ty.path] = adt
        for ctor in adt.ctors:
            fields, _ = named_fields(adt, ctor, adts)
            add_class(ctor.name if adt.is_enum else adt.name, fields)
            for _, field_ty in fields:
                visit(field_ty)

    for t in targets:
        for pname, pty in t.params:
            if _direct_type(pty, param=True) is None:
                try:
                    visit(parse_rust_type(pty), nested=False)
                except RustTypeError as exc:
                    raise FFIBuildError(f"Parameter `{pname}` of `{t.name}` cannot cross the Python FFI: {exc}") from exc
        if _direct_type(t.ret_type, param=False) is None:
            try:
                visit(parse_rust_type(t.ret_type))
            except RustTypeError as exc:
                raise FFIBuildError(f"The result of `{t.name}` cannot cross the Python FFI: {exc}") from exc
    ordered = tuple(sorted(found.values(), key=lambda a: a.path))
    for adt in ordered:
        if adt.is_enum and adt.name in classes:
            raise FFIBuildError(f"Rust enum `{adt.name}` and a struct or variant share one name; rename one.")
    names = [a.name for a in ordered]
    clash = sorted({n for n in names if names.count(n) > 1})
    if clash:
        raise FFIBuildError(f"Several Rust types are named {clash}; rename all but one.")
    return _TypeBridge(ordered, tuple(sorted(classes.values(), key=lambda c: c.name)))


def _type_bridge(targets: Sequence[TargetSpec], translation: TranslationReport | None) -> _TypeBridge | None:
    bridged = [t for t in targets if needs_type_bridge(t)]
    if not bridged:
        return None
    if translation is None:
        for t in bridged:
            for ty in (*(pty for _, pty in t.params), t.ret_type):
                _parse_rust_ffi_type(ty)
        raise FFIBuildError("`Option<Vec<T>>` parameters are not supported without a Charon translation.")
    return _collect_type_bridge(bridged, translation.rust_adts)


def _rs_ident(name: str) -> str:
    return f"r#{name}" if name in _RUST_KEYWORDS else name


def _rs_type(ty: RustType, crate: str) -> str:
    """Owned Rust type (slices are received as `Vec`)."""
    if ty.head == "adt":
        return crate + ty.path.removeprefix("crate")
    if ty.head == "tuple":
        return "(" + ", ".join(_rs_type(a, crate) for a in ty.args) + ")"
    if ty.head == "slice":
        return f"Vec<{_rs_type(ty.args[0], crate)}>"
    return f"{ty.head}<{_rs_type(ty.args[0], crate)}>" if ty.args else ty.head


def _render_adt_impl(adt: RustAdt, adts: RustAdts, crate: str) -> list[str]:
    path = crate + adt.path.removeprefix("crate")

    def shape(ctor: RustCtor) -> tuple[str, str, list[str]]:
        """Class name, Rust pattern / expression binding `f0, f1, ...`, and field names of `ctor`."""
        fields, wrapped = named_fields(adt, ctor, adts)
        body = ", ".join(f"{_rs_ident(name)}: f{i}" for i, (name, _) in enumerate(fields))
        braces = f" {{ {body} }}" if body else " {}"
        names = [name for name, _ in fields]
        if not adt.is_enum:
            return adt.name, path + braces, names
        head = f"{path}::{_rs_ident(ctor.name)}"
        if wrapped is not None:
            return ctor.name, f"{head}({crate}{wrapped.path.removeprefix('crate')}{braces})", names
        return ctor.name, head + braces, names

    lines = [
        f"impl Bridge for {path} {{",
        "    fn from_py(v: &Bound<'_, PyAny>, types: &Bound<'_, PyDict>) -> PyResult<Self> {",
    ]
    into: list[str] = []
    for ctor in adt.ctors:
        cls, rust, names = shape(ctor)
        quoted = ", ".join(f'"{n}"' for n in names)
        lines.append(f'        if is_class(v, types, "{cls}", &[{quoted}])? {{')
        lines += [f'            let f{i} = Bridge::from_py(&v.getattr("{n}")?, types)?;' for i, n in enumerate(names)]
        lines += [f"            return Ok({rust});", "        }"]
        values = ", ".join(f'("{n}", f{i}.into_py(types)?)' for i, n in enumerate(names))
        into.append(f'            {rust} => new_class(types, "{cls}", vec![{values}]),')
    expected = " | ".join(c.name for c in adt.ctors) if adt.is_enum else adt.name
    lines += [
        f'        wrong_type("{expected}", v)',
        "    }",
        "    fn into_py<'py>(self, types: &Bound<'py, PyDict>) -> PyResult<Bound<'py, PyAny>> {",
        "        match self {",
        *into,
        "        }",
        "    }",
        "}",
        "",
    ]
    return lines


def _render_bridged_fn(t: TargetSpec, crate: str, root: str, translation: TranslationReport) -> list[str]:
    """A `#[pyfunction]` with at least one parameter or result that needs `Bridge`."""
    sig = translation.rust_signatures.get(f"{crate}::{t.name}")
    if sig is None or len(sig.modes) != len(t.params):
        raise FFIBuildError(f"Charon reported no usable signature for `{t.name}`.")
    if "mut" in sig.modes or sig.returns_borrow or sig.is_generic:
        raise FFIBuildError(
            f"`{t.name}` takes `&mut` arguments, returns a borrow, or is generic; the Python FFI cannot call it."
        )
    params = ["_types: &Bound<'py, PyDict>"]
    body: list[str] = []
    args: list[str] = []
    for (pname, pty), mode in zip(t.params, sig.modes, strict=True):
        direct = _direct_type(pty, param=True)
        amp = "&" if mode == "ref" else ""
        if direct is None:
            params.append(f"{pname}: &Bound<'py, PyAny>")
            body.append(f"    let _{pname}: {_rs_type(parse_rust_type(pty), root)} = Bridge::from_py({pname}, _types)?;")
            args.append(f"{amp}_{pname}")
        elif direct.kind in ("slice", "vec"):
            params.append(f"{pname}: PyReadonlyArray1<'py, {direct.elem}>")
            owned = ".to_vec()" if direct.kind == "vec" else ""
            body.append(
                f'    let _{pname} = {pname}.as_slice().map_err(|_| PyValueError::new_err("array `{pname}` must be C-contiguous"))?{owned};'
            )
            args.append(f"{amp if direct.kind == 'vec' else ''}_{pname}")
        else:
            params.append(f"{pname}: {'Option<' + direct.elem + '>' if direct.kind == 'opt_scalar' else direct.elem}")
            args.append(f"{amp}{pname}")
    ret = _direct_type(t.ret_type, param=False)
    result = "_res.into_py(_types)"
    ret_ty = "Bound<'py, PyAny>"
    if ret is not None and ret.kind == "vec":
        ret_ty, result = f"Bound<'py, PyArray1<{ret.elem}>>", "Ok(_res.into_pyarray(_types.py()))"
    elif ret is not None and ret.kind == "opt_vec":
        ret_ty = f"Option<Bound<'py, PyArray1<{ret.elem}>>>"
        result = "Ok(_res.map(|v| v.into_pyarray(_types.py())))"
    elif ret is not None:
        ret_ty = {"unit": "()", "scalar": ret.elem, "opt_scalar": f"Option<{ret.elem}>"}[ret.kind]
        result = "Ok(_res)"
    return [
        "#[pyfunction]",
        f"fn {t.name}<'py>({', '.join(params)}) -> PyResult<{ret_ty}> {{",
        *body,
        f"    let _res = {root}::{t.name}({', '.join(args)});",
        f"    {result}",
        "}",
        "",
    ]


def _py_type(ty: RustType) -> str:
    if ty.head in SCALAR_INTS:
        return "int"
    if ty.head in ("Vec", "slice"):
        return f"list[{_py_type(ty.args[0])}]"
    if ty.head == "Option":
        return f"{_py_type(ty.args[0])} | None"
    if ty.head == "Box":
        return _py_type(ty.args[0])
    if ty.head == "tuple":
        return f"tuple[{', '.join(_py_type(a) for a in ty.args)}]"
    return ty.path.rsplit("::", 1)[-1] if ty.head == "adt" else ty.head


def _spec_type(ty: RustType) -> str:
    """The `ty` argument of `_to_spec`: Rust also accepts NumPy integers, so every integer is converted."""
    if ty.head in SCALAR_INTS:
        return "int"
    if ty.head in ("Vec", "slice"):
        return f"[{_spec_type(ty.args[0])}]"
    if ty.head in ("Option", "Box"):
        return _spec_type(ty.args[0])
    if ty.head == "tuple":
        return f"({', '.join(_spec_type(a) for a in ty.args)})"
    return repr(_py_type(ty)) if ty.head == "adt" else "None"


def _only_measured(spec_source: str) -> set[tuple[str, str]]:
    """`(function, parameter)` pairs that `@requires` uses only as `len(parameter)`.

    `len` of a NumPy array is exact, so these arrays need no conversion, which costs far more than most
    verified functions take. A comprehension variable of the same name counts as another use.
    """
    out: set[tuple[str, str]] = set()
    for fn in ast.parse(spec_source).body:
        if not isinstance(fn, ast.FunctionDef):
            continue
        rules = [d for d in fn.decorator_list if "requires" in ast.unparse(d).split("(")[0]]
        if not all(isinstance(d, ast.Call) and d.args and isinstance(d.args[0], ast.Lambda) for d in rules):
            continue
        nodes = [node for rule in rules for node in ast.walk(rule)]
        measured = [
            node.args[0].id
            for node in nodes
            if isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "len"
            and len(node.args) == 1
            and isinstance(node.args[0], ast.Name)
        ]
        used = [node.id for node in nodes if isinstance(node, ast.Name)]
        out |= {(fn.name, a.arg) for a in fn.args.args if used.count(a.arg) == measured.count(a.arg)}
    return out


def _render_py_types(bridge: _TypeBridge) -> list[str]:
    """Python dataclasses for the crate's own types.

    They are keyword-only because Rust and `spec.py` may declare the same fields in a different order.
    """
    lines: list[str] = []
    for cls in bridge.classes:
        lines += ["@dataclass(frozen=True, kw_only=True)", f"class {cls.name}:"]
        lines += [f"    {name}: {_py_type(ty)}" for name, ty in cls.fields] or ["    pass"]
        lines.append("")
    for adt in bridge.adts:
        if adt.is_enum:
            lines += [f"{adt.name}: TypeAlias = {' | '.join(c.name for c in adt.ctors)}", ""]
    entries = ", ".join(f'"{c.name}": {c.name}' for c in bridge.classes)
    lines += [
        f"_TYPES: dict[str, type] = {{{entries}}}",
        "",
        "def use_types(module: ModuleType) -> None:",
        '    """Return results as the identically named dataclasses of `module`."""',
        "    _TYPES.update({name: getattr(module, name, cls) for name, cls in _TYPES.items()})",
        "",
    ]
    return lines


def rust_pyo3_module_name(manifest: ProjectManifest) -> str:
    return f"_{manifest.safe_pkg_name}_py"


def generate_pyo3_cargo_toml(manifest: ProjectManifest, targets: Sequence[TargetSpec]) -> str:
    """Render deterministic `dist/py_bridge/Cargo.toml` referencing `../../rust`."""
    mod_name = rust_pyo3_module_name(manifest)
    crate = manifest.rust_crate_name
    need_np = _uses_numpy(targets)
    lines = [
        "# Auto-generated by `verleank ffi` — DO NOT EDIT.",
        "[package]",
        f'name = "{manifest.safe_pkg_name}_py"',
        'version = "0.1.0"',
        'edition = "2021"',
        "",
        "[lib]",
        f'name = "{mod_name}"',
        'crate-type = ["cdylib"]',
        "",
        "[dependencies]",
        f'{crate} = {{ path = "../../rust" }}',
        f'pyo3 = {{ version = "{PYO3_VERSION}", features = ["extension-module"] }}',
    ]
    if need_np:
        lines.append(f'numpy = "{RUST_NUMPY_VERSION}"')
    lines.extend(
        [
            "",
            "[profile.release]",
            "opt-level = 3",
            'lto = "thin"',
            "codegen-units = 1",
            "",
        ]
    )
    return "\n".join(lines)


def generate_pyo3_lib_rs(
    manifest: ProjectManifest, targets: Sequence[TargetSpec], translation: TranslationReport | None = None
) -> str:
    """Render deterministic, zero-`unsafe` `dist/py_bridge/src/lib.rs` bridging Python <-> verified Rust.

    `translation` supplies the crate's structs and enums; only targets that use them need it.
    """
    mod_name = rust_pyo3_module_name(manifest)
    crate = manifest.rust_crate_name
    need_np = _uses_numpy(targets)
    # `#[pyfunction]` also creates a module with the function's name. If the crate has the same name, only
    # absolute paths tell them apart. Other crates keep the short paths, so their locked bridge stays the same.
    same_name = any(t.name == crate for t in targets)
    root = f"::{crate}" if same_name else crate
    own = "crate::" if same_name else ""

    lines: list[str] = [
        "//! Auto-generated PyO3 + rust-numpy bridge for verified safe Rust (`verleank ffi`).",
        "//! Zero handwritten `unsafe`: borrows NumPy arrays as `&[T]` and returns `Vec<T>` zero-copy.",
        "",
        "use pyo3::exceptions::PyValueError;",
        "use pyo3::prelude::*;",
    ]
    bridge = _type_bridge(targets, translation)
    if bridge is not None:
        lines.append("use pyo3::exceptions::PyTypeError;")
        lines.append("use pyo3::types::{PyBool, PyDict, PyList, PySequence, PyString, PyTuple};")
    if need_np:
        lines.append("use numpy::{IntoPyArray, PyArray1, PyReadonlyArray1};")
    lines.append("")
    if bridge is not None and translation is not None:
        lines.extend(_BRIDGE_PRELUDE_RS.splitlines())
        lines.append("")
        for adt in bridge.adts:
            lines.extend(_render_adt_impl(adt, translation.rust_adts, root))

    for t in targets:
        if translation is not None and needs_type_bridge(t):
            lines.extend(_render_bridged_fn(t, crate, root, translation))
            continue
        parsed_params = [(pname, _parse_rust_ffi_type(pty)) for pname, pty in t.params]
        parsed_ret = _parse_rust_ffi_type(t.ret_type)
        needs_py = parsed_ret.kind in ("vec", "opt_vec") or any(
            pt.kind in ("slice", "vec") for _, pt in parsed_params
        )

        lt = "<'py>" if needs_py else ""
        fn_params: list[str] = []
        if parsed_ret.kind in ("vec", "opt_vec"):
            fn_params.append("py: Python<'py>")
        for pname, pt in parsed_params:
            if pt.kind == "scalar":
                fn_params.append(f"{pname}: {pt.elem}")
            elif pt.kind == "slice":
                fn_params.append(f"{pname}: PyReadonlyArray1<'py, {pt.elem}>")
            elif pt.kind == "vec":
                fn_params.append(f"{pname}: PyReadonlyArray1<'py, {pt.elem}>")
            elif pt.kind == "opt_scalar":
                fn_params.append(f"{pname}: Option<{pt.elem}>")
            else:
                raise FFIBuildError(f"Unsupported parameter type for `{t.name}.{pname}`: `{pt}`")

        if parsed_ret.kind == "scalar":
            ret_sig = f"PyResult<{parsed_ret.elem}>"
        elif parsed_ret.kind == "unit":
            ret_sig = "PyResult<()>"
        elif parsed_ret.kind == "vec":
            ret_sig = f"PyResult<Bound<'py, PyArray1<{parsed_ret.elem}>>>"
        elif parsed_ret.kind == "opt_scalar":
            ret_sig = f"PyResult<Option<{parsed_ret.elem}>>"
        elif parsed_ret.kind == "opt_vec":
            ret_sig = f"PyResult<Option<Bound<'py, PyArray1<{parsed_ret.elem}>>>>"
        else:
            raise FFIBuildError(f"Unsupported return type for `{t.name}`: `{t.ret_type}`")

        lines.append("#[pyfunction]")
        lines.append(f"fn {t.name}{lt}({', '.join(fn_params)}) -> {ret_sig} {{")
        call_args: list[str] = []
        for pname, pt in parsed_params:
            if pt.kind == "slice":
                lines.append(
                    f'    let _{pname}_slice = {pname}.as_slice().map_err(|_| PyValueError::new_err("array `{pname}` must be C-contiguous"))?;'
                )
                call_args.append(f"_{pname}_slice")
            elif pt.kind == "vec":
                lines.append(
                    f'    let _{pname}_vec = {pname}.as_slice().map_err(|_| PyValueError::new_err("array `{pname}` must be C-contiguous"))?.to_vec();'
                )
                call_args.append(f"_{pname}_vec")
            else:
                call_args.append(pname)
        lines.append(f"    let _res = {root}::{t.name}({', '.join(call_args)});")
        if parsed_ret.kind == "vec":
            lines.append("    Ok(_res.into_pyarray(py))")
        elif parsed_ret.kind == "opt_vec":
            lines.append("    Ok(_res.map(|v| v.into_pyarray(py)))")
        else:
            lines.append("    Ok(_res)")
        lines.append("}")
        lines.append("")

    lines.append("#[pymodule]")
    lines.append(f"fn {mod_name}(m: &Bound<'_, PyModule>) -> PyResult<()> {{")
    for t in targets:
        lines.append(f"    m.add_function(wrap_pyfunction!({own}{t.name}, m)?)?;")
    lines.append("    Ok(())")
    lines.append("}")
    lines.append("")
    return "\n".join(lines)


def read_py_spec(proj_dir: Path, manifest: ProjectManifest) -> str:
    """The text of `spec/spec.py`, or `""` when the project has another specification language."""
    path = proj_dir / "spec" / "spec.py"
    return path.read_text(encoding="utf-8") if manifest.spec_lang == "python" and path.exists() else ""


def generate_rust_python_wrapper(
    manifest: ProjectManifest,
    targets: Sequence[TargetSpec],
    lib_filename: str,
    translation: TranslationReport | None = None,
    *,
    spec_source: str = "",
) -> str:
    """Render typed, zero-copy Python/NumPy drop-in facade `dist/<pkg>_ffi.py`.

    - Accepts either `np.ndarray` (zero-copy when C-contiguous with matching dtype) or Python `list`.
    - If the user sets `CHECK_REQUIRES = True`: checks decidable `@requires` from `spec/spec.py` (when
      `--spec python`) before calling Rust and raises `ValueError`. The check sees exact Python values; an array is
      converted unless `spec_source` (the text of `spec/spec.py`) shows that only its length matters.
    """
    mod_name = rust_pyo3_module_name(manifest)
    need_np = _uses_numpy(targets)
    has_py_spec = manifest.spec_lang == "python"
    bridge = _type_bridge(targets, translation)
    only_measured = _only_measured(spec_source)

    lines: list[str] = [
        f'"""Auto-generated zero-copy Python/NumPy drop-in for verified Rust crate `{manifest.rust_crate_name}`."""',
        "",
        "from __future__ import annotations",
        "",
        "import importlib.util",
        *(["import operator"] if bridge is not None and has_py_spec else []),
        *(["import sys"] if has_py_spec else []),
        *(["import warnings"] if has_py_spec else []),
        *(["from dataclasses import dataclass"] if bridge is not None else []),
        "from pathlib import Path",
        "from types import ModuleType",
        "from typing import Any" if bridge is None else "from typing import Any, TypeAlias",
    ]
    if need_np:
        lines.append("")
        lines.append("import numpy as np")
    lines.extend(
        [
            "",
            f'_EXT_PATH = Path(__file__).resolve().parent / "{lib_filename}"',
            f'_EXT_SPEC = importlib.util.spec_from_file_location("{mod_name}", _EXT_PATH)',
            "if _EXT_SPEC is None or _EXT_SPEC.loader is None:",
            '    raise ImportError(f"Cannot load Rust PyO3 extension: {_EXT_PATH}")',
            "_NATIVE: ModuleType = importlib.util.module_from_spec(_EXT_SPEC)",
            "_EXT_SPEC.loader.exec_module(_NATIVE)",
            "",
        ]
    )

    if has_py_spec:
        lines.extend(
            [
                "_SPEC_PATH = Path(__file__).resolve().parent.parent / 'spec' / 'spec.py'",
                "_SPEC_MOD: ModuleType | None = None",
                "_PRE_CACHE: dict[str, tuple[tuple[Any, str], ...]] = {}",
                "",
                "def _load_spec_mod() -> ModuleType | None:",
                "    global _SPEC_MOD",
                "    if _SPEC_MOD is not None:",
                "        return _SPEC_MOD",
                "    if not _SPEC_PATH.exists():",
                "        return None",
                "    sp = importlib.util.spec_from_file_location('_verleank_rust_ffi_spec', _SPEC_PATH)",
                "    if sp is None or sp.loader is None:",
                "        return None",
                "    mod = importlib.util.module_from_spec(sp)",
                "    sys.modules[sp.name] = mod",
                "    sp.loader.exec_module(mod)",
                "    _SPEC_MOD = mod",
                "    return mod",
                "",
                *PY_CHECK_REQUIRES.splitlines(),
                "",
            ]
        )

    if bridge is not None:
        lines.extend(_render_py_types(bridge))
        if has_py_spec:
            lines.extend(render_spec_fields({c.name: [(f, _spec_type(ty)) for f, ty in c.fields] for c in bridge.classes}))
            lines.extend(["", *PY_TO_SPEC.splitlines(), ""])

    if need_np:
        lines.extend(
            [
                "_DTYPE_CACHE: dict[Any, Any] = {}",
                "",
                "def _as_c_array(x: Any, dtype: Any, name: str) -> Any:",
                "    dt = _DTYPE_CACHE.get(dtype)",
                "    if dt is None:",
                "        dt = np.dtype(dtype)",
                "        _DTYPE_CACHE[dtype] = dt",
                "    if isinstance(x, np.ndarray):",
                "        if x.ndim != 1:",
                "            raise ValueError(f'`{name}` must be a 1D array (got ndim={x.ndim})')",
                "        if x.dtype != dt:",
                "            raise TypeError(f'`{name}` must have dtype {dt} (got {x.dtype})')",
                "        return x if x.flags.c_contiguous else np.ascontiguousarray(x, dtype=dt)",
                "    arr = np.asarray(x, dtype=dt)",
                "    if arr.ndim != 1:",
                "        raise ValueError(f'`{name}` must be 1D')",
                "    return np.ascontiguousarray(arr, dtype=dt)",
                "",
            ]
        )

    for t in targets:
        bridged = needs_type_bridge(t)
        parsed_params = [(pname, _direct_type(pty, param=True)) for pname, pty in t.params]
        annotations = [
            f"{pname}: {_py_type(parse_rust_type(pty)) if direct is None else 'Any'}"
            for (pname, direct), (_, pty) in zip(parsed_params, t.params, strict=True)
        ]
        ret_is_direct = _direct_type(t.ret_type, param=False) is not None
        ret_ann = "Any" if ret_is_direct else _py_type(parse_rust_type(t.ret_type))
        lines.append(f"def {t.name}({', '.join(annotations)}) -> {ret_ann}:")
        lines.append(f'    """Verified Rust implementation of `{t.name}` via zero-copy PyO3 bridge."""')

        conv_names: list[str] = []
        spec_pre_exprs: list[str] = []
        for (pname, pt), (_, pty) in zip(parsed_params, t.params, strict=True):
            if pt is None:
                conv_names.append(pname)
                spec_pre_exprs.append(f"_to_spec({pname}, {_spec_type(parse_rust_type(pty))})")
            elif pt.kind in ("slice", "vec"):
                np_dtype, _ = _NUMPY_SCALAR_MAP[pt.elem]
                lines.append(f"    _{pname}_arr = _as_c_array({pname}, {np_dtype}, '{pname}')")
                conv_names.append(f"_{pname}_arr")
                exact = (t.name, pname) in only_measured
                spec_pre_exprs.append(f"_{pname}_arr" if exact else f"_{pname}_arr.tolist()")
            elif pt.kind == "scalar" and pt.elem == "bool":
                lines.append(f"    if not isinstance({pname}, bool):")
                lines.append(f"        raise TypeError('`{pname}` must be a bool')")
                conv_names.append(pname)
                spec_pre_exprs.append(pname)
            elif pt.kind == "scalar":
                lines.append(f"    if isinstance({pname}, bool):")
                lines.append(f"        raise TypeError('`{pname}` must be an int, not bool')")
                lines.append(f"    _{pname}_val = int({pname})")
                conv_names.append(f"_{pname}_val")
                spec_pre_exprs.append(f"_{pname}_val")
            else:
                conv_names.append(pname)
                spec_pre_exprs.append(pname if pt.elem == "bool" else f"None if {pname} is None else int({pname})")

        if has_py_spec and t.source_has_pre and t.pre_decidable:
            tup = (
                f"({spec_pre_exprs[0]},)"
                if len(spec_pre_exprs) == 1
                else f"({', '.join(spec_pre_exprs)})"
            )
            lines.append("    if CHECK_REQUIRES:")
            lines.append(f"        _check_requires('{t.name}', {tup})")

        call_args = ["_TYPES", *conv_names] if bridged else conv_names
        lines.append(f"    return _NATIVE.{t.name}({', '.join(call_args)})")
        lines.append("")

    return "\n".join(lines)


def _cargo_cdylib_path(bridge_dir: Path, mod_name: str) -> Path:
    sys_name = platform.system()
    if sys_name == "Darwin":
        fname = f"lib{mod_name}.dylib"
    elif sys_name == "Windows":
        fname = f"{mod_name}.dll"
    else:
        fname = f"lib{mod_name}.so"
    return bridge_dir / "target" / "release" / fname


def _pyo3_build_env(python_bin: str | None = None, *, native_cpu: bool = False) -> dict[str, str]:
    env = dict(os.environ)
    env["PYO3_PYTHON"] = python_bin or sys.executable
    if native_cpu:
        flags = env.get("RUSTFLAGS", "").strip()
        if "target-cpu=" not in flags:
            env["RUSTFLAGS"] = f"{flags} -C target-cpu=native".strip()
    return env


def build_rust_pyo3_library(
    proj_dir: Path,
    manifest: ProjectManifest,
    targets: Sequence[TargetSpec],
    *,
    translation: TranslationReport | None = None,
    offline: bool = False,
    python_bin: str | None = None,
    native_cpu: bool = False,
    timeout_s: float = 300.0,
) -> BuiltFFILibrary:
    """Generate and compile `dist/py_bridge` (PyO3 + rust-numpy) -> `dist/_<pkg>_py<EXT_SUFFIX>`."""
    cargo_bin = shutil.which("cargo")
    if cargo_bin is None:
        raise FFIBuildError("`cargo` executable not found on PATH.")

    out_dir = proj_dir / "dist"
    bridge_dir = out_dir / "py_bridge"
    (bridge_dir / "src").mkdir(parents=True, exist_ok=True)

    cargo_toml_path = bridge_dir / "Cargo.toml"
    lib_rs_path = bridge_dir / "src" / "lib.rs"
    cargo_toml_path.write_text(generate_pyo3_cargo_toml(manifest, targets), encoding="utf-8")
    lib_rs_path.write_text(generate_pyo3_lib_rs(manifest, targets, translation), encoding="utf-8")

    cmd = [cargo_bin, "build", "--release", "--manifest-path", str(cargo_toml_path)]
    if offline:
        cmd.append("--offline")
    proc = subprocess.run(
        cmd,
        cwd=bridge_dir,
        env=_pyo3_build_env(python_bin, native_cpu=native_cpu or manifest.bench_native_cpu),
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    if proc.returncode != 0:
        raise FFIBuildError(
            f"Rust PyO3 FFI build failed:\nCMD: {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )

    mod_name = rust_pyo3_module_name(manifest)
    built_cdylib = _cargo_cdylib_path(bridge_dir, mod_name)
    if not built_cdylib.exists():
        raise FFIBuildError(f"Expected compiled PyO3 cdylib missing: {built_cdylib}")

    ext_suffix = sysconfig.get_config_var("EXT_SUFFIX") or ".so"
    so_filename = f"{mod_name}{ext_suffix}"
    so_path = out_dir / so_filename
    shutil.copy2(built_cdylib, so_path)

    wrapper_path = out_dir / f"{manifest.safe_pkg_name}_ffi.py"
    wrapper_path.write_text(
        generate_rust_python_wrapper(
            manifest, targets, so_filename, translation, spec_source=read_py_spec(proj_dir, manifest)
        ),
        encoding="utf-8",
    )

    _ = extension_filename
    return BuiltFFILibrary(
        module_name=manifest.safe_pkg_name,
        so_path=so_path,
        wrapper_path=wrapper_path,
        c_shim_path=lib_rs_path,
        lean_export_path=None,
        init_symbol=f"PyInit_{mod_name}",
    )
