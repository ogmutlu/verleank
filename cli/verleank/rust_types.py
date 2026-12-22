"""User-defined Rust types (`struct` / `enum`) as extracted by Charon.

Aeneas drops the field names of enum payloads in its Lean output, so the names come from Charon's
LLBC. They are what `RustBridge.lean` and the PyO3 bridge match against Python dataclasses: two
fields of the same type can only be told apart by name, so a type whose fields have no names is
rejected instead of being matched by position.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import Any

SCALAR_INTS: frozenset[str] = frozenset(
    f"{sign}{width}" for sign in "iu" for width in ("8", "16", "32", "64", "128", "size")
)


class RustTypeError(ValueError):
    """A Rust type has no unambiguous Python counterpart."""


@dataclass(frozen=True)
class RustType:
    """`head` is a scalar name, `Vec`, `Option`, `Box`, `slice`, `tuple`, `adt` or `unsupported`."""

    head: str
    args: tuple[RustType, ...] = ()
    path: str = ""  # `crate::types::Point` for `adt`; the offending text for `unsupported`

    def __str__(self) -> str:
        if self.head in ("adt", "unsupported"):
            return self.path
        if self.head == "tuple":
            inner = ", ".join(str(a) for a in self.args)
            return f"({inner},)" if len(self.args) == 1 else f"({inner})"
        if self.head == "slice":
            return f"&[{self.args[0]}]"
        return f"{self.head}<{self.args[0]}>" if self.args else self.head


@dataclass(frozen=True)
class RustField:
    name: str | None  # `None` for positional fields
    ty: RustType


@dataclass(frozen=True)
class RustCtor:
    """The single constructor of a struct, or one enum variant."""

    name: str
    fields: tuple[RustField, ...]


@dataclass(frozen=True)
class RustAdt:
    path: str  # `crate::types::Point`
    lean_name: str  # `MyCrate.types.Point`
    is_enum: bool
    ctors: tuple[RustCtor, ...]
    is_generic: bool = False

    @property
    def name(self) -> str:
        return self.path.rsplit("::", 1)[-1]


RustAdts = Mapping[str, RustAdt]


def named_fields(adt: RustAdt, ctor: RustCtor, adts: RustAdts) -> tuple[tuple[tuple[str, RustType], ...], RustAdt | None]:
    """The named fields of `ctor`, and the struct they live in when the variant only wraps one.

    `Sat { model: Vec<bool> }` and `Sat(Sat)` with `struct Sat { model: Vec<bool> }` both describe a
    Python variant class `Sat` with a field `model`.
    """
    where = f"`{adt.path}::{ctor.name}`" if adt.is_enum else f"`{adt.path}`"
    fields = ctor.fields
    wrapped: RustAdt | None = None
    if adt.is_enum and len(fields) == 1 and fields[0].name is None and fields[0].ty.head == "adt":
        inner = adts.get(fields[0].ty.path)
        if inner is not None and not inner.is_enum:
            wrapped, fields = inner, inner.ctors[0].fields
    named = tuple((f.name, f.ty) for f in fields if f.name is not None)
    if len(named) != len(fields):
        raise RustTypeError(f"{where} has unnamed fields; give them names so they can be matched with Python fields.")
    return named, wrapped


def parse_llbc_adts(
    translated: Mapping[str, Any],
    *,
    crate: str,
    lean_names: Mapping[str, str],
    resolve: Callable[[Any], Any],
) -> dict[str, RustAdt]:
    """Read the crate's own structs and enums. `lean_names` maps Rust paths to Aeneas's Lean names."""

    def path_of(decl: Mapping[str, Any]) -> str | None:
        name = decl["item_meta"]["name"]
        if not all(isinstance(e, dict) and "Ident" in e for e in name):
            return None
        return "::".join(str(e["Ident"][0]) for e in name)

    decls = [d for d in translated.get("type_decls", []) if isinstance(d, dict)]
    paths = {d["def_id"]: path_of(d) for d in decls}

    def local(path: str) -> str:
        return "crate" + path[len(crate) :]

    def ty_of(node: Any) -> RustType:
        node = resolve(node)
        if isinstance(node, dict) and len(node) == 1:
            key, val = next(iter(node.items()))
            if key == "Scalar":
                if val == "Bool":
                    return RustType("bool")
                if isinstance(val, dict) and isinstance(val.get("Integer"), dict):
                    return RustType(str(next(iter(val["Integer"].values()))).lower())
            if key == "Adt":
                args = tuple(ty_of(t) for t in val["generics"]["types"])
                if val.get("builtin") == "Tuple":
                    return RustType("tuple", args)
                if val.get("builtin") == "Box":
                    return RustType("Box", args[:1])
                path = paths.get(val.get("id"))
                if path in ("alloc::vec::Vec", "core::option::Option", "alloc::boxed::Box"):
                    return RustType(path.rsplit("::", 1)[-1], args[:1])
                if path is not None and path.startswith(f"{crate}::"):
                    return RustType("adt", args, local(path))
                return RustType("unsupported", path=path or "an anonymous type")
            return RustType("unsupported", path=f"a type of kind `{key}`")
        return RustType("unsupported", path="an unknown type")

    def fields_of(raw: Any) -> tuple[RustField, ...]:
        return tuple(RustField(None if f["is_positional"] else str(f["name"]), ty_of(f["ty"])) for f in raw)

    out: dict[str, RustAdt] = {}
    for d in decls:
        path, kind = paths[d["def_id"]], d["kind"]
        if not d["item_meta"].get("is_local") or path is None or path not in lean_names or not isinstance(kind, dict):
            continue
        if "Struct" in kind:
            ctors = (RustCtor("mk", fields_of(kind["Struct"])),)
        elif "Enum" in kind:
            ctors = tuple(RustCtor(str(v["name"]), fields_of(v["fields"])) for v in kind["Enum"])
        else:
            continue
        generics = d["generics"]
        out[local(path)] = RustAdt(
            path=local(path),
            lean_name=lean_names[path],
            is_enum="Enum" in kind,
            ctors=ctors,
            is_generic=any(generics.get(k) for k in ("regions", "types", "const_generics", "trait_clauses")),
        )
    return out


_RUST_TOKEN_RE = re.compile(r"\s*([A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*|[<>()\[\],&])")


def parse_rust_type(text: str) -> RustType:
    """Parse the surface syntax used in `verleank.toml` (`&[crate::types::Lit]`, `(i64, bool)`, ...)."""
    toks: list[str] = []
    pos = 0
    while pos < len(text.rstrip()):
        m = _RUST_TOKEN_RE.match(text, pos)
        if m is None:
            raise RustTypeError(f"Rust type `{text}` is not supported.")
        toks.append(m.group(1))
        pos = m.end()
    toks.append("")
    i = 0

    def take(expected: str | None = None) -> str:
        nonlocal i
        tok = toks[i]
        if tok == "" or (expected is not None and tok != expected):
            raise RustTypeError(f"Rust type `{text}` is not supported.")
        i += 1
        return tok

    def parse() -> RustType:
        tok = take()
        if tok == "&":
            take("[")
            elem = parse()
            take("]")
            return RustType("slice", (elem,))
        if tok == "(":
            items: list[RustType] = []
            while toks[i] != ")":
                items.append(parse())
                if toks[i] != ")":
                    take(",")
            take(")")
            return RustType("tuple", tuple(items))
        if tok in ("Vec", "Option", "Box"):
            take("<")
            elem = parse()
            take(">")
            return RustType(tok, (elem,))
        if tok in SCALAR_INTS or tok == "bool":
            return RustType(tok)
        if tok.startswith("crate::") and toks[i] != "<":
            return RustType("adt", path=tok)
        raise RustTypeError(f"Rust type `{text}` is not supported.")

    ty = parse()
    if toks[i] != "":
        raise RustTypeError(f"Rust type `{text}` is not supported.")
    return ty


def rust_type_to_lean(ty: RustType, adts: RustAdts) -> str:
    """The Lean type Aeneas gives a field of this Rust type (`Box<T>` is just `T`)."""
    if ty.head == "bool":
        return "Bool"
    if ty.head in SCALAR_INTS:
        return ty.head.capitalize()
    if ty.head == "Box":
        return rust_type_to_lean(ty.args[0], adts)
    if ty.head in ("Vec", "Option"):
        head = "alloc.vec.Vec" if ty.head == "Vec" else "Option"
        return f"{head} ({rust_type_to_lean(ty.args[0], adts)})"
    if ty.head == "tuple":
        return "(" + " × ".join(rust_type_to_lean(a, adts) for a in ty.args) + ")" if ty.args else "Unit"
    adt = adts.get(ty.path)
    if ty.head == "adt" and adt is not None and not adt.is_generic:
        return adt.lean_name
    raise RustTypeError(f"field type `{ty}` is not supported.")
