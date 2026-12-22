"""Rust structs / enums across the Python-spec bridge (`RustBridge.lean`), the PyO3 FFI and Rust PBT."""

from __future__ import annotations

import shutil
from dataclasses import dataclass
from pathlib import Path

import pytest
from hypothesis import find

from pyspec.ast_lower import lower_data_decls
from pyspec.ffi_gen import FFIBuildError
from verleank.aeneas import (
    AeneasError,
    RustSignature,
    TranslationReport,
    render_adt_bridges,
    resolve_aeneas_toolchain,
    rust_bridge_fn,
)
from verleank.analyze import _py_type_to_lean
from verleank.audit import audit_project
from verleank.ffi_cmd import build_project_ffi
from verleank.manifest import ProjectManifest, TargetSpec, load_locks, save_locks, sha256_file
from verleank.pbt import strategy_for_type
from verleank.pbt_runner import run_rust_pbt
from verleank.rust_ffi import generate_pyo3_lib_rs, generate_rust_python_wrapper
from verleank.rust_scaffold import init_rust_project, sync_rust_project
from verleank.rust_types import RustAdt, RustCtor, RustField, RustTypeError, parse_rust_type


def _has_e2e_toolchain() -> bool:
    if shutil.which("cargo") is None or shutil.which("lake") is None or shutil.which("bwrap") is None:
        return False
    try:
        resolve_aeneas_toolchain()
        return True
    except AeneasError:
        return False


_E2E = pytest.mark.skipif(not _has_e2e_toolchain(), reason="Requires cargo, lake, bwrap, and built Aeneas")


def _ctor(name: str, *fields: tuple[str | None, str]) -> RustCtor:
    return RustCtor(name, tuple(RustField(f, parse_rust_type(ty)) for f, ty in fields))


def _adts(*items: tuple[str, bool, list[RustCtor]]) -> dict[str, RustAdt]:
    return {
        f"crate::types::{name}": RustAdt(f"crate::types::{name}", f"Demo.types.{name}", is_enum, tuple(ctors))
        for name, is_enum, ctors in items
    }


_POINT_PY = """
from dataclasses import dataclass
from typing import TypeAlias

@dataclass(frozen=True)
class Point:
    x: int
    y: int
"""

_SHAPE_PY = (
    _POINT_PY
    + """
@dataclass(frozen=True)
class Dot:
    x: int
    y: int

@dataclass(frozen=True)
class Empty:
    pass

Shape: TypeAlias = Dot | Empty
"""
)


def _bridge(source: str, spec_type: str, adts: dict[str, RustAdt]) -> str:
    return "\n".join(render_adt_bridges([spec_type], lower_data_decls(source), adts))


def test_parse_rust_type() -> None:
    for text in ("i64", "Vec<u8>", "&[crate::types::Lit]", "(i64, Option<bool>)", "Vec<Vec<crate::a::B>>"):
        assert str(parse_rust_type(text)) == text
    for text in ("", "String", "&mut [i64]", "crate::G<i64>", "Vec<i64", "i64 i64", "f64", "&str"):
        with pytest.raises(RustTypeError):
            parse_rust_type(text)


def test_strategies_cover_recursive_types() -> None:
    @dataclass(frozen=True)
    class Chain:
        value: int
        rest: Chain | None

    Chain.__annotations__["rest"] = Chain | None
    chain = find(strategy_for_type(Chain), lambda c: c.rest is not None and c.rest.rest is not None)
    assert isinstance(chain.rest, Chain)


def test_tuple_types_bridge_in_both_nestings() -> None:
    assert _py_type_to_lean("tuple[int, list[bool], int | None]") == "(Int × (Array (Bool) × Option (Int)))"
    expected = (
        "(RustBridge.toSpecProd RustBridge.toSpecInt_I64 "
        "(RustBridge.toSpecProd RustBridge.toSpecBool RustBridge.toSpecInt_U8))"
    )
    assert rust_bridge_fn("I64 × Bool × U8", "(Int × (Bool × Int))") == expected


def test_lean_bridge_matches_fields_by_name_not_position() -> None:
    adts = _adts(("Point", False, [_ctor("mk", ("y", "i64"), ("x", "i64"))]))
    out = _bridge(_POINT_PY, "Point", adts)
    assert "x := (toSpecInt_I64 r.x)" in out and "y := (toSpecInt_I64 r.y)" in out

    # A struct-like variant is positional in Aeneas's output: `x` is the second payload here.
    adts = _adts(("Shape", True, [_ctor("Empty"), _ctor("Dot", ("y", "i64"), ("x", "i32"))]))
    assert "| .Dot a0 a1 => .Dot (toSpecInt_I32 a1) (toSpecInt_I64 a0)" in _bridge(_SHAPE_PY, "Array (Shape)", adts)


@pytest.mark.parametrize(
    ("adts", "message"),
    [
        ({}, "exactly one Rust type named `Point`"),
        (_adts(("Point", False, [_ctor("mk", ("x", "i64"), ("z", "i64"))])), "must agree by name"),
        (_adts(("Point", False, [_ctor("mk", ("x", "i64"))])), "must agree by name"),
        (_adts(("Point", False, [_ctor("mk", (None, "i64"), (None, "i64"))])), "unnamed fields"),
        (_adts(("Point", False, [_ctor("mk", ("x", "bool"), ("y", "i64"))])), "field `x`"),
        (_adts(("Point", True, [_ctor("x"), _ctor("y")])), "must be a struct"),
    ],
)
def test_lean_bridge_rejects_mismatched_structs(adts: dict[str, RustAdt], message: str) -> None:
    with pytest.raises(AeneasError, match=message):
        _bridge(_POINT_PY, "Point", adts)


def test_lean_bridge_rejects_mismatched_variants_and_unnamed_payloads() -> None:
    with pytest.raises(AeneasError, match="variants"):
        _bridge(_SHAPE_PY, "Shape", _adts(("Shape", True, [_ctor("Empty")])))
    with pytest.raises(AeneasError, match="unnamed fields"):
        _bridge(_SHAPE_PY, "Shape", _adts(("Shape", True, [_ctor("Empty"), _ctor("Dot", (None, "i64"), (None, "i64"))])))


def _ffi_manifest(param: str, ret: str = "bool") -> ProjectManifest:
    return ProjectManifest(
        name="demo",
        spec_lang="lean",
        impl_lang="rust",
        rust_crate_name="demo",
        rust_namespace="Demo",
        targets=[
            TargetSpec(name="f", body="stub", contract="prop", params=[("v", param)], ret_type=ret, impl="rust", ffi=True)
        ],
    )


def _translation(adts: dict[str, RustAdt], mode: str = "value") -> TranslationReport:
    sig = RustSignature(modes=("ref" if mode == "ref" else "value",), returns_unit=False, returns_borrow=False, is_generic=False)
    return TranslationReport("demo", "Demo", "", "", [], "", "", "", {"demo::f": sig}, adts)


def test_pyo3_bridge_builds_structs_by_name_and_borrows_when_rust_does() -> None:
    adts = _adts(("Point", False, [_ctor("mk", ("y", "i64"), ("type", "i64"))]))
    m = _ffi_manifest("crate::types::Point")
    lib_rs = generate_pyo3_lib_rs(m, m.targets, _translation(adts, "ref"))
    assert "demo::types::Point { y: f0, r#type: f1 }" in lib_rs
    assert "demo::f(&_v)" in lib_rs
    wrapper = generate_rust_python_wrapper(m, m.targets, "x.so", _translation(adts))
    assert "class Point:\n    y: int\n    type: int" in wrapper and "kw_only=True" in wrapper
    compile(wrapper, "wrapper", "exec")


@pytest.mark.parametrize(
    ("param", "adts", "message"),
    [
        ("Option<Option<i64>>", {}, "only one `None`"),
        ("(i64,)", {}, "2 to 6 elements"),
        ("crate::types::P", _adts(("P", False, [_ctor("mk", ("from", "i64"))])), "Python keyword"),
        ("crate::types::P", _adts(("P", False, [_ctor("mk", (None, "i64"))])), "unnamed fields"),
        (
            "(crate::types::A, crate::types::B)",
            _adts(("A", True, [_ctor("X", ("n", "i64"))]), ("B", True, [_ctor("X", ("n", "bool"))])),
            "named `X`",
        ),
    ],
)
def test_pyo3_bridge_rejects_ambiguous_types(param: str, adts: dict[str, RustAdt], message: str) -> None:
    m = _ffi_manifest(param)
    with pytest.raises(FFIBuildError, match=message):
        generate_pyo3_lib_rs(m, m.targets, _translation(adts))


_SPEC_PY = '''
from __future__ import annotations

from dataclasses import dataclass
from typing import TypeAlias

from pyspec import ensures, requires, spec, target


@dataclass(frozen=True)
class Point:
    x: int
    y: int


@dataclass(frozen=True)
class Circle:
    center: Point
    radius: int


@dataclass(frozen=True)
class Mark:
    x: int
    y: int


@dataclass(frozen=True)
class Empty:
    pass


Shape: TypeAlias = Circle | Mark | Empty


@dataclass(frozen=True)
class Leaf:
    pass


@dataclass(frozen=True)
class Node:
    left: Tree
    value: int
    right: Tree


Tree: TypeAlias = Leaf | Node


@spec
def anchor(shape: Shape) -> Point:
    match shape:
        case Circle(center=c, radius=_):
            return c
        case Mark(x=x, y=y):
            return Point(x, y)
        case Empty():
            return Point(0, 0)


@spec
def fits(shape: Shape) -> bool:
    match shape:
        case Circle(center=_, radius=r):
            return 0 <= r and r < 4294967296
        case Mark(x=_, y=_):
            return True
        case Empty():
            return True


@target
@requires(lambda shape: fits(shape))
@ensures(lambda shape, res: res == anchor(shape))
def locate(shape: Shape) -> Point: ...


@target
@ensures(lambda p, res: res == Mark(p.x, p.y))
def mark(p: Point) -> Shape: ...


@target
@ensures(lambda points, res: res == (points, len(points)))
def keep(points: list[Point]) -> tuple[list[Point], int]: ...


@target
@ensures(lambda left, value, res: res == Node(left, value, Leaf()))
def graft(left: Tree, value: int) -> Tree: ...
'''

_TYPES_RS = """
pub struct Point { pub y: i64, pub x: i64 }

pub enum Shape { Empty, Mark(Point), Circle { radius: u32, center: Point } }

pub enum Tree { Leaf, Node { right: Box<Tree>, left: Box<Tree>, value: i64 } }
"""

_LIB_RS = """
pub mod types;
use types::{Point, Shape, Tree};

pub fn locate(shape: &Shape) -> Point {
    match shape {
        Shape::Circle { radius: _, center } => Point { x: center.x, y: center.y },
        Shape::Mark(p) => Point { x: p.x, y: p.y },
        Shape::Empty => Point { x: 0, y: 0 },
    }
}

pub fn mark(p: Point) -> Shape {
    Shape::Mark(p)
}

pub fn keep(points: Vec<Point>) -> (Vec<Point>, usize) {
    let n = points.len();
    (points, n)
}

pub fn graft(left: Tree, value: i64) -> Tree {
    Tree::Node { left: Box::new(left), value, right: Box::new(Tree::Leaf) }
}
"""

_PROOFS = {
    "locate": "  cases shape <;> simp [Shapes.locate, GeneratedSpec.locate_post, GeneratedSpec.anchor]",
    "mark": "  simp [Shapes.mark, GeneratedSpec.mark_post]",
    "keep": (
        "  simp [Shapes.keep, GeneratedSpec.keep_post, RustBridge.toSpecVec, RustBridge.toSpecProd, "
        "RustBridge.toSpecInt_Usize]"
    ),
    "graft": "  simp [Shapes.graft, GeneratedSpec.graft_post]",
}


def _prove_from_challenge(proj: Path) -> None:
    """Copy the locked theorem statements and fill in each proof."""
    text = (proj / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    head, *theorems = text.split("theorem ")
    done = [t.replace("  sorry", _PROOFS[t.split("_correct", 1)[0]]) for t in theorems]
    imports = head.split("/-!", 1)[0]
    body = "theorem ".join(["open Aeneas Aeneas.Std Result\n\n", *done])
    (proj / "lean" / "Proof.lean").write_text(imports + body, encoding="utf-8")


@_E2E
def test_e2e_structs_and_enums_from_python_spec_to_ffi_and_audit(tmp_path: Path) -> None:
    proj = tmp_path / "shapes"
    init_rust_project(proj, spec_lang="python", spec_mode="direct")
    (proj / "spec" / "spec.py").write_text(_SPEC_PY, encoding="utf-8")
    (proj / "rust" / "src" / "types.rs").write_text(_TYPES_RS, encoding="utf-8")
    (proj / "rust" / "src" / "lib.rs").write_text(_LIB_RS, encoding="utf-8")
    (proj / "rust" / "tests" / "domain_pbt.rs").write_text("", encoding="utf-8")
    sync_rust_project(proj)
    _prove_from_challenge(proj)

    ffi = build_project_ffi(proj, run_pbt=True)
    assert ffi.pbt_outcome is not None and ffi.pbt_outcome.passed, ffi.pbt_outcome
    m = ffi.built.load_module()
    center = m.Point(x=1, y=2)
    assert m.locate(m.Circle(center=center, radius=3)) == center
    assert m.mark(center) == m.Mark(x=1, y=2)
    assert m.keep([center]) == ([center], 1)
    tree = m.graft(m.Node(left=m.Leaf(), value=7, right=m.Leaf()), 8)
    assert (tree.left.value, tree.value, tree.right) == (7, 8, m.Leaf())
    setattr(m, "CHECK_REQUIRES", True)
    with pytest.raises(ValueError, match="Precondition"):  # `fits` uses `match`
        m.locate(m.Circle(center=center, radius=-1))
    for bad in (m.Mark(x=1, y=2), m.Point(x=True, y=2), (1, 2)):
        with pytest.raises(TypeError):
            m.mark(bad)

    audit = audit_project(proj)
    assert audit.passed, audit.format_text()

    # A bridge that swaps two same-typed fields is refused even when its lock was refreshed.
    bridge = proj / "lean" / "RustBridge.lean"
    text = bridge.read_text(encoding="utf-8")
    swapped = text.replace("x := (toSpecInt_I64 r.x)", "x := (toSpecInt_I64 r.y)")
    assert swapped != text
    bridge.chmod(0o644)
    bridge.write_text(swapped, encoding="utf-8")
    locks = load_locks(proj)
    locks.files["lean/RustBridge.lean"] = sha256_file(bridge)
    save_locks(proj, locks)
    checks = {c.name: c for c in audit_project(proj, skip_pbt=True).checks}
    assert not checks["retranslate_determinism"].passed
    assert "RustBridge.lean" in checks["retranslate_determinism"].details


@_E2E
def test_e2e_sync_rejects_renamed_field(tmp_path: Path) -> None:
    proj = tmp_path / "shapes"
    init_rust_project(proj, spec_lang="python", spec_mode="direct")
    (proj / "spec" / "spec.py").write_text(_SPEC_PY, encoding="utf-8")
    (proj / "rust" / "src" / "types.rs").write_text(_TYPES_RS.replace("radius", "size"), encoding="utf-8")
    (proj / "rust" / "src" / "lib.rs").write_text(_LIB_RS.replace("radius", "size"), encoding="utf-8")
    with pytest.raises(AeneasError, match=r"`Shape.Circle`: Python fields .*radius.* do not match"):
        sync_rust_project(proj)


@_E2E
def test_e2e_rust_spec_pbt_generates_structs_and_enums(tmp_path: Path) -> None:
    proj = tmp_path / "shapes"
    init_rust_project(proj, spec_lang="rust", spec_mode="direct")
    (proj / "rust" / "src" / "types.rs").write_text(_TYPES_RS, encoding="utf-8")
    (proj / "rust" / "src" / "spec.rs").write_text(
        """
use crate::types::{Point, Shape, Tree};

pub fn locate_post(shape: &Shape, res: &Point) -> bool {
    match shape {
        Shape::Circle { radius: _, center } => res.x == center.x && res.y == center.y,
        Shape::Mark(p) => res.x == p.x && res.y == p.y,
        Shape::Empty => res.x == 0 && res.y == 0,
    }
}

pub fn depth_post(tree: &Tree, res: u32) -> bool {
    match tree {
        Tree::Leaf => res == 0,
        Tree::Node { .. } => res == 1,
    }
}
""",
        encoding="utf-8",
    )
    wrong = _LIB_RS.replace("Shape::Mark(p) => Point { x: p.x, y: p.y }", "Shape::Mark(p) => Point { x: p.y, y: p.x }")
    extra = "\npub fn depth(tree: &Tree) -> u32 { match tree { Tree::Leaf => 0, Tree::Node { .. } => 1 } }\n"
    lib = proj / "rust" / "src" / "lib.rs"
    lib.write_text((_LIB_RS + extra).replace("pub mod types;", "pub mod types;\npub mod spec;"), encoding="utf-8")
    (proj / "rust" / "tests" / "domain_pbt.rs").write_text("", encoding="utf-8")
    sync_rust_project(proj)
    harness = (proj / "rust" / "tests" / "spec_pbt.rs").read_text(encoding="utf-8")
    assert "skipped `depth`" in harness and "`Tree` needs a handwritten `Arbitrary`" in harness
    good = run_rust_pbt(proj)
    assert good.passed, good.output

    lib.write_text((wrong + extra).replace("pub mod types;", "pub mod types;\npub mod spec;"), encoding="utf-8")
    bad = run_rust_pbt(proj)
    assert not bad.passed and "violated `spec::locate_post`" in bad.output
