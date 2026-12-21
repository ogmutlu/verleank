"""Tests for the optional Rust + Aeneas frontend (`verleank init --from rust`).

Offline unit tests (always run): manifest / lock round-trips and backward compatibility, the
safe-Rust scanner and crate policy, CLI rejections, `translation.json` / LLBC parsing, locked
declaration snapshots, Lake config rendering, `Challenge.lean` / `Proof.lean` / `spec_pbt.rs`
rendering, target analysis, and the locked-spec closure check.

End-to-end tests (auto-skipped unless `cargo`, `lake`, `bwrap`, Charon, and a built Aeneas
checkout are available) drive the real CLI through `init -> sync -> implement -> pbt ->
translate -> prove -> audit` for both spec modes and exercise the anti-cheating gates.
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path

import pytest

from verleank.aeneas import (
    AeneasError,
    AeneasToolchain,
    RustSignature,
    TranslationReport,
    diff_locked_decls,
    extract_decl_sources,
    extract_locked_decl_hashes,
    lean_type_to_rust_type,
    owning_declaration,
    parse_llbc_signatures,
    parse_translation_json,
    pascal_case,
    render_aeneas_lake_manifest,
    render_aeneas_lakefile,
    resolve_aeneas_toolchain,
)
from verleank.analyze import (
    AnalysisError,
    RustEnvDecl,
    analyze_rust_project,
    check_locked_spec_closure,
    parse_rust_env_payload,
    render_rust_env_inspector,
)
from verleank.audit import audit_project
from verleank.cli import main as cli_main
from verleank.manifest import (
    LockState,
    ProjectManifest,
    TargetSpec,
    dump_manifest,
    load_locks,
    load_manifest,
    save_manifest,
)
from verleank.rust_scaffold import (
    RUST_AUTOGEN_HEADER,
    extract_rust_fn_signatures,
    render_missing_target_stubs,
    render_rust_challenge,
    render_rust_proof_stub,
    render_spec_pbt_rs,
    rust_namespace_for,
)
from verleank.scaffold import PLACEHOLDER_MARKER
from verleank.scanner import (
    scan_rust_banned_constructs,
    strip_rust_comments_and_strings,
    validate_rust_crate_policy,
)

# ---------------------------------------------------------------------------
# Offline: manifest + locks
# ---------------------------------------------------------------------------


def _rust_manifest(spec_lang: str = "lean", *, lock_impl: bool = False) -> ProjectManifest:
    return ProjectManifest(
        name="demo",
        spec_lang="rust" if spec_lang == "rust" else "lean",
        impl_lang="rust",
        rust_crate_name="demo_crate",
        rust_namespace="DemoCrate",
        lock_impl=lock_impl,
    )


def test_manifest_rust_roundtrip_and_backward_compat(tmp_path: Path) -> None:
    manifest = _rust_manifest("rust", lock_impl=True)
    manifest.targets.append(
        TargetSpec(
            name="isqrt",
            body="executable",
            contract="bool",
            params=[("n", "u64")],
            ret_type="u64",
            lean_params=[("n", "U64")],
            lean_ret_type="U64",
            impl="rust",
            ffi=False,
            has_post=True,
        )
    )
    save_manifest(tmp_path, manifest)
    loaded = load_manifest(tmp_path)
    assert loaded.is_rust_project and loaded.impl_lang == "rust"
    assert loaded.spec_lang == "rust" and loaded.effective_spec_mode == "direct"
    assert loaded.lock_impl is True
    assert (loaded.rust_crate_name, loaded.rust_namespace) == ("demo_crate", "DemoCrate")
    assert loaded.targets[0].impl == "rust" and loaded.targets[0].ffi is False
    assert loaded.needs_rust_impl and not loaded.needs_lean_impl
    assert loaded.mode_summary == "spec=rust, impl=rust (spec_mode=direct, lock_impl)"
    assert _rust_manifest().mode_summary == "spec=lean, impl=rust"
    assert _rust_manifest(lock_impl=True).mode_summary == "spec=lean, impl=rust (lock_impl)"

    # Python / Lean manifests are byte-for-byte free of Rust-only keys.
    py_toml = dump_manifest(ProjectManifest(name="p", spec_lang="python", impl_lang="lean"))
    assert "[rust]" not in py_toml and "spec_source" not in py_toml
    py_dir = tmp_path / "py"
    py_dir.mkdir()
    save_manifest(py_dir, ProjectManifest(name="p", spec_lang="python", impl_lang="lean"))
    py_loaded = load_manifest(py_dir)
    assert not py_loaded.is_rust_project and py_loaded.spec_lang == "python"
    assert py_loaded.impl_lang == "lean" and py_loaded.rust_namespace == ""

    # Locks: `rust_locked_decls` is emitted only when present and survives a round-trip.
    plain = LockState(files={"a": "1"})
    assert "rust_locked_decls" not in plain.to_json()
    rust_locks = LockState(files={"a": "1"}, rust_locked_decls={"Ns.spec.f_post": "abc"})
    assert LockState.from_json(rust_locks.to_json()).rust_locked_decls == {"Ns.spec.f_post": "abc"}
    assert LockState.from_json('{"files": {}}').rust_locked_decls == {}


# ---------------------------------------------------------------------------
# Offline: safe-Rust scanner and crate policy
# ---------------------------------------------------------------------------


def _rules(source: str, *, allow_todo: bool = False) -> set[str]:
    return {v.rule for v in scan_rust_banned_constructs(source, "rust/src/lib.rs", allow_todo=allow_todo)}


def test_rust_scanner_strips_comments_and_literals() -> None:
    src = (
        'fn f<\'a>(x: &\'a str) -> char { let _s = "unsafe { } // not code"; \'u\' }\n'
        "// unsafe fn hidden() {}\n"
        "/* extern \"C\" { /* nested unsafe */ } */\n"
        'fn g() -> &\'static str { r#"todo!() #[cfg(feature = "x")]"# }\n'
    )
    cleaned = strip_rust_comments_and_strings(src)
    assert "unsafe" not in cleaned and "extern" not in cleaned and "todo" not in cleaned
    assert cleaned.count("\n") == src.count("\n")
    assert "'a" in cleaned  # lifetimes survive
    assert _rules(src) == set()


def test_rust_scanner_flags_escapes() -> None:
    assert "unsafe" in _rules("pub fn f(p: *const u8) -> u8 { unsafe { *p } }")
    assert "raw_pointer" in _rules("pub fn f(p: *const u8) -> usize { p as usize }")
    assert "extern" in _rules('extern "C" { fn abs(x: i32) -> i32; }')
    assert "no_mangle" in _rules("#[no_mangle]\npub fn f() {}")
    assert "path_attr" in _rules('#[path = "evil.rs"]\nmod spec;')
    assert "include_macro" in _rules('include!("evil.rs");')
    assert "env_macro" in _rules('const X: &str = env!("HOME");')
    assert "transmute" in _rules("fn f(x: u32) -> f32 { core::mem::transmute(x) }")
    assert "allow_unsafe_code" in _rules("#![allow(unsafe_code)]")
    assert "cfg_attribute" in _rules("#[cfg(not(charon))]\npub fn f() -> u8 { 1 }")
    assert "cfg_attribute" in _rules('#[cfg(feature = "fast")]\npub fn f() -> u8 { 1 }')
    assert "cfg_attr" in _rules("#[cfg_attr(test, inline)]\npub fn f() {}")
    assert "cfg_macro" in _rules("pub fn f() -> bool { cfg!(debug_assertions) }")
    assert "inline_asm" in _rules('fn f() { core::arch::asm!("nop"); }')
    # Exactly `#[cfg(test)]` is the only tolerated conditional compilation.
    assert _rules("#[cfg(test)]\nmod tests { #[test] fn t() {} }") == set()
    # `todo!()` is fine while scaffolding and fatal at audit time.
    assert _rules("pub fn f() -> u8 { todo!() }", allow_todo=True) == set()
    assert _rules("pub fn f() -> u8 { todo!() }") == {"todo"}
    assert _rules("pub fn f() -> u8 { unimplemented!() }") == {"todo"}


def _write_crate(rust_dir: Path, lib: str = "pub fn f() -> u8 { 1 }\n", cargo_extra: str = "") -> None:
    (rust_dir / "src").mkdir(parents=True, exist_ok=True)
    (rust_dir / "Cargo.toml").write_text(
        '[package]\nname = "demo_crate"\nversion = "0.1.0"\nedition = "2021"\n' + cargo_extra,
        encoding="utf-8",
    )
    (rust_dir / "src" / "lib.rs").write_text(lib, encoding="utf-8")


def test_rust_crate_policy(tmp_path: Path) -> None:
    rust_dir = tmp_path / "proj" / "rust"
    _write_crate(rust_dir)
    assert validate_rust_crate_policy(rust_dir) == []

    (rust_dir / "build.rs").write_text("fn main() {}\n", encoding="utf-8")
    assert {v.rule for v in validate_rust_crate_policy(rust_dir)} == {"build_script"}
    (rust_dir / "build.rs").unlink()

    (rust_dir / ".cargo").mkdir()
    (rust_dir / ".cargo" / "config.toml").write_text('[build]\nrustflags = ["--cfg", "x"]\n', encoding="utf-8")
    assert {v.rule for v in validate_rust_crate_policy(rust_dir)} == {"cargo_config"}
    shutil.rmtree(rust_dir / ".cargo")

    # Cargo also reads `.cargo/config*` from parent directories (the project root).
    (rust_dir.parent / ".cargo").mkdir()
    (rust_dir.parent / ".cargo" / "config").write_text("[build]\n", encoding="utf-8")
    assert [v.file for v in validate_rust_crate_policy(rust_dir)] == [".cargo/config"]
    shutil.rmtree(rust_dir.parent / ".cargo")

    _write_crate(rust_dir, cargo_extra='[lib]\nproc-macro = true\npath = "src/other.rs"\n')
    assert {v.rule for v in validate_rust_crate_policy(rust_dir)} == {"proc_macro", "lib_path"}
    _write_crate(rust_dir, cargo_extra='build = "custom_build.rs"\n')
    assert {v.rule for v in validate_rust_crate_policy(rust_dir)} == {"build_script"}

    _write_crate(rust_dir, lib="pub mod inner;\npub fn f() -> u8 { todo!() }\n")
    (rust_dir / "src" / "inner.rs").write_text("pub fn g(p: *mut u8) { unsafe { *p = 0 } }\n", encoding="utf-8")
    viols = validate_rust_crate_policy(rust_dir)
    assert {(v.file, v.rule) for v in viols} >= {
        ("rust/src/inner.rs", "unsafe"),
        ("rust/src/lib.rs", "todo"),
    }
    assert "todo" not in {v.rule for v in validate_rust_crate_policy(rust_dir, allow_todo=True)}


# ---------------------------------------------------------------------------
# Offline: CLI surface
# ---------------------------------------------------------------------------


def test_cli_rust_init_layout_and_rejections(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    lean_proj = tmp_path / "lean_spec"
    assert cli_main(["init", str(lean_proj), "--spec", "lean", "--impl", "rust", "--name", "my-demo"]) == 0
    out = capsys.readouterr().out
    assert "spec=lean, impl=rust" in out
    manifest = load_manifest(lean_proj)
    assert manifest.is_rust_project and manifest.spec_lang == "lean"
    assert (manifest.rust_crate_name, manifest.rust_namespace) == ("my_demo", "MyDemo")
    for rel in (
        "rust/Cargo.toml",
        "rust/src/lib.rs",
        "rust/src/types.rs",
        "rust/tests/common/mod.rs",
        "rust/tests/domain_pbt.rs",
        "lean/Spec.lean",
    ):
        assert (lean_proj / rel).exists(), rel
    assert not (lean_proj / "rust" / "src" / "spec.rs").exists()
    assert not (lean_proj / "spec").exists() and not (lean_proj / "pbt").exists()
    assert "todo!()" in (lean_proj / "rust" / "src" / "lib.rs").read_text(encoding="utf-8")
    assert "import MyDemo.Types" in (lean_proj / "lean" / "Spec.lean").read_text(encoding="utf-8")
    assert validate_rust_crate_policy(lean_proj / "rust", allow_todo=True) == []

    rust_proj = tmp_path / "rust_spec"
    assert cli_main(["init", str(rust_proj), "--spec", "rust", "--impl", "rust", "--lock-impl"]) == 0
    capsys.readouterr()
    rust_manifest = load_manifest(rust_proj)
    assert rust_manifest.spec_lang == "rust" and rust_manifest.is_direct and rust_manifest.lock_impl
    assert (rust_proj / "rust" / "src" / "spec.rs").exists()
    assert not (rust_proj / "lean" / "Spec.lean").exists()
    lib_src = (rust_proj / "rust" / "src" / "lib.rs").read_text(encoding="utf-8")
    assert "pub mod spec;" in lib_src and "todo!()" not in lib_src  # `--lock-impl` starter is real code

    # A pre-existing crate is never overwritten.
    own = tmp_path / "own"
    _write_crate(own / "rust", lib="pub fn keep_me() -> u8 { 7 }\n")
    assert cli_main(["init", str(own), "--spec", "lean", "--impl", "rust"]) == 0
    capsys.readouterr()
    assert (own / "rust" / "src" / "lib.rs").read_text(encoding="utf-8") == "pub fn keep_me() -> u8 { 7 }\n"
    assert load_manifest(own).rust_namespace == "DemoCrate"
    assert not (own / "rust" / "src" / "types.rs").exists()

    # Re-init without `--force` is refused; invalid `(--spec, --impl, --spec-mode)` combos fail cleanly.
    assert cli_main(["init", str(lean_proj), "--spec", "lean", "--impl", "rust"]) == 1
    assert "already initialized" in capsys.readouterr().err
    for bad in (
        ["init", str(tmp_path / "x1"), "--spec", "rust", "--impl", "lean"],
        ["init", str(tmp_path / "x2"), "--spec", "rust", "--impl", "python"],
        ["init", str(tmp_path / "x3"), "--spec", "python", "--impl", "lean", "--aeneas-dir", "/nowhere"],
        ["init", str(tmp_path / "x4"), "--spec", "lean", "--impl", "rust", "--spec-mode", "direct"],
        ["init", str(tmp_path / "x5"), "--spec", "lean", "--impl", "rust", "--transpiler", "native"],
        ["init", str(tmp_path / "x6"), "--spec", "python", "--impl", "python", "--lock-impl"],
    ):
        assert cli_main(bad) == 1, bad
        assert "error:" in capsys.readouterr().err
    assert not (tmp_path / "x1").exists() and not (tmp_path / "x4" / "verleank.toml").exists()

    # `verleank ffi` on a `--spec lean` Rust project without `ffi = true` targets rejects cleanly.
    assert cli_main(["ffi", str(lean_proj)]) == 1
    assert "No targets have `ffi = true`" in capsys.readouterr().err

    # Rust-only commands reject Python / Lean projects.
    py_proj = tmp_path / "py"
    assert cli_main(["init", str(py_proj), "--spec", "python", "--impl", "lean"]) == 0
    capsys.readouterr()
    assert cli_main(["translate", str(py_proj)]) == 1
    assert "only applies to Rust + Aeneas projects" in capsys.readouterr().err
    assert cli_main(["pbt", str(py_proj), "--rust"]) == 1
    assert "only applies to Rust + Aeneas projects" in capsys.readouterr().err
    assert cli_main(["sync", str(py_proj), "--aeneas-dir", "/nowhere", "--no-stage1", "--no-compile"]) == 1
    assert "only applies to Rust + Aeneas projects" in capsys.readouterr().err


def test_resolve_aeneas_toolchain_errors(tmp_path: Path) -> None:
    with pytest.raises(AeneasError, match="not a built Aeneas checkout"):
        resolve_aeneas_toolchain(tmp_path / "missing")
    fake = tmp_path / "aeneas"
    (fake / "bin").mkdir(parents=True)
    (fake / "bin" / "aeneas").write_text("", encoding="utf-8")
    (fake / "backends" / "lean").mkdir(parents=True)
    (fake / "backends" / "lean" / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n", encoding="utf-8")
    with pytest.raises(AeneasError, match="verleank requires"):
        resolve_aeneas_toolchain(fake)
    # An explicitly configured location is never silently skipped.
    with pytest.raises(AeneasError, match=r"\[rust\]\.aeneas_dir"):
        resolve_aeneas_toolchain(None, manifest_aeneas_dir=str(tmp_path / "missing"))


# ---------------------------------------------------------------------------
# Offline: Aeneas output parsing, locked declaration snapshots
# ---------------------------------------------------------------------------

_FAKE_TYPES_LEAN = """-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS
module
public import Aeneas
@[expose] public section
namespace Demo

/-- [demo::types::Pair]
    Source: 'src/types.rs', lines 3:0-6:1 -/
structure types.Pair where
  a : Std.U32
  b : Std.U32

end Demo
"""

_FAKE_FUNS_LEAN = """-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS
module
public import Aeneas
public import Demo.Types
@[expose] public section
namespace Demo

/-- [demo::sum]: loop body 0:
    Source: 'src/lib.rs', lines 6:4-9:5 -/
@[rust_loop_body]
def sum_loop.body (n : Std.U32) : Result Std.U32 := do
  ok n

/-- [demo::sum]:
    Source: 'src/lib.rs', lines 3:0-11:1 -/
@[reducible]
def sum (n : Std.U32) : Result Std.U32 := do
  sum_loop.body n

/-- [demo::spec::sum_post]:
    Source: 'src/spec.rs', lines 4:0-6:1 -/
def spec.sum_post (n : Std.U32) (res : Std.U32) : Result Bool := do
  ok (res >= n)

end Demo
"""

_FAKE_TRANSLATION = {
    "crate": "demo",
    "aeneas_version": "deadbeef",
    "charon_version": "0.1.0",
    "functions": [
        {
            "lean_name": "Demo.sum_loop.body",
            "rust_name": "demo::sum",
            "lean_file": "Funs.lean",
            "is_local": True,
            "loop": {"id": 0},
            "parent_lean_name": "Demo.sum",
            "source": {"file": "src/lib.rs", "begin_line": 6, "end_line": 9},
        },
        {
            "lean_name": "Demo.sum",
            "rust_name": "demo::sum",
            "lean_file": "Funs.lean",
            "is_local": True,
            "source": {"file": "src/lib.rs", "begin_line": 3, "end_line": 11},
        },
        {
            "lean_name": "Demo.spec.sum_post",
            "rust_name": "demo::spec::sum_post",
            "lean_file": "Funs.lean",
            "is_local": True,
            "source": {"file": "src/spec.rs", "begin_line": 4, "end_line": 6},
        },
        {
            "lean_name": "Demo.types.Pair.Insts.CoreCloneClone.clone",
            "rust_name": "demo::types::{impl core::clone::Clone for demo::types::Pair}::clone",
            "lean_file": "Funs.lean",
            "is_local": True,
            "source": {"file": "src/types.rs", "begin_line": 2, "end_line": 2},
        },
    ],
    "types": [
        {
            "lean_name": "Demo.types.Pair",
            "rust_name": "demo::types::Pair",
            "lean_file": "Types.lean",
            "is_local": True,
            "source": {"file": "src/types.rs", "begin_line": 3, "end_line": 6},
        }
    ],
}


def _fake_report(funs: str = _FAKE_FUNS_LEAN, *, drop_clone: bool = True) -> TranslationReport:
    raw = json.loads(json.dumps(_FAKE_TRANSLATION))
    if drop_clone:
        raw["functions"] = [f for f in raw["functions"] if "Insts" not in f["lean_name"]]
    return TranslationReport(
        crate="demo",
        namespace="Demo",
        aeneas_version="deadbeef",
        charon_version="0.1.0",
        items=parse_translation_json(raw),
        types_lean=_FAKE_TYPES_LEAN,
        funs_lean=funs,
        translation_json=json.dumps(raw),
    )


def test_translation_json_and_locked_decl_snapshots() -> None:
    report = _fake_report()
    by_name = {it.lean_name: it for it in report.items}
    assert by_name["Demo.sum_loop.body"].is_loop and not by_name["Demo.sum_loop.body"].is_user_function
    assert by_name["Demo.sum"].is_user_function and by_name["Demo.sum"].source_file == "src/lib.rs"
    assert by_name["Demo.types.Pair"].kind == "type"
    assert [report.short_name(it) for it in report.user_functions()] == ["sum", "spec.sum_post"]
    assert report.user_function("sum") is not None and report.user_function("nope") is None
    # Trait-impl methods are never offered as verification targets.
    with_clone = _fake_report(drop_clone=False)
    assert "types.Pair.Insts.CoreCloneClone.clone" not in [
        with_clone.short_name(it) for it in with_clone.user_functions()
    ]

    sources = extract_decl_sources(_FAKE_TYPES_LEAN, _FAKE_FUNS_LEAN, "Demo")
    assert {k: v[0] for k, v in sources.items()} == {
        "Demo.types.Pair": "src/types.rs",
        "Demo.sum_loop.body": "src/lib.rs",
        "Demo.sum": "src/lib.rs",
        "Demo.spec.sum_post": "src/spec.rs",
    }
    locked = extract_locked_decl_hashes(_FAKE_TYPES_LEAN, _FAKE_FUNS_LEAN, report)
    assert set(locked) == {"Demo.types.Pair", "Demo.spec.sum_post"}
    assert diff_locked_decls(locked, locked) == []

    # Editing only agent-owned code leaves the locked snapshot untouched ...
    edited_impl = _FAKE_FUNS_LEAN.replace("sum_loop.body n", "ok n")
    assert extract_locked_decl_hashes(_FAKE_TYPES_LEAN, edited_impl, _fake_report(edited_impl)) == locked
    # ... while any change to (or re-attribution of) a locked declaration is detected.
    weakened = _FAKE_FUNS_LEAN.replace("ok (res >= n)", "ok true")
    changed = extract_locked_decl_hashes(_FAKE_TYPES_LEAN, weakened, _fake_report(weakened))
    assert diff_locked_decls(locked, changed) == ["Locked Lean declaration `Demo.spec.sum_post` changed since `verleank sync`."]
    shadowed = _FAKE_FUNS_LEAN.replace("Source: 'src/spec.rs', lines 4:0-6:1", "Source: 'src/lib.rs', lines 40:0-42:1")
    with pytest.raises(AeneasError, match="Cannot locate Lean declarations for locked Rust items"):
        extract_locked_decl_hashes(_FAKE_TYPES_LEAN, shadowed, _fake_report(shadowed))
    moved = json.loads(json.dumps(_FAKE_TRANSLATION))
    moved["functions"] = [f for f in moved["functions"] if "Insts" not in f["lean_name"]]
    moved["functions"][2]["source"]["file"] = "src/lib.rs"
    moved_report = _fake_report(shadowed)
    moved_report.items = parse_translation_json(moved)
    gone = extract_locked_decl_hashes(_FAKE_TYPES_LEAN, shadowed, moved_report)
    assert diff_locked_decls(locked, gone) == [
        "Locked Lean declaration `Demo.spec.sum_post` is no longer generated from the locked Rust sources."
    ]
    assert diff_locked_decls({}, locked)[0].startswith("Unexpected new Lean declaration")

    declared = set(sources)
    assert owning_declaration("Demo.types.Pair.mk", declared) == "Demo.types.Pair"
    assert owning_declaration("Demo.sum_loop.body.match_1", declared) == "Demo.sum_loop.body"
    assert owning_declaration("Demo.unknown", declared) is None


def test_parse_llbc_signatures() -> None:
    u64 = {"Value": [12, {"Scalar": {"Integer": {"Unsigned": "U64"}}}]}
    unit = {"Value": [41, {"Adt": {"id": 0, "generics": {"types": []}, "builtin": "Tuple"}}]}
    no_generics = {"regions": [], "types": [], "const_generics": [], "trait_clauses": []}

    def fun(name: list[str], inputs: list[object], output: object, generics: object = no_generics) -> dict[str, object]:
        return {
            "item_meta": {"is_local": True, "name": [{"Ident": [part, 0]} for part in name]},
            "signature": {"inputs": inputs, "output": output},
            "generics": generics,
        }

    llbc = {
        "translated": {
            # Unrelated hash-consed values share ids with types and must not confuse resolution.
            "spans": [{"Value": [12, {"data": {"file_id": 0}, "generated_from_span": None}]}],
            "fun_decls": [
                fun(["demo", "isqrt"], [u64], {"Deduplicated": 12}),
                fun(["demo", "bump"], [{"Value": [40, {"Ref": [{"Var": {"Free": 0}}, {"Deduplicated": 12}, "Mut"]}]}], unit),
                fun(
                    ["demo", "spec", "isqrt_post"],
                    [{"Deduplicated": 12}, {"Value": [44, {"Ref": [{"Var": {"Free": 0}}, {"Deduplicated": 12}, "Shared"]}]}],
                    {"Value": [39, {"Scalar": "Bool"}]},
                ),
                fun(["demo", "first"], [{"Deduplicated": 44}], {"Deduplicated": 44}),
                fun(["demo", "id"], [{"Value": [50, {"TypeVar": {"Free": 0}}]}], {"Deduplicated": 50}, {**no_generics, "types": [{"index": 0}]}),
                {"item_meta": {"is_local": False, "name": [{"Ident": ["core", 0]}]}, "signature": {"inputs": [], "output": unit}},
                None,
            ],
        }
    }
    sigs = parse_llbc_signatures(llbc)
    assert sigs["demo::isqrt"] == RustSignature(("value",), False, False, False)
    assert sigs["demo::bump"] == RustSignature(("mut",), True, False, False)
    assert sigs["demo::spec::isqrt_post"].modes == ("value", "ref")
    assert sigs["demo::first"].returns_borrow and sigs["demo::first"].modes == ("ref",)
    assert sigs["demo::id"].is_generic
    assert "core" not in sigs
    assert parse_llbc_signatures({"unexpected": 1}) == {}


def test_lean_type_to_rust_type_and_names() -> None:
    def conv(ty: str, *, owned: bool = False) -> str:
        return lean_type_to_rust_type(ty, rust_namespace="Demo", owned=owned, crate_prefix="demo::")

    assert conv("U64") == "u64" and conv("Isize") == "isize" and conv("Bool") == "bool"
    assert conv("Std.U8") == "u8" and conv("Aeneas.Std.I128") == "i128"
    assert conv("Slice U32") == "&[u32]" and conv("Slice U32", owned=True) == "Vec<u32>"
    assert conv("alloc.vec.Vec (U8 × Bool)") == "Vec<(u8, bool)>"
    assert conv("Option (Slice I32)", owned=True) == "Option<Vec<i32>>"
    assert conv("Array U8 4#usize") == "[u8; 4]"
    assert conv("U64 × U64 × Bool") == "(u64, u64, bool)"
    assert conv("Demo.types.SqrtRem") == "demo::types::SqrtRem"
    assert conv("Str") == "&str" and conv("Str", owned=True) == "String"
    assert conv("Unit") == "()"
    for bad in ("Other.Foo", "Slice", "U64 ×", "(U64", "Array U8 n"):
        with pytest.raises(AeneasError):
            conv(bad)

    assert pascal_case("rust_isqrt") == "RustIsqrt" and pascal_case("my-crate") == "MyCrate"
    assert pascal_case("9lives") == "Crate9lives"
    assert rust_namespace_for("spec") == "SpecCrate" and rust_namespace_for("proof") == "ProofCrate"
    assert rust_namespace_for("rust_isqrt") == "RustIsqrt"


# ---------------------------------------------------------------------------
# Offline: Lake config, Challenge / Proof / PBT rendering
# ---------------------------------------------------------------------------


def _fake_toolchain(tmp_path: Path) -> AeneasToolchain:
    lean_dir = tmp_path / "aeneas" / "backends" / "lean"
    lean_dir.mkdir(parents=True)
    (lean_dir / "lake-manifest.json").write_text(
        json.dumps(
            {
                "version": "1.3.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {
                        "url": "https://example.invalid/mathlib4",
                        "type": "git",
                        "scope": "",
                        "rev": "abc",
                        "name": "mathlib",
                        "manifestFile": "lake-manifest.json",
                        "inherited": False,
                        "configFile": "lakefile.lean",
                    },
                    {
                        "url": "https://example.invalid/plausible",
                        "type": "git",
                        "scope": "leanprover-community",
                        "rev": "def",
                        "name": "plausible",
                        "manifestFile": "lake-manifest.json",
                        "inherited": True,
                        "configFile": "lakefile.toml",
                    },
                ],
                "name": "aeneas",
                "lakeDir": ".lake",
            }
        ),
        encoding="utf-8",
    )
    return AeneasToolchain(
        aeneas_dir=tmp_path / "aeneas",
        aeneas_bin=tmp_path / "aeneas" / "bin" / "aeneas",
        charon_bin=tmp_path / "aeneas" / "charon" / "bin" / "charon",
        lean_dir=lean_dir,
        lean_toolchain="leanprover/lean4:v4.36.0",
    )


def test_render_aeneas_lake_config(tmp_path: Path) -> None:
    lakefile = render_aeneas_lakefile("demo", "DemoCrate", aeneas_path="../aeneas/backends/lean", with_spec=True)
    assert 'defaultTargets = ["Proof"]' in lakefile
    assert 'name = "aeneas"\npath = "../aeneas/backends/lean"' in lakefile
    assert 'name = "DemoCrate"\nglobs = ["DemoCrate.+"]' in lakefile
    assert [ln for ln in lakefile.splitlines() if ln.startswith("name = ")][2:] == [
        'name = "DemoCrate"',
        'name = "Spec"',
        'name = "Challenge"',
        'name = "Proof"',
    ]
    assert 'name = "Spec"' not in render_aeneas_lakefile("demo", "DemoCrate", aeneas_path="x", with_spec=False)
    assert "verleank" not in lakefile and "plausible" not in lakefile  # no dependency on the core TCB

    manifest = json.loads(
        render_aeneas_lake_manifest(
            "demo", _fake_toolchain(tmp_path), aeneas_path="../a", packages_base="../a/.lake/packages"
        )
    )
    assert manifest["name"] == "demo" and manifest["version"] == "1.3.0"
    pkgs = manifest["packages"]
    # Every dependency is a local `path` entry: Lake never invokes git or the network.
    assert {p["type"] for p in pkgs} == {"path"}
    assert all("url" not in p and "rev" not in p for p in pkgs)
    assert [(p["name"], p["dir"], p["inherited"]) for p in pkgs] == [
        ("aeneas", "../a", False),
        ("mathlib", "../a/.lake/packages/mathlib", True),
        ("plausible", "../a/.lake/packages/plausible", True),
    ]
    assert pkgs[2]["scope"] == "leanprover-community" and pkgs[2]["configFile"] == "lakefile.toml"


def _target(name: str, params: list[tuple[str, str]], ret: str, **kw: object) -> TargetSpec:
    t = TargetSpec(
        name=name,
        body="stub",
        contract="prop",
        params=[(n, ty.lower()) for n, ty in params],
        ret_type=ret.lower(),
        lean_params=params,
        lean_ret_type=ret,
        impl="rust",
        ffi=False,
    )
    for key, value in kw.items():
        setattr(t, key, value)
    return t


def test_render_rust_challenge_and_proof() -> None:
    lean_m = _rust_manifest("lean")
    lean_m.targets = [
        _target("isqrt", [("n", "U64")], "U64", has_post=True),
        _target("div", [("a", "U32"), ("b", "U32")], "U32", has_post=True, has_pre=True),
        _target("answer", [], "U8", has_post=True),
    ]
    src, names = render_rust_challenge(lean_m)
    assert names == ["isqrt_correct", "div_correct", "answer_correct"]
    assert src.startswith("import Aeneas\nimport DemoCrate.Types\nimport DemoCrate.Funs\nimport Spec\n")
    assert "open Aeneas Aeneas.Std Result" in src
    assert (
        "theorem isqrt_correct (n : U64) :\n"
        "    DemoCrate.isqrt n ⦃ res => Spec.isqrt_post n res ⦄ := by\n  sorry"
    ) in src
    assert (
        "theorem div_correct (a : U32) (b : U32) (h_pre : Spec.div_pre a b) :\n"
        "    DemoCrate.div a b ⦃ res => Spec.div_post a b res ⦄ := by"
    ) in src
    assert "theorem answer_correct :\n    DemoCrate.answer ⦃ res => Spec.answer_post res ⦄ := by" in src

    rust_m = _rust_manifest("rust")
    rust_m.targets = [
        _target("isqrt", [("n", "U64")], "U64", has_post=True, contract="bool"),
        _target("gap", [("a", "U32"), ("b", "U32")], "U32", has_pre=True, body="executable", contract="none"),
        _target("both", [("x", "U8")], "U8", has_post=True, body="executable", contract="bool"),
    ]
    rsrc, _ = render_rust_challenge(rust_m)
    assert "import Spec" not in rsrc
    assert (
        "theorem isqrt_correct (n : U64) :\n"
        "    DemoCrate.isqrt n ⦃ res => DemoCrate.spec.isqrt_post n res ⦃ holds => holds = true ⦄ ⦄ := by"
    ) in rsrc
    assert (
        "theorem gap_correct (a : U32) (b : U32) (h_pre : DemoCrate.spec.gap_pre a b = ok true) :\n"
        "    DemoCrate.spec.gap_spec a b ⦃ expected => DemoCrate.gap a b ⦃ res => res = expected ⦄ ⦄ := by"
    ) in rsrc
    # With both `_post` and `_spec`, the postcondition is the proof obligation.
    assert "DemoCrate.both x ⦃ res => DemoCrate.spec.both_post x res ⦃ holds => holds = true ⦄ ⦄" in rsrc

    proof = render_rust_proof_stub(rust_m)
    assert PLACEHOLDER_MARKER in proof and proof.count("sorry") == 3
    assert "theorem gap_correct (a : U32) (b : U32) (h_pre : DemoCrate.spec.gap_pre a b = ok true) :" in proof
    assert "#setup_aeneas_simps" not in proof


def test_render_spec_pbt_and_missing_stubs() -> None:
    manifest = _rust_manifest("rust")
    manifest.targets = [
        _target("isqrt", [("n", "U64")], "U64", has_post=True, contract="bool"),
        _target("gap", [("a", "U32"), ("b", "U32")], "U32", has_pre=True, body="executable", contract="none"),
        _target("total", [("xs", "Slice U32")], "U32", has_post=True, body="executable", contract="bool"),
        _target("bump", [("x", "U64")], "U64", has_post=True, contract="bool"),
        _target("odd", [("x", "Demo.Unmappable")], "U64", has_post=True, contract="bool"),
    ]
    val = RustSignature(("value",), False, False, False)
    sigs = {
        "demo_crate::isqrt": val,
        "demo_crate::spec::isqrt_post": RustSignature(("value", "ref"), False, False, False),
        "demo_crate::gap": RustSignature(("value", "value"), False, False, False),
        "demo_crate::spec::gap_pre": RustSignature(("value", "value"), False, False, False),
        "demo_crate::spec::gap_spec": RustSignature(("value", "value"), False, False, False),
        "demo_crate::total": RustSignature(("ref",), False, False, False),
        "demo_crate::spec::total_post": RustSignature(("ref", "value"), False, False, False),
        "demo_crate::spec::total_spec": RustSignature(("ref",), False, False, False),
        "demo_crate::bump": RustSignature(("mut",), True, False, False),
        "demo_crate::spec::bump_post": RustSignature(("value", "value"), False, False, False),
        "demo_crate::odd": val,
        "demo_crate::spec::odd_post": RustSignature(("value", "value"), False, False, False),
    }
    src = render_spec_pbt_rs(manifest, sigs)
    assert src.startswith(RUST_AUTOGEN_HEADER + "\n")
    assert "mod common;" in src and src.count("#[test]") == 3
    assert "let n: u64 = Arbitrary::arbitrary(&mut rng);" in src
    assert "let res = demo_crate::isqrt(n.clone());" in src
    assert "demo_crate::spec::isqrt_post(n.clone(), &res)," in src
    assert "if !demo_crate::spec::gap_pre(a.clone(), b.clone()) {" in src
    assert "let expected = demo_crate::spec::gap_spec(a.clone(), b.clone());" in src and "res == expected," in src
    # Slices are generated as owned `Vec`s and passed by reference; `_spec` is checked against `_post` too.
    assert "let xs: Vec<u32> = Arbitrary::arbitrary(&mut rng);" in src
    assert "let res = demo_crate::total(&xs);" in src
    assert "demo_crate::spec::total_post(&xs, res.clone())," in src
    assert "demo_crate::spec::total_post(&xs, expected.clone())," in src
    assert "// spec_pbt: skipped `bump` (target takes `&mut` arguments" in src
    assert "// spec_pbt: skipped `odd` (Cannot map Lean type" in src
    assert "skipped `isqrt`" in render_spec_pbt_rs(manifest, {})

    spec_rs = """
// pub fn commented_spec(x: u8) -> u8 { x }
pub fn isqrt_post(n: u64, res: &u64) -> bool { *res <= n }
pub fn gap_pre(a: u32, b: u32) -> bool { a <= b }
pub fn gap_spec(a: u32, b: u32) -> u32 { b - a }
pub fn total_spec(xs: &[u32], scale: (u8, u8)) -> u32 { 0 }
pub fn reset_post(old: u64, res: &()) -> bool { true }
pub fn generic_spec<T: Copy>(x: T) -> T { x }
pub fn helper(x: u8) -> u8 { x }
"""
    sigs_txt = extract_rust_fn_signatures(spec_rs)
    assert sigs_txt["isqrt_post"] == ([("n", "u64"), ("res", "&u64")], "bool")
    assert sigs_txt["total_spec"] == ([("xs", "&[u32]"), ("scale", "(u8, u8)")], "u32")
    assert "generic_spec" not in sigs_txt and "commented_spec" not in sigs_txt
    stubs, names = render_missing_target_stubs(spec_rs, "pub mod spec;\npub fn gap(a: u32, b: u32) -> u32 { b - a }\n")
    assert names == ["total", "isqrt", "reset"]  # `gap` already exists; helpers / generics are ignored
    assert "pub fn isqrt(n: u64) -> u64 {\n    let _ = n;\n    todo!()\n}" in stubs
    assert "pub fn total(xs: &[u32], scale: (u8, u8)) -> u32 {\n    let _ = (xs, scale);\n    todo!()\n}" in stubs
    assert "pub fn reset(old: u64) {\n    let _ = old;\n    todo!()\n}" in stubs
    assert render_missing_target_stubs(spec_rs, "fn isqrt() {}\nfn gap() {}\nfn total() {}\nfn reset() {}\n") == ("", [])


# ---------------------------------------------------------------------------
# Offline: target analysis + locked-spec closure
# ---------------------------------------------------------------------------


def _decl(
    name: str,
    params: list[tuple[str, str]] | None = None,
    *,
    module: str = "Demo.Funs",
    result: str | None = None,
    prop: bool = False,
    kind: str = "def",
    deps: tuple[str, ...] = (),
    implicit: list[tuple[str, str]] | None = None,
) -> RustEnvDecl:
    all_params = tuple((n, t, False) for n, t in (implicit or [])) + tuple((n, t, True) for n, t in (params or []))
    return RustEnvDecl(
        name=name,
        module=module,
        kind=kind,
        deps=deps,
        params=all_params,
        ret="Prop" if prop else (f"Result {result}" if result is not None else "Nat"),
        result_inner=result,
        is_prop=prop,
        has_signature=params is not None,
    )


def _analyze(decls: list[RustEnvDecl], spec_source: str, roots: list[str]) -> ProjectManifest:
    existing = _rust_manifest(spec_source)
    existing.rust_namespace = "Demo"
    return analyze_rust_project(
        decls,
        existing,
        namespace="Demo",
        crate_name="demo",
        root_functions=roots,
        rust_type_of=lambda ty: {"U64": "u64", "U32": "u32"}.get(ty),
    ).manifest


def test_analyze_rust_project_lean_spec() -> None:
    decls = [
        _decl("Demo.isqrt", [("n", "U64")], result="U64"),
        _decl("Demo.div", [("a", "U32"), ("res", "U32")], result="U32"),
        _decl("Demo.helper", [("n", "U64")], result="U64"),
        _decl("Spec.IsIsqrt", [("n", "Nat"), ("r", "Nat")], module="Spec", prop=True),
        _decl("Spec.isqrt_post", [("n", "U64"), ("res", "U64")], module="Spec", prop=True),
        _decl("Spec.div_pre", [("a", "U32"), ("b", "U32")], module="Spec", prop=True),
        _decl("Spec.div_post", [("a", "U32"), ("b", "U32"), ("r", "U32")], module="Spec", prop=True),
        _decl("Spec.isqrt_post._proof_1", None, module="Spec", kind="theorem"),
    ]
    manifest = _analyze(decls, "lean", ["isqrt", "div", "helper"])
    assert [t.name for t in manifest.targets] == ["div", "isqrt"]
    div, isqrt = manifest.targets
    assert (isqrt.impl, isqrt.ffi, isqrt.contract, isqrt.body) == ("rust", False, "prop", "stub")
    assert isqrt.lean_params == [("n", "U64")] and isqrt.lean_ret_type == "U64"
    assert isqrt.params == [("n", "u64")] and isqrt.ret_type == "u64"
    assert div.has_pre and div.has_post and not div.pre_decidable
    # A parameter literally named `res` is renamed so it cannot capture the result binder.
    assert div.lean_params == [("a", "U32"), ("res_1", "U32")]
    assert manifest.specs == ["IsIsqrt"] and manifest.impl_lang == "rust"
    assert manifest.rust_namespace == "Demo" and manifest.rust_crate_name == "demo"

    def expect(decl_list: list[RustEnvDecl], roots: list[str], pattern: str) -> None:
        with pytest.raises(AnalysisError, match=pattern):
            _analyze(decl_list, "lean", roots)

    post = _decl("Spec.f_post", [("n", "U64"), ("res", "U64")], module="Spec", prop=True)
    fn = _decl("Demo.f", [("n", "U64")], result="U64")
    expect([fn], ["f"], "No verification targets found")
    expect([post], [], "no matching crate-root function")
    expect([post, fn], [], "no matching crate-root function")  # e.g. a method or nested module item
    expect([post, _decl("Demo.f", [("n", "U32")], result="U64")], ["f"], "Signature mismatch")
    expect([post, _decl("Demo.f", [("n", "U64")], result="U32")], ["f"], "Signature mismatch")
    expect([_decl("Spec.f_post", [("n", "U64"), ("res", "U64")], module="Spec", result="Bool"), fn], ["f"], "Signature mismatch")
    expect([post, _decl("Demo.f", [("n", "U64")], result="U64", implicit=[("T", "Type")])], ["f"], "generic")
    expect([post, fn, _decl("Spec.g_pre", [("n", "U64")], module="Spec", prop=True)], ["f"], "has no matching `_post`")
    expect([post, fn, _decl("Spec.f_pre", [("n", "U32")], module="Spec", prop=True)], ["f"], "Signature mismatch")


def test_analyze_rust_project_rust_spec() -> None:
    decls = [
        _decl("Demo.isqrt", [("n", "U64")], result="U64"),
        _decl("Demo.gap", [("a", "U32"), ("b", "U32")], result="U32"),
        _decl("Demo.spec.isqrt_post", [("n", "U64"), ("res", "U64")], result="Bool"),
        _decl("Demo.spec.isqrt_spec", [("n", "U64")], result="U64"),
        _decl("Demo.spec.gap_pre", [("a", "U32"), ("b", "U32")], result="Bool"),
        _decl("Demo.spec.gap_spec", [("a", "U32"), ("b", "U32")], result="U32"),
        _decl("Demo.spec.helper", [("a", "U32")], result="U32"),
        _decl("Demo.spec.inner.deep_post", [("a", "U32")], result="Bool"),
    ]
    manifest = _analyze(decls, "rust", ["isqrt", "gap"])
    gap, isqrt = manifest.targets
    assert (gap.name, gap.body, gap.contract, gap.has_pre, gap.has_post) == ("gap", "executable", "none", True, False)
    assert (isqrt.body, isqrt.contract, isqrt.has_post, isqrt.pre_decidable) == ("executable", "bool", True, True)
    assert manifest.specs == ["helper"] and manifest.effective_spec_source == "rust"

    def expect(extra: list[RustEnvDecl], pattern: str) -> None:
        with pytest.raises(AnalysisError, match=pattern):
            _analyze([_decl("Demo.f", [("n", "U64")], result="U64"), *extra], "rust", ["f"])

    expect([_decl("Demo.spec.f_post", [("n", "U64"), ("res", "U64")], result="U64")], "Signature mismatch")
    expect([_decl("Demo.spec.f_post", [("n", "U64")], result="Bool")], "Signature mismatch")
    expect([_decl("Demo.spec.f_spec", [("n", "U64")], result="U32")], "Signature mismatch")
    expect([_decl("Demo.spec.f_spec", [("n", "U64")], result="U64"), _decl("Demo.spec.f_pre", [("n", "U64")], result="U64")], "Signature mismatch")
    expect([_decl("Demo.spec.g_pre", [("n", "U64")], result="Bool")], "has no matching `_post` or `_spec`")


def test_locked_spec_closure() -> None:
    sources = {
        "Demo.types.Pair": ("src/types.rs", "h"),
        "Demo.spec.f_post": ("src/spec.rs", "h"),
        "Demo.spec.helper": ("src/spec.rs", "h"),
        "Demo.f": ("src/lib.rs", "h"),
        "Demo.sneaky": ("src/lib.rs", "h"),
        "Demo.types.Pair.backdoor": ("src/lib.rs", "h"),
    }

    def check(decls: list[RustEnvDecl], *, with_challenge: bool = True) -> list[str]:
        return check_locked_spec_closure(
            decls,
            namespace="Demo",
            decl_sources=sources,
            locked_sources=("src/types.rs", "src/spec.rs"),
            target_names=["f"],
            with_challenge=with_challenge,
        )

    ok_decls = [
        _decl("Demo.types.Pair", None, module="Demo.Types", kind="inductive"),
        _decl("Demo.types.Pair.mk", None, module="Demo.Types", kind="ctor", deps=("Demo.types.Pair",)),
        _decl("Demo.spec.f_post", [("n", "U64")], deps=("Demo.spec.helper", "Demo.types.Pair.mk")),
        _decl("Demo.spec.helper", [("n", "U64")]),
        # Agent code may depend on anything.
        _decl("Demo.f", [("n", "U64")], deps=("Demo.sneaky", "Demo.spec.helper")),
        _decl("Spec.f_post", [("n", "U64")], module="Spec", prop=True, deps=("Demo.types.Pair",)),
        _decl("f_correct", None, module="Challenge", kind="theorem", deps=("Demo.f", "Demo.spec.f_post")),
        _decl("Challenge.aux", [("n", "U64")], module="Challenge", deps=("Demo.sneaky",)),
    ]
    assert check(ok_decls) == []

    # A locked Rust spec calling into agent-editable code is rejected ...
    bad_spec = [_decl("Demo.spec.f_post", [("n", "U64")], deps=("Demo.sneaky",))]
    assert "`Demo.spec.f_post` (locked `rust/src/spec.rs`) depends on `Demo.sneaky` from `rust/src/lib.rs`" in check(bad_spec)[0]
    # ... as is a Lean spec mentioning an agent-defined item, even one namespaced under a locked type ...
    bad_lean = [_decl("Spec.f_post", [("n", "U64")], module="Spec", prop=True, deps=("Demo.types.Pair.backdoor",))]
    assert "locked `lean/Spec.lean`" in check(bad_lean)[0]
    # ... or a Challenge statement naming anything agent-owned other than its own target ...
    bad_chal = [_decl("f_correct", None, module="Challenge", kind="theorem", deps=("Demo.f", "Demo.sneaky"))]
    assert "locked `lean/Challenge.lean`" in check(bad_chal)[0] and len(check(bad_chal)) == 1
    assert check(bad_chal, with_challenge=False) == []
    # ... and constants Aeneas never emitted fail closed.
    unknown = [_decl("Demo.spec.f_post", [("n", "U64")], deps=("Demo.mystery",))]
    assert "an unlocked translated declaration" in check(unknown)[0]


def test_rust_env_inspector_rendering_and_payload() -> None:
    script = render_rust_env_inspector("Demo", with_spec=True, with_challenge=True)
    assert "import Demo.Types\nimport Demo.Funs\nimport Spec\nimport Challenge" in script
    assert "#[`Demo.Types, `Demo.Funs]" in script and "#[`Spec, `Challenge]" in script
    assert "{imports}" not in script and "{ns_modules}" not in script
    assert "import Spec" not in render_rust_env_inspector("Demo", with_spec=False, with_challenge=False)

    payload = [
        {
            "name": "Demo.isqrt",
            "module": "Demo.Funs",
            "kind": "def",
            "deps": ["Demo.isqrt_loop"],
            "params": [["n", "U64", True], ["T", "Type", False]],
            "ret": "Result\n  U64",
            "result_inner": "U64",
            "is_prop": False,
        },
        {"name": "Demo.isqrt._proof_1", "module": "Demo.Funs", "kind": "theorem", "deps": []},
    ]
    decls = parse_rust_env_payload("noise\nVERLEANK_RUST_ENV_JSON:" + json.dumps(payload) + "\n")
    assert decls is not None and len(decls) == 2
    assert decls[0].explicit_param_types == ["U64"] and decls[0].is_generic
    assert decls[0].ret == "Result U64" and decls[0].result_inner == "U64" and decls[0].has_signature
    assert not decls[1].has_signature and decls[1].result_inner is None
    assert parse_rust_env_payload("no payload here") is None


# ---------------------------------------------------------------------------
# End-to-end (real Charon + Aeneas + Lean 4.36.0)
# ---------------------------------------------------------------------------

_ISQRT_BODY = """    let mut lo: u64 = 0;
    let mut hi: u64 = 4294967296;
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if mid * mid <= n {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
"""

_ISQRT_LOOP_PROOF = """private def IsqrtInv (n : U64) (s : U64 × U64) : Prop :=
  s.1.val < s.2.val ∧ s.2.val ≤ 4294967296 ∧
  s.1.val * s.1.val ≤ n.val ∧ n.val < s.2.val * s.2.val

private theorem isqrt_loop_spec (n lo hi : U64) (h : IsqrtInv n (lo, hi)) :
    {ns}.isqrt_loop n lo hi
      ⦃ res => res.val * res.val ≤ n.val ∧ n.val < (res.val + 1) * (res.val + 1) ∧
        res.val ≤ 4294967295 ⦄ := by
  unfold {ns}.isqrt_loop
  apply loop.spec_decr_nat
    (fun (s : U64 × U64) => s.2.val - s.1.val)
    (fun s => IsqrtInv n s)
  · intro ⟨lo, hi⟩ ⟨h_lt, h_hi, h_lo_sq, h_hi_sq⟩
    simp only [{ns}.isqrt_loop.body, IsqrtInv] at *
    step*
    · have h_mid : mid.val ≤ 4294967295 := by scalar_tac
      have := Nat.mul_le_mul h_mid h_mid
      scalar_tac
    · scalar_tac
    · scalar_tac
  · exact h
"""

_LEAN_SPEC_PROOF = (
    """import Aeneas
import {ns}.Types
import {ns}.Funs
import Spec

open Aeneas Aeneas.Std Result

"""
    + _ISQRT_LOOP_PROOF
    + """
theorem isqrt_correct (n : U64) :
    {ns}.isqrt n ⦃ res => Spec.isqrt_post n res ⦄ := by
  unfold {ns}.isqrt
  step with isqrt_loop_spec as ⟨res, h1, h2, h3⟩
  · simp only [IsqrtInv]; scalar_tac
  · exact ⟨h1, h2⟩
"""
)

_RUST_SPEC_EXTRA = """
/// Reference implementation of `max3` (total).
pub fn max3_spec(a: u32, b: u32, c: u32) -> u32 {
    let m = if a >= b { a } else { b };
    if m >= c { m } else { c }
}

/// Precondition of `gap`.
pub fn gap_pre(a: u32, b: u32) -> bool {
    a <= b
}

/// Reference implementation of `gap` (underflows outside the precondition).
pub fn gap_spec(a: u32, b: u32) -> u32 {
    b - a
}
"""

_RUST_SPEC_PROOF = (
    """import Aeneas
import {ns}.Types
import {ns}.Funs

open Aeneas Aeneas.Std Result

theorem max3_correct (a : U32) (b : U32) (c : U32) :
    {ns}.spec.max3_spec a b c ⦃ expected => {ns}.max3 a b c ⦃ res => res = expected ⦄ ⦄ := by
  unfold {ns}.spec.max3_spec {ns}.max3
  split <;> step*

theorem gap_correct (a : U32) (b : U32) (h_pre : {ns}.spec.gap_pre a b = ok true) :
    {ns}.spec.gap_spec a b ⦃ expected => {ns}.gap a b ⦃ res => res = expected ⦄ ⦄ := by
  simp [{ns}.spec.gap_pre] at h_pre
  unfold {ns}.spec.gap_spec {ns}.gap
  step*
  split <;> step*

"""
    + _ISQRT_LOOP_PROOF
    + """
theorem isqrt_correct (n : U64) :
    {ns}.isqrt n ⦃ res => {ns}.spec.isqrt_post n res ⦃ holds => holds = true ⦄ ⦄ := by
  unfold {ns}.isqrt
  step with isqrt_loop_spec as ⟨res, h1, h2, h3⟩
  · simp only [IsqrtInv]; scalar_tac
  · unfold {ns}.spec.isqrt_post
    step*
"""
)


def _require_rust_toolchain() -> None:
    for tool in ("cargo", "lake", "bwrap"):
        if shutil.which(tool) is None:
            pytest.skip(f"`{tool}` is required for Rust + Aeneas end-to-end tests")
    try:
        resolve_aeneas_toolchain()
    except AeneasError as exc:
        pytest.skip(f"Charon + Aeneas toolchain unavailable: {exc}")


def _check(report_checks: list[dict[str, object]], name: str) -> dict[str, object]:
    return next(c for c in report_checks if c["name"] == name)


def _audit_json(proj: Path, capsys: pytest.CaptureFixture[str], *, expect_pass: bool) -> dict[str, object]:
    capsys.readouterr()
    rc = cli_main(["audit", str(proj), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert (rc == 0) == expect_pass, json.dumps(data["checks"], indent=1)
    assert data["passed"] is expect_pass
    return data


def _copy_project(src: Path, dst: Path) -> Path:
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns(".lake", "target", "_bwrap_stage*"))
    return dst


def _failed(proj: Path, expected_check: str) -> str:
    """Audit `proj` through the API and return the details of the (failing) `expected_check`."""
    report = audit_project(proj, skip_pbt=True)
    assert not report.passed
    check = next((c for c in report.checks if c.name == expected_check), None)
    assert check is not None, [(c.name, c.passed) for c in report.checks]
    assert not check.passed, check.summary
    # Nothing downstream of the static gates ran: no kernel work on rejected projects.
    assert not any(c.name in ("lake_comparator", "spec_equiv_and_axioms") for c in report.checks)
    return f"{check.summary}\n{check.details}"


@pytest.fixture(scope="module")
def verified_lean_spec_project(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """`--spec lean` project taken through init -> sync -> implement -> translate -> prove."""
    _require_rust_toolchain()
    proj = tmp_path_factory.mktemp("rust_lean_spec") / "rs_lean_demo"
    assert cli_main(["init", str(proj), "--spec", "lean", "--impl", "rust"]) == 0
    assert cli_main(["sync", str(proj)]) == 0
    manifest = load_manifest(proj)
    assert [t.name for t in manifest.targets] == ["isqrt"]
    assert manifest.rust_namespace == "RsLeanDemo"

    # Scaffold state: locked files, generated translation, placeholder proof, failing stub PBT.
    locks = load_locks(proj)
    assert set(locks.files) == {
        "lean/Challenge.lean",
        "lean/Spec.lean",
        "lean/comparator.json",
        "rust/Cargo.toml",
        "rust/src/types.rs",
    }
    assert "RsLeanDemo.isqrt n ⦃ res => Spec.isqrt_post n res ⦄" in (proj / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    assert PLACEHOLDER_MARKER in (proj / "lean" / "Proof.lean").read_text(encoding="utf-8")
    assert "fail panic" in (proj / "lean" / "RsLeanDemo" / "Funs.lean").read_text(encoding="utf-8")
    lake_manifest = json.loads((proj / "lean" / "lake-manifest.json").read_text(encoding="utf-8"))
    assert {p["type"] for p in lake_manifest["packages"]} == {"path"}
    assert cli_main(["pbt", str(proj)]) == 1  # `todo!()` panics
    stub_report = audit_project(proj, skip_pbt=True)
    assert [(c.name, c.passed) for c in stub_report.checks] == [("spec_locks", True), ("rust_escape_scan", False)]
    assert "[todo]" in stub_report.checks[1].details

    lib = proj / "rust" / "src" / "lib.rs"
    lib.write_text(lib.read_text(encoding="utf-8").replace("    let _ = n;\n    todo!()\n", _ISQRT_BODY), encoding="utf-8")
    assert cli_main(["translate", str(proj)]) == 0
    assert "isqrt_loop" in (proj / "lean" / "RsLeanDemo" / "Funs.lean").read_text(encoding="utf-8")
    assert cli_main(["pbt", str(proj)]) == 0
    (proj / "lean" / "Proof.lean").write_text(_LEAN_SPEC_PROOF.replace("{ns}", "RsLeanDemo"), encoding="utf-8")
    return proj


def test_e2e_lean_spec_full_lifecycle(
    verified_lean_spec_project: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    proj = verified_lean_spec_project
    data = _audit_json(proj, capsys, expect_pass=True)
    checks = data["checks"]
    assert isinstance(checks, list)
    assert [c["name"] for c in checks] == [
        "spec_locks",
        "rust_escape_scan",
        "retranslate_determinism",
        "source_escape_scan",
        "lean_sandbox",
        "lake_build",
        "spec_equiv_and_axioms",
        "lake_comparator",
        "rust_cargo_pbt",
        "ffi_binary_integrity",
        "spec_fingerprint",
    ]
    assert all(c["passed"] for c in checks)
    assert [c["name"] for c in checks if c["skipped"]] == ["ffi_binary_integrity", "spec_fingerprint"]
    assert "No Rust PyO3 FFI library built" in str(_check(checks, "ffi_binary_integrity")["summary"])
    assert "byte-for-byte" in str(_check(checks, "retranslate_determinism")["summary"])
    assert "locked spec closure is self-contained" in str(_check(checks, "spec_equiv_and_axioms")["summary"])
    tcb = data["tcb"]
    assert isinstance(tcb, dict)
    assert [e["path"] for e in tcb["tcb_files"]] == [
        "lean/Spec.lean",
        "rust/src/types.rs",
        "rust/Cargo.toml",
        "lean/Challenge.lean",
    ]
    assert tcb["untrusted_verified_files"] == [
        "rust/src/lib.rs",
        "lean/RsLeanDemo/Funs.lean (generated)",
        "lean/Proof.lean",
    ]
    assert [t["name"] for t in tcb["trusted_toolchain"]] == ["Charon", "Aeneas"]
    assert set(tcb["axioms_used"]) <= {"propext", "Classical.choice", "Quot.sound"}
    # The audit leaves no stage directories behind and never touches the locked files.
    assert not list((proj / ".verleank").glob("_bwrap_stage*"))
    toolchain = resolve_aeneas_toolchain()
    assert not list((toolchain.lean_dir / ".lake").glob("_bwrap_stage*"))

    assert cli_main(["audit", str(proj), "--skip-pbt"]) == 0
    text = capsys.readouterr().out
    assert "— PASS ===" in text and "Trusted Rust → Lean translation: Charon" in text
    assert cli_main(["ffi", str(proj)]) == 1
    assert "No targets have `ffi = true`" in capsys.readouterr().err
    assert cli_main(["prompt", str(proj), "--print"]) == 0
    prompt = capsys.readouterr().out
    assert "Rust + Aeneas" in prompt and "verleank translate" in prompt and "RsLeanDemo.isqrt n ⦃ res =>" in prompt


def test_e2e_rejects_tampered_translation(verified_lean_spec_project: Path, tmp_path: Path) -> None:
    proj = _copy_project(verified_lean_spec_project, tmp_path / "p")
    funs = proj / "lean" / "RsLeanDemo" / "Funs.lean"
    funs.write_text(
        funs.read_text(encoding="utf-8").replace("isqrt_loop n 0#u64 4294967296#u64", "ok 0#u64"),
        encoding="utf-8",
    )
    assert "differs from a fresh Charon + Aeneas translation" in _failed(proj, "retranslate_determinism")

    extra = _copy_project(verified_lean_spec_project, tmp_path / "q")
    (extra / "lean" / "RsLeanDemo" / "Extra.lean").write_text("axiom cheat : False\n", encoding="utf-8")
    assert "Unexpected file `lean/RsLeanDemo/Extra.lean`" in _failed(extra, "retranslate_determinism")


def test_e2e_rejects_unsafe_and_cfg_escapes(verified_lean_spec_project: Path, tmp_path: Path) -> None:
    proj = _copy_project(verified_lean_spec_project, tmp_path / "p")
    lib = proj / "rust" / "src" / "lib.rs"
    original = lib.read_text(encoding="utf-8")
    lib.write_text(
        original + "\npub fn peek(p: *const u64) -> u64 {\n    unsafe { *p }\n}\n", encoding="utf-8"
    )
    details = _failed(proj, "rust_escape_scan")
    assert "[unsafe]" in details and "[raw_pointer]" in details

    # Hiding a different implementation from Charon via conditional compilation.
    lib.write_text(
        original.replace("pub fn isqrt(", "#[cfg(charon)]\npub fn isqrt(")
        + "\n#[cfg(not(charon))]\npub fn isqrt(n: u64) -> u64 {\n    n\n}\n",
        encoding="utf-8",
    )
    assert "[cfg_attribute]" in _failed(proj, "rust_escape_scan")


def test_e2e_rejects_build_script_and_cargo_tampering(verified_lean_spec_project: Path, tmp_path: Path) -> None:
    proj = _copy_project(verified_lean_spec_project, tmp_path / "p")
    (proj / "rust" / "build.rs").write_text("fn main() {}\n", encoding="utf-8")
    assert "[build_script]" in _failed(proj, "rust_escape_scan")

    cargo = _copy_project(verified_lean_spec_project, tmp_path / "q")
    cargo_toml = cargo / "rust" / "Cargo.toml"
    cargo_toml.write_text(cargo_toml.read_text(encoding="utf-8") + '\n[features]\nfast = []\n', encoding="utf-8")
    assert "Locked file modified: rust/Cargo.toml" in _failed(cargo, "spec_locks")


def test_e2e_rejects_spec_tampering_and_proof_escapes(verified_lean_spec_project: Path, tmp_path: Path) -> None:
    weak = _copy_project(verified_lean_spec_project, tmp_path / "weak")
    spec = weak / "lean" / "Spec.lean"
    spec.write_text(
        spec.read_text(encoding="utf-8").replace(
            "res.val * res.val ≤ n.val ∧ n.val < (res.val + 1) * (res.val + 1)", "True"
        ),
        encoding="utf-8",
    )
    assert "Locked file modified: lean/Spec.lean" in _failed(weak, "spec_locks")

    for name, cheat, rule in (
        ("sorry", "theorem isqrt_correct (n : U64) :\n    RsLeanDemo.isqrt n ⦃ res => Spec.isqrt_post n res ⦄ := by\n  sorry\n", "sorry"),
        ("axiom", "axiom cheat (n : U64) : RsLeanDemo.isqrt n ⦃ res => Spec.isqrt_post n res ⦄\n", "custom_axiom"),
    ):
        proj = _copy_project(verified_lean_spec_project, tmp_path / name)
        proof = proj / "lean" / "Proof.lean"
        proof.write_text(proof.read_text(encoding="utf-8") + "\n" + cheat, encoding="utf-8")
        assert f"[{rule}]" in _failed(proj, "source_escape_scan")

    placeholder = _copy_project(verified_lean_spec_project, tmp_path / "placeholder")
    proof = placeholder / "lean" / "Proof.lean"
    proof.write_text(PLACEHOLDER_MARKER + "\n" + proof.read_text(encoding="utf-8"), encoding="utf-8")
    assert "unfinished" in _failed(placeholder, "source_escape_scan")


def test_e2e_rejects_leftover_todo(verified_lean_spec_project: Path, tmp_path: Path) -> None:
    proj = _copy_project(verified_lean_spec_project, tmp_path / "p")
    lib = proj / "rust" / "src" / "lib.rs"
    lib.write_text(lib.read_text(encoding="utf-8") + "\npub fn later(n: u64) -> u64 {\n    let _ = n;\n    todo!()\n}\n", encoding="utf-8")
    assert "[todo]" in _failed(proj, "rust_escape_scan")


def test_e2e_rust_spec_full_lifecycle_and_shadowing(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    _require_rust_toolchain()
    proj = tmp_path / "rs_spec_demo"
    assert cli_main(["init", str(proj), "--spec", "rust", "--impl", "rust"]) == 0
    spec_rs = proj / "rust" / "src" / "spec.rs"
    spec_rs.write_text(spec_rs.read_text(encoding="utf-8") + _RUST_SPEC_EXTRA, encoding="utf-8")
    capsys.readouterr()
    assert cli_main(["sync", str(proj)]) == 0
    sync_out = capsys.readouterr().out
    assert "Appended `todo!()` stub(s)" in sync_out and "`max3`, `gap`" in sync_out
    manifest = load_manifest(proj)
    assert [(t.name, t.body, t.contract, t.has_pre) for t in manifest.targets] == [
        ("gap", "executable", "none", True),
        ("isqrt", "stub", "bool", False),
        ("max3", "executable", "none", False),
    ]
    locks = load_locks(proj)
    assert "rust/src/spec.rs" in locks.files and "lean/Spec.lean" not in locks.files
    assert set(locks.rust_locked_decls) == {
        "RsSpecDemo.spec.isqrt_post",
        "RsSpecDemo.spec.max3_spec",
        "RsSpecDemo.spec.gap_pre",
        "RsSpecDemo.spec.gap_spec",
    }
    challenge = (proj / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    assert "(h_pre : RsSpecDemo.spec.gap_pre a b = ok true)" in challenge
    assert "RsSpecDemo.isqrt n ⦃ res => RsSpecDemo.spec.isqrt_post n res ⦃ holds => holds = true ⦄ ⦄" in challenge
    assert (proj / "rust" / "tests" / "spec_pbt.rs").read_text(encoding="utf-8").count("#[test]") == 3
    assert cli_main(["pbt", str(proj)]) == 1  # stubs panic

    lib = proj / "rust" / "src" / "lib.rs"
    src = lib.read_text(encoding="utf-8")
    src = src.replace("    let _ = n;\n    todo!()\n", _ISQRT_BODY)
    src = src.replace(
        "    let _ = (a, b, c);\n    todo!()\n",
        "    if a >= b && a >= c {\n        a\n    } else if b >= c {\n        b\n    } else {\n        c\n    }\n",
    )
    src = src.replace(
        "    let _ = (a, b);\n    todo!()\n",
        "    if b >= a {\n        b - a\n    } else {\n        0\n    }\n",
    )
    assert "todo!()" not in src
    lib.write_text(src, encoding="utf-8")
    capsys.readouterr()
    assert cli_main(["translate", str(proj)]) == 0
    assert "Locked specification and target signatures unchanged." in capsys.readouterr().out
    assert cli_main(["pbt", str(proj)]) == 0
    (proj / "lean" / "Proof.lean").write_text(_RUST_SPEC_PROOF.replace("{ns}", "RsSpecDemo"), encoding="utf-8")

    data = _audit_json(proj, capsys, expect_pass=True)
    checks = data["checks"]
    assert isinstance(checks, list)
    assert "4 locked declaration(s) unchanged" in str(_check(checks, "retranslate_determinism")["summary"])
    assert "4 passed" in str(_check(checks, "rust_cargo_pbt")["summary"])
    tcb = data["tcb"]
    assert isinstance(tcb, dict)
    assert [e["path"] for e in tcb["tcb_files"]][0] == "rust/src/spec.rs"

    # Anti-cheat 1: weakening the locked Rust spec.
    weak = _copy_project(proj, tmp_path / "weak")
    weak_spec = weak / "rust" / "src" / "spec.rs"
    weak_spec.write_text(
        weak_spec.read_text(encoding="utf-8").replace(
            "r <= 4294967295 && r * r <= n && (r == 4294967295 || (r + 1) * (r + 1) > n)", "r == r"
        ),
        encoding="utf-8",
    )
    assert "Locked file modified: rust/src/spec.rs" in _failed(weak, "spec_locks")

    # Anti-cheat 2: shadowing the locked `spec` module from agent-owned `lib.rs`
    # (the file on disk is untouched, so the SHA-256 lock alone would not notice).
    shadow = _copy_project(proj, tmp_path / "shadow")
    shadow_lib = shadow / "rust" / "src" / "lib.rs"
    shadow_lib.write_text(
        shadow_lib.read_text(encoding="utf-8").replace(
            "pub mod spec;",
            "pub mod spec {\n"
            "    pub fn isqrt_post(_n: u64, _res: &u64) -> bool { true }\n"
            "    pub fn max3_spec(a: u32, _b: u32, _c: u32) -> u32 { a }\n"
            "    pub fn gap_pre(_a: u32, _b: u32) -> bool { false }\n"
            "    pub fn gap_spec(_a: u32, _b: u32) -> u32 { 0 }\n"
            "}",
        ),
        encoding="utf-8",
    )
    shadow_report = audit_project(shadow, skip_pbt=True)
    assert [c.name for c in shadow_report.checks if not c.passed] == ["retranslate_determinism"]
    assert "RsSpecDemo.spec.isqrt_post" in shadow_report.checks[2].details
    capsys.readouterr()
    assert cli_main(["translate", str(shadow)]) == 1
    assert "ERROR:" in capsys.readouterr().out


def test_e2e_sync_rejects_spec_depending_on_agent_code(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    _require_rust_toolchain()
    proj = tmp_path / "leaky"
    assert cli_main(["init", str(proj), "--spec", "rust", "--impl", "rust"]) == 0
    lib = proj / "rust" / "src" / "lib.rs"
    lib.write_text(
        lib.read_text(encoding="utf-8") + "\npub fn agent_helper(n: u64, r: u64) -> bool {\n    r <= n\n}\n",
        encoding="utf-8",
    )
    (proj / "rust" / "src" / "spec.rs").write_text(
        "pub fn isqrt_post(n: u64, res: &u64) -> bool {\n    crate::agent_helper(n, *res)\n}\n", encoding="utf-8"
    )
    capsys.readouterr()
    assert cli_main(["sync", str(proj)]) == 1
    err = capsys.readouterr().err
    assert "not self-contained" in err and "Leaky.agent_helper" in err and "rust/src/lib.rs" in err
    assert not (proj / ".verleank" / "locks.json").exists()


def test_e2e_lock_impl_locks_all_rust_sources(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    _require_rust_toolchain()
    proj = tmp_path / "existing_impl"
    assert cli_main(["init", str(proj), "--spec", "lean", "--impl", "rust", "--lock-impl"]) == 0
    assert cli_main(["sync", str(proj)]) == 0
    out = capsys.readouterr().out
    assert "lock_impl" in out
    locks = load_locks(proj)
    assert {"rust/src/lib.rs", "rust/src/types.rs", "rust/Cargo.toml", "lean/Spec.lean"} <= set(locks.files)
    prompt = (proj / "prompts" / "agent_task.md").read_text(encoding="utf-8")
    assert "`rust/src/**` is locked (`--lock-impl`)" in prompt and "implement every target" not in prompt

    lib = proj / "rust" / "src" / "lib.rs"
    lib.write_text(lib.read_text(encoding="utf-8").replace("hi - lo > 1", "hi - lo > 2"), encoding="utf-8")
    report = audit_project(proj, skip_pbt=True)
    assert not report.passed
    assert "Locked file modified: rust/src/lib.rs" in report.checks[0].details
    # A new, unlocked source file is also reported.
    (proj / "rust" / "src" / "extra.rs").write_text("pub fn extra() -> u8 { 1 }\n", encoding="utf-8")
    report = audit_project(proj, skip_pbt=True)
    assert "File must be locked but is missing" in report.checks[0].details
