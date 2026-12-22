"""Charon + Aeneas toolchain discovery, Rust -> Lean translation, and Lake glue for Rust projects.

Everything Rust-specific that touches the external toolchain lives here so the trusted core
(`core/lean`, `core/python/pyspec`) never depends on Aeneas or Mathlib.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

from pyspec.ast_lower import lower_data_decls
from pyspec.lean_printer import LEAN_RESERVED_KEYWORDS, print_type
from pyspec.transpiler_core import PyDataDecl, lower_type
from verleank.rust_types import RustAdt, RustAdts, RustTypeError, named_fields, parse_llbc_adts, rust_type_to_lean
from verleank.sandbox import AgentSandbox

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
CORE_LEAN_DIR = REPO_ROOT / "core" / "lean"
CORE_LEAN_TOOLCHAIN = CORE_LEAN_DIR / "lean-toolchain"

# Rust sources whose Lean translation is locked by `verleank sync` (relative to the crate root).
LOCKED_RUST_SOURCES: tuple[str, ...] = ("src/types.rs", "src/spec.rs")
GENERATED_LEAN_FILES: tuple[str, ...] = ("Types.lean", "Funs.lean")
TRANSLATION_JSON = "translation.json"

ItemKind = Literal["function", "type", "global", "trait_decl", "trait_impl"]
ParamMode = Literal["value", "ref", "mut"]

_ITEM_SECTIONS: tuple[tuple[str, ItemKind], ...] = (
    ("functions", "function"),
    ("types", "type"),
    ("globals", "global"),
    ("trait_decls", "trait_decl"),
    ("trait_impls", "trait_impl"),
)


class AeneasError(Exception):
    """Raised when the Charon/Aeneas toolchain is missing, mismatched, or rejects a crate."""


# ---------------------------------------------------------------------------
# Toolchain discovery
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AeneasToolchain:
    """Resolved local Charon + Aeneas installation (prebuilt Lean backend included)."""

    aeneas_dir: Path
    aeneas_bin: Path
    charon_bin: Path
    lean_dir: Path
    lean_toolchain: str

    @property
    def packages_dir(self) -> Path:
        return self.lean_dir / ".lake" / "packages"


def _resolve_charon(aeneas_dir: Path) -> Path | None:
    env_bin = os.environ.get("VERLEANK_CHARON_BIN", "").strip()
    if env_bin:
        return Path(env_bin).expanduser()
    bundled = aeneas_dir / "charon" / "bin" / "charon"
    if bundled.exists():
        return bundled
    found = shutil.which("charon")
    return Path(found) if found is not None else None


def _validate_aeneas_dir(aeneas_dir: Path, *, source: str) -> AeneasToolchain:
    root = aeneas_dir.expanduser().resolve()
    lean_dir = root / "backends" / "lean"
    aeneas_bin = root / "bin" / "aeneas"
    if not lean_dir.is_dir() or not aeneas_bin.exists():
        raise AeneasError(
            f"{source}: `{root}` is not a built Aeneas checkout "
            "(expected `bin/aeneas` and `backends/lean/`)."
        )
    toolchain_file = lean_dir / "lean-toolchain"
    lean_toolchain = toolchain_file.read_text(encoding="utf-8").strip() if toolchain_file.exists() else ""
    expected = CORE_LEAN_TOOLCHAIN.read_text(encoding="utf-8").strip()
    if lean_toolchain != expected:
        raise AeneasError(
            f"{source}: Aeneas Lean backend at `{lean_dir}` is pinned to `{lean_toolchain or '?'}`, "
            f"but verleank requires `{expected}`. Check out and build a matching Aeneas revision."
        )
    if not (lean_dir / ".lake" / "build" / "lib" / "lean" / "Aeneas.olean").exists():
        raise AeneasError(
            f"{source}: Aeneas Lean backend at `{lean_dir}` is not built "
            "(run `lake build` in `backends/lean` once)."
        )
    if not (lean_dir / "lake-manifest.json").exists() or not (lean_dir / ".lake" / "packages").is_dir():
        raise AeneasError(
            f"{source}: Aeneas Lean backend at `{lean_dir}` has no `lake-manifest.json` / `.lake/packages`."
        )
    charon_bin = _resolve_charon(root)
    if charon_bin is None or not charon_bin.exists():
        raise AeneasError(
            f"{source}: Charon binary not found (set `VERLEANK_CHARON_BIN`, build "
            f"`{root / 'charon' / 'bin' / 'charon'}`, or put `charon` on PATH)."
        )
    return AeneasToolchain(
        aeneas_dir=root,
        aeneas_bin=aeneas_bin,
        charon_bin=charon_bin.resolve(),
        lean_dir=lean_dir,
        lean_toolchain=lean_toolchain,
    )


def resolve_aeneas_toolchain(
    aeneas_dir_override: str | Path | None = None,
    *,
    manifest_aeneas_dir: str = "",
) -> AeneasToolchain:
    """Locate Charon + Aeneas.

    Order: explicit `--aeneas-dir` -> `verleank.toml` `[rust].aeneas_dir` -> `VERLEANK_AENEAS_DIR` /
    `AENEAS_HOME` -> `aeneas` on PATH -> sibling checkout `<verleank>/../aeneas`. An explicitly
    configured location that fails validation is an error (it is never silently skipped).
    """
    if aeneas_dir_override is not None and str(aeneas_dir_override) != "":
        return _validate_aeneas_dir(Path(aeneas_dir_override), source="--aeneas-dir")
    if manifest_aeneas_dir:
        return _validate_aeneas_dir(Path(manifest_aeneas_dir), source="verleank.toml [rust].aeneas_dir")
    for env_var in ("VERLEANK_AENEAS_DIR", "AENEAS_HOME"):
        env_val = os.environ.get(env_var, "").strip()
        if env_val:
            return _validate_aeneas_dir(Path(env_val), source=f"${env_var}")

    errors: list[str] = []
    candidates: list[tuple[str, Path]] = []
    on_path = shutil.which("aeneas")
    if on_path is not None:
        candidates.append(("`aeneas` on PATH", Path(on_path).resolve().parent.parent))
    candidates.append(("sibling checkout", REPO_ROOT.parent / "aeneas"))
    for label, cand in candidates:
        try:
            return _validate_aeneas_dir(cand, source=label)
        except AeneasError as exc:
            errors.append(str(exc))
    raise AeneasError(
        "Charon + Aeneas toolchain not found. Pass `--aeneas-dir PATH`, set `VERLEANK_AENEAS_DIR`, "
        "or clone and build Aeneas next to verleank.\n  " + "\n  ".join(errors)
    )


# ---------------------------------------------------------------------------
# Translation (`charon cargo` + `aeneas -backend lean`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TranslatedItem:
    """One entry of Aeneas's `translation.json`."""

    kind: ItemKind
    lean_name: str
    rust_name: str
    lean_file: str
    source_file: str
    begin_line: int
    end_line: int
    is_local: bool
    is_opaque: bool = False
    is_loop: bool = False
    parent_lean_name: str = ""

    @property
    def is_user_function(self) -> bool:
        """Plain local function written by the user (no loop helper, no trait-impl method)."""
        return (
            self.kind == "function"
            and self.is_local
            and not self.is_loop
            and "{impl " not in self.rust_name
        )


@dataclass(frozen=True)
class RustSignature:
    """Reference-passing shape of a local Rust function, read from Charon's typed LLBC."""

    modes: tuple[ParamMode, ...]
    returns_unit: bool
    returns_borrow: bool
    is_generic: bool


@dataclass
class TranslationReport:
    """Result of translating one crate with Charon + Aeneas."""

    crate: str
    namespace: str
    aeneas_version: str
    charon_version: str
    items: list[TranslatedItem]
    types_lean: str
    funs_lean: str
    translation_json: str
    rust_signatures: dict[str, RustSignature] = field(default_factory=dict)
    rust_adts: dict[str, RustAdt] = field(default_factory=dict)

    def short_name(self, item: TranslatedItem) -> str:
        prefix = f"{self.namespace}."
        return item.lean_name[len(prefix) :] if item.lean_name.startswith(prefix) else item.lean_name

    def user_functions(self, *, source_file: str | None = None) -> list[TranslatedItem]:
        return [
            it
            for it in self.items
            if it.is_user_function and (source_file is None or it.source_file == source_file)
        ]

    def user_function(self, short_name: str) -> TranslatedItem | None:
        full = f"{self.namespace}.{short_name}"
        return next((it for it in self.items if it.is_user_function and it.lean_name == full), None)

    def generated_files(self) -> dict[str, str]:
        return {
            "Types.lean": self.types_lean,
            "Funs.lean": self.funs_lean,
            TRANSLATION_JSON: self.translation_json,
        }


def parse_translation_json(raw: dict[str, Any]) -> list[TranslatedItem]:
    """Parse Aeneas's `-emit-json` output into typed items."""
    items: list[TranslatedItem] = []
    for section, kind in _ITEM_SECTIONS:
        for entry in raw.get(section, []):
            if not isinstance(entry, dict):
                continue
            src_raw = entry.get("source")
            src: dict[str, Any] = src_raw if isinstance(src_raw, dict) else {}
            items.append(
                TranslatedItem(
                    kind=kind,
                    lean_name=str(entry.get("lean_name", "")),
                    rust_name=str(entry.get("rust_name", "")),
                    lean_file=str(entry.get("lean_file", "")),
                    source_file=str(src.get("file", "")),
                    begin_line=int(src.get("begin_line", 0)),
                    end_line=int(src.get("end_line", 0)),
                    is_local=bool(entry.get("is_local", False)),
                    is_opaque=bool(entry.get("is_opaque", False)),
                    is_loop="loop" in entry,
                    parent_lean_name=str(entry.get("parent_lean_name", "")),
                )
            )
    return items


# Charon hash-conses several kinds of values (types, trait refs, spans, ...) with independent id
# spaces; only type-shaped entries are collected.
_LLBC_TY_KEYS: frozenset[str] = frozenset(
    {
        "Adt",
        "Scalar",
        "Literal",
        "Ref",
        "RawPtr",
        "TypeVar",
        "Array",
        "Slice",
        "DynTrait",
        "TraitType",
        "FnPtr",
        "FnDef",
        "PtrMetadata",
        "Pattern",
        "Error",
    }
)


def _llbc_is_type(node: Any) -> bool:
    if isinstance(node, str):
        return node == "Never"
    return isinstance(node, dict) and len(node) == 1 and next(iter(node)) in _LLBC_TY_KEYS


def _llbc_dedup_table(node: Any, table: dict[int, Any]) -> None:
    """Collect Charon's hash-consed `{"Value": [id, ty]}` type definitions."""
    if isinstance(node, dict):
        if len(node) == 1 and "Value" in node:
            val = node["Value"]
            if isinstance(val, list) and len(val) == 2 and isinstance(val[0], int) and _llbc_is_type(val[1]):
                table.setdefault(val[0], val[1])
        for child in node.values():
            _llbc_dedup_table(child, table)
    elif isinstance(node, list):
        for child in node:
            _llbc_dedup_table(child, table)


def _llbc_resolve(node: Any, table: dict[int, Any]) -> Any:
    for _ in range(64):
        if isinstance(node, dict) and len(node) == 1:
            if "Deduplicated" in node and isinstance(node["Deduplicated"], int):
                node = table.get(node["Deduplicated"])
                continue
            val = node.get("Value")
            if isinstance(val, list) and len(val) == 2 and isinstance(val[0], int):
                node = val[1]
                continue
        break
    return node


def _llbc_contains_ref(node: Any, table: dict[int, Any], depth: int = 0) -> bool:
    node = _llbc_resolve(node, table)
    if depth > 32:
        return True
    if isinstance(node, dict):
        if "Ref" in node or "RawPtr" in node:
            return True
        return any(_llbc_contains_ref(child, table, depth + 1) for child in node.values())
    if isinstance(node, list):
        return any(_llbc_contains_ref(child, table, depth + 1) for child in node)
    return False


def parse_llbc_signatures(llbc: dict[str, Any]) -> dict[str, RustSignature]:
    """Read by-value / `&` / `&mut` parameter modes of local functions from Charon's LLBC.

    Only used to scaffold the untrusted `rust/tests/spec_pbt.rs` harness; an unexpected LLBC
    shape yields an empty mapping rather than an error.
    """
    try:
        translated = llbc["translated"]
        table: dict[int, Any] = {}
        _llbc_dedup_table(translated, table)
        sigs: dict[str, RustSignature] = {}
        for decl in translated.get("fun_decls", []):
            if not isinstance(decl, dict):
                continue
            meta = decl.get("item_meta", {})
            if not meta.get("is_local", False):
                continue
            idents: list[str] = []
            for elem in meta.get("name", []):
                if isinstance(elem, dict) and "Ident" in elem:
                    idents.append(str(elem["Ident"][0]))
                else:
                    idents = []
                    break
            if not idents:
                continue
            signature = decl["signature"]
            modes: list[ParamMode] = []
            for inp in signature.get("inputs", []):
                ty = _llbc_resolve(inp, table)
                if isinstance(ty, dict) and "Ref" in ty:
                    modes.append("mut" if ty["Ref"][2] == "Mut" else "ref")
                else:
                    modes.append("value")
            out_ty = _llbc_resolve(signature.get("output"), table)
            returns_unit = False
            if isinstance(out_ty, dict) and isinstance(out_ty.get("Adt"), dict):
                adt = out_ty["Adt"]
                generics = adt.get("generics", {})
                returns_unit = adt.get("builtin") == "Tuple" and not generics.get("types")
            generics_decl = decl.get("generics", {})
            is_generic = any(
                bool(generics_decl.get(key)) for key in ("types", "const_generics", "trait_clauses")
            )
            sigs["::".join(idents)] = RustSignature(
                modes=tuple(modes),
                returns_unit=returns_unit,
                returns_borrow=_llbc_contains_ref(signature.get("output"), table),
                is_generic=is_generic,
            )
        return sigs
    except (KeyError, TypeError, IndexError, AttributeError):
        return {}


def parse_llbc_types(llbc: dict[str, Any], items: list[TranslatedItem]) -> dict[str, RustAdt]:
    """The crate's structs and enums with their field names, keyed by `crate::...` path."""
    translated = llbc["translated"]
    table: dict[int, Any] = {}
    _llbc_dedup_table(translated, table)
    return parse_llbc_adts(
        translated,
        crate=str(translated["crate_name"]),
        lean_names={it.rust_name: it.lean_name for it in items if it.kind == "type" and it.is_local},
        resolve=lambda node: _llbc_resolve(node, table),
    )


def rust_crate_name(rust_dir: Path) -> str:
    """Return the crate's library name as rustc sees it (`-` normalized to `_`)."""
    cargo_toml = rust_dir / "Cargo.toml"
    if not cargo_toml.exists():
        raise AeneasError(f"Missing `{cargo_toml}`.")
    try:
        cfg = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
    except ValueError as exc:
        raise AeneasError(f"Invalid `{cargo_toml}`: {exc}") from exc
    lib = cfg.get("lib", {})
    package = cfg.get("package", {})
    name = (lib.get("name") if isinstance(lib, dict) else None) or (
        package.get("name") if isinstance(package, dict) else None
    )
    if not isinstance(name, str) or not name:
        raise AeneasError(f"`{cargo_toml}` has no `[package] name`.")
    return name.replace("-", "_")


def _tail(text: str, limit: int = 40) -> str:
    lines = [ln for ln in text.strip().splitlines() if ln.strip()]
    return "\n".join(lines[-limit:])


def translate_rust_crate(
    rust_dir: Path,
    out_lean_dir: Path | None,
    namespace: str,
    toolchain: AeneasToolchain,
    *,
    timeout_s: float = 180.0,
    sandbox: AgentSandbox | None = None,
) -> TranslationReport:
    """Translate `rust_dir` to Lean with Charon + Aeneas.

    `verleank audit` passes its `sandbox`: Charon drives a nightly `cargo` over the agent's crate.

    The crate is always translated into a fresh temporary directory, so the result never depends
    on stale output. When `out_lean_dir` (`<project>/lean/<Namespace>`) is given, the validated
    `Types.lean`, `Funs.lean`, and `translation.json` replace its previous contents.
    """
    if shutil.which("cargo") is None:
        raise AeneasError("`cargo` not found on PATH (Charon drives the Rust compiler through cargo).")
    cargo_toml = rust_dir / "Cargo.toml"
    if not cargo_toml.exists():
        raise AeneasError(f"Missing `{cargo_toml}`.")

    with tempfile.TemporaryDirectory(prefix="verleank_aeneas_") as tmp:
        tmp_dir = Path(tmp)
        llbc_path = tmp_dir / "crate.llbc"
        charon_args = [
            "cargo",
            "--preset=aeneas",
            f"--dest-file={llbc_path}",
            "--",
            "--manifest-path",
            str(cargo_toml),
        ]
        if sandbox is not None and sandbox.sandboxed:
            charon = sandbox.run_charon(
                toolchain.charon_bin, charon_args, rust_dir=rust_dir, out_dir=tmp_dir, timeout_s=timeout_s
            )
        else:
            charon = subprocess.run(
                [str(toolchain.charon_bin), *charon_args],
                cwd=rust_dir,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        if charon.returncode != 0 or not llbc_path.exists():
            raise AeneasError(
                "Charon failed to extract the Rust crate (does `cargo check` pass?):\n"
                + _tail(charon.stdout + "\n" + charon.stderr)
            )
        try:
            llbc = json.loads(llbc_path.read_text(encoding="utf-8"))
        except ValueError as exc:
            raise AeneasError(f"Charon produced an unreadable LLBC file: {exc}") from exc
        if isinstance(llbc, dict) and llbc.get("has_errors"):
            raise AeneasError(
                "Charon reported errors while extracting the crate:\n"
                + _tail(charon.stdout + "\n" + charon.stderr)
            )

        dest = tmp_dir / "out"
        aeneas = subprocess.run(
            [
                str(toolchain.aeneas_bin),
                "-backend",
                "lean",
                str(llbc_path),
                "-dest",
                str(dest),
                "-subdir",
                namespace,
                "-split-files",
                "-namespace",
                namespace,
                "-emit-json",
                "-no-progress-bar",
            ],
            cwd=tmp_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        aeneas_out = re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", aeneas.stdout + "\n" + aeneas.stderr)
        gen_dir = dest / namespace
        types_path = gen_dir / "Types.lean"
        funs_path = gen_dir / "Funs.lean"
        json_path = dest / TRANSLATION_JSON
        if aeneas.returncode != 0 or not (types_path.exists() and funs_path.exists() and json_path.exists()):
            raise AeneasError(
                "Aeneas failed to translate the crate to Lean (is it inside the supported safe-Rust subset?):\n"
                + _tail(aeneas_out)
            )

        emitted = sorted(p.name for p in gen_dir.iterdir())
        templates = [name for name in emitted if name not in GENERATED_LEAN_FILES]
        if templates:
            raise AeneasError(
                "Aeneas emitted external/opaque declaration templates "
                f"({', '.join(templates)}): the crate uses items that have no Lean model. "
                "Remove calls into unsupported `std` / external-crate APIs."
            )

        translation_json = json_path.read_text(encoding="utf-8")
        raw = json.loads(translation_json)
        items = parse_translation_json(raw)
        opaque = [it.lean_name for it in items if it.is_local and it.is_opaque]
        if opaque:
            raise AeneasError(
                "Aeneas translated local items as opaque (unverifiable): " + ", ".join(sorted(opaque))
            )

        report = TranslationReport(
            crate=str(raw.get("crate", "")),
            namespace=namespace,
            aeneas_version=str(raw.get("aeneas_version", "")),
            charon_version=str(raw.get("charon_version", "")),
            items=items,
            types_lean=types_path.read_text(encoding="utf-8"),
            funs_lean=funs_path.read_text(encoding="utf-8"),
            translation_json=translation_json,
            rust_signatures=parse_llbc_signatures(llbc) if isinstance(llbc, dict) else {},
            rust_adts=parse_llbc_types(llbc, items) if isinstance(llbc, dict) else {},
        )

    if out_lean_dir is not None:
        install_translation(report, out_lean_dir)
    return report


def install_translation(report: TranslationReport, out_lean_dir: Path) -> None:
    """Replace `out_lean_dir` with exactly the freshly generated files."""
    if out_lean_dir.exists():
        shutil.rmtree(out_lean_dir)
    out_lean_dir.mkdir(parents=True)
    for name, content in report.generated_files().items():
        (out_lean_dir / name).write_text(content, encoding="utf-8")


def compare_translation(report: TranslationReport, lean_ns_dir: Path) -> list[str]:
    """Return drift errors between `lean/<Namespace>/` on disk and a fresh translation."""
    errors: list[str] = []
    expected = report.generated_files()
    for name in GENERATED_LEAN_FILES:
        path = lean_ns_dir / name
        if not path.exists():
            errors.append(f"Missing generated file `lean/{lean_ns_dir.name}/{name}`.")
        elif path.read_text(encoding="utf-8") != expected[name]:
            errors.append(
                f"`lean/{lean_ns_dir.name}/{name}` differs from a fresh Charon + Aeneas translation "
                "of `rust/` (manual edit or stale output; run `verleank translate`)."
            )
    if lean_ns_dir.is_dir():
        for path in sorted(lean_ns_dir.rglob("*")):
            if path.is_file() and path.relative_to(lean_ns_dir).as_posix() not in expected:
                errors.append(
                    f"Unexpected file `lean/{lean_ns_dir.name}/{path.relative_to(lean_ns_dir).as_posix()}` "
                    "inside the generated translation directory."
                )
    return errors


# ---------------------------------------------------------------------------
# Locked declaration snapshots (`rust_locked_decls`)
# ---------------------------------------------------------------------------

_DOC_SOURCE_RE = re.compile(r"Source: '([^']+)'")
_LEAN_DECL_HEAD_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|divergent|irreducible_def)\s+)*"
    r"(?:def|abbrev|structure|inductive|class|instance|theorem|opaque|axiom)\s+([^\s:({\[]+)"
)


def split_lean_decl_blocks(lean_source: str, namespace: str) -> list[tuple[str, str]]:
    """Split Aeneas output into `(source_file, block_text)` per doc-commented declaration group."""
    lines = lean_source.splitlines()
    starts = [i for i, ln in enumerate(lines) if ln.startswith("/-- ")]
    blocks: list[tuple[str, str]] = []
    end_marker = f"end {namespace}"
    for idx, start in enumerate(starts):
        stop = starts[idx + 1] if idx + 1 < len(starts) else len(lines)
        body = lines[start:stop]
        for j, ln in enumerate(body):
            if ln.strip() == end_marker:
                body = body[:j]
                break
        text = "\n".join(ln.rstrip() for ln in body).strip() + "\n"
        m = _DOC_SOURCE_RE.search(text)
        blocks.append((m.group(1) if m else "", text))
    return blocks


def extract_decl_sources(types_lean: str, funs_lean: str, namespace: str) -> dict[str, tuple[str, str]]:
    """Map every declaration Aeneas emitted to `(rust_source_file, sha256(block))`.

    Keys are qualified Lean names (`<Namespace>.spec.isqrt_post`). Fails closed if a
    doc-commented block has no recognizable declaration head.
    """
    decls: dict[str, tuple[str, str]] = {}
    for source in (types_lean, funs_lean):
        for src_file, block in split_lean_decl_blocks(source, namespace):
            digest = hashlib.sha256(block.encode("utf-8")).hexdigest()
            names = _LEAN_DECL_HEAD_RE.findall(block)
            if not names:
                raise AeneasError(
                    f"Cannot identify the Lean declaration generated by Aeneas in block:\n{block}"
                )
            for short in names:
                decls[f"{namespace}.{short}"] = (src_file, digest)
    return decls


def extract_locked_decl_hashes(
    types_lean: str,
    funs_lean: str,
    translation: TranslationReport,
    *,
    locked_sources: tuple[str, ...] = LOCKED_RUST_SOURCES,
) -> dict[str, str]:
    """Snapshot the exact Lean text Aeneas emitted for everything defined in locked Rust files.

    Returns `{qualified Lean declaration name: sha256(block)}` for every declaration whose doc
    comment points at `src/types.rs` / `src/spec.rs`. `translate` and `audit` recompute this map
    and require equality, so an implementation that shadows a locked module (inline `mod spec`,
    `#[path]`, macro shadowing, ...) changes or removes entries and is rejected. Fails closed if
    a locked `translation.json` item cannot be located.
    """
    hashes = {
        name: digest
        for name, (src_file, digest) in extract_decl_sources(
            types_lean, funs_lean, translation.namespace
        ).items()
        if src_file in locked_sources
    }
    missing = sorted(
        it.lean_name
        for it in translation.items
        if it.is_local and it.source_file in locked_sources and it.lean_name not in hashes
    )
    if missing:
        raise AeneasError(
            "Cannot locate Lean declarations for locked Rust items: " + ", ".join(missing)
        )
    return hashes


def owning_declaration(const_name: str, declared: set[str] | dict[str, Any]) -> str | None:
    """Return the longest dotted prefix of `const_name` that Aeneas emitted as a declaration.

    Auto-generated constants (`Foo.mk`, `Foo.rec`, `f.match_1`, ...) are owned by the declaration
    they were derived from; a constant with no emitted owner returns `None` (fail closed).
    """
    parts = const_name.split(".")
    for end in range(len(parts), 0, -1):
        candidate = ".".join(parts[:end])
        if candidate in declared:
            return candidate
    return None


def diff_locked_decls(expected: dict[str, str], actual: dict[str, str]) -> list[str]:
    """Describe differences between locked and freshly extracted declaration snapshots."""
    errors: list[str] = []
    for name in sorted(set(expected) - set(actual)):
        errors.append(f"Locked Lean declaration `{name}` is no longer generated from the locked Rust sources.")
    for name in sorted(set(actual) - set(expected)):
        errors.append(f"Unexpected new Lean declaration `{name}` attributed to a locked Rust source.")
    for name in sorted(set(expected) & set(actual)):
        if expected[name] != actual[name]:
            errors.append(f"Locked Lean declaration `{name}` changed since `verleank sync`.")
    return errors


# ---------------------------------------------------------------------------
# Lake configuration (zero-network reuse of the prebuilt Aeneas + Mathlib packages)
# ---------------------------------------------------------------------------


def lake_dep_path(target_dir: Path, project_lean_dir: Path) -> str:
    """Path to `target_dir` for Lake: relative for in-repo projects with a nearby checkout, else absolute."""
    target_abs = target_dir.resolve()
    proj_abs = project_lean_dir.resolve()
    try:
        proj_abs.relative_to(REPO_ROOT.resolve())
        target_abs.relative_to(REPO_ROOT.resolve().parent)
        return Path(os.path.relpath(target_abs, proj_abs)).as_posix()
    except ValueError:
        return target_abs.as_posix()


def render_aeneas_lakefile(
    pkg_name: str,
    namespace: str,
    *,
    aeneas_path: str,
    with_spec: bool,
    verleank_path: str = "",
    with_types: bool = False,
    with_spec_equiv: bool = False,
    with_time: bool = False,
) -> str:
    """Render `lean/lakefile.toml` for a Rust + Aeneas project."""
    libs = [namespace]
    if verleank_path:
        if with_types:
            libs.append("GeneratedTypes")
        libs.extend(["GeneratedSpec", "RustBridge"])
    if with_spec:
        libs.append("Spec")
    if with_spec_equiv:
        libs.append("SpecEquiv")
    if with_time:
        libs.extend(["TimeM", "TimedFuns"])
    libs.extend(["Challenge", "Proof"])
    default_targets = '["SpecEquiv", "Proof"]' if with_spec_equiv else '["Proof"]'
    parts: list[str] = [
        f'name = "{pkg_name}"',
        'version = "0.1.0"',
        f"defaultTargets = {default_targets}",
        "",
        "[[require]]",
        'name = "aeneas"',
        f'path = "{aeneas_path}"',
    ]
    if verleank_path:
        parts.extend(
            [
                "",
                "[[require]]",
                'name = "verleank"',
                f'path = "{verleank_path}"',
            ]
        )
    for lib in libs:
        parts.extend(["", "[[lean_lib]]", f'name = "{lib}"'])
        if lib == namespace:
            # Aeneas emits `<Namespace>/Types.lean` and `<Namespace>/Funs.lean` (no root module).
            parts.append(f'globs = ["{namespace}.+"]')
    parts.append("")
    return "\n".join(parts)


def render_aeneas_lake_manifest(
    pkg_name: str,
    toolchain: AeneasToolchain,
    *,
    aeneas_path: str,
    packages_base: str,
    verleank_path: str = "",
) -> str:
    """Render `lean/lake-manifest.json` pinning Aeneas (and optionally `verleank`) as local path packages.

    Every package (Mathlib, Batteries, ...) already materialized under the Aeneas checkout is
    listed as a `path` entry, so Lake never invokes git, never runs Mathlib's cache hook, and
    never touches the network.
    """
    base = json.loads((toolchain.lean_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    packages: list[dict[str, Any]] = [
        {
            "type": "path",
            "scope": "",
            "name": "aeneas",
            "manifestFile": "lake-manifest.json",
            "inherited": False,
            "dir": aeneas_path,
            "configFile": "lakefile.lean",
        }
    ]
    if verleank_path:
        packages.append(
            {
                "type": "path",
                "scope": "",
                "name": "verleank",
                "manifestFile": "lake-manifest.json",
                "inherited": False,
                "dir": verleank_path,
                "configFile": "lakefile.toml",
            }
        )
    for pkg in base.get("packages", []):
        name = str(pkg["name"])
        packages.append(
            {
                "type": "path",
                "scope": str(pkg.get("scope", "")),
                "name": name,
                "manifestFile": str(pkg.get("manifestFile", "lake-manifest.json")),
                "inherited": True,
                "dir": f"{packages_base}/{name}",
                "configFile": str(pkg.get("configFile", "lakefile.toml")),
            }
        )
    manifest = {
        "version": base.get("version", "1.1.0"),
        "packagesDir": ".lake/packages",
        "packages": packages,
        "name": pkg_name,
        "lakeDir": ".lake",
    }
    return json.dumps(manifest, indent=1) + "\n"


def write_aeneas_lake_config(
    lean_dir: Path,
    pkg_name: str,
    namespace: str,
    toolchain: AeneasToolchain,
    *,
    with_spec: bool,
    with_python_spec: bool = False,
    with_types: bool = False,
    with_spec_equiv: bool = False,
    with_time: bool = False,
) -> None:
    """(Re)write `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` for the project."""
    lean_dir.mkdir(parents=True, exist_ok=True)
    (lean_dir / "lean-toolchain").write_text(toolchain.lean_toolchain + "\n", encoding="utf-8")
    aeneas_path = lake_dep_path(toolchain.lean_dir, lean_dir)
    verleank_path = lake_dep_path(CORE_LEAN_DIR, lean_dir) if with_python_spec else ""
    (lean_dir / "lakefile.toml").write_text(
        render_aeneas_lakefile(
            pkg_name,
            namespace,
            aeneas_path=aeneas_path,
            with_spec=with_spec,
            verleank_path=verleank_path,
            with_types=with_types,
            with_spec_equiv=with_spec_equiv,
            with_time=with_time,
        ),
        encoding="utf-8",
    )
    (lean_dir / "lake-manifest.json").write_text(
        render_aeneas_lake_manifest(
            pkg_name,
            toolchain,
            aeneas_path=aeneas_path,
            packages_base=f"{aeneas_path}/.lake/packages",
            verleank_path=verleank_path,
        ),
        encoding="utf-8",
    )


# ---------------------------------------------------------------------------
# Hardlink staging of the prebuilt packages for `bwrap` (`lake comparator`)
# ---------------------------------------------------------------------------

_STAGE_COPY_SUFFIXES: tuple[str, ...] = (".trace", ".hash", ".json", ".toml", ".rsp")
_STAGE_PREFIX = "_bwrap_stage_verleank_"


def _is_mutable_lake_file(name: str, rel_dir: str) -> bool:
    return (
        name.endswith(_STAGE_COPY_SUFFIXES)
        or name.startswith("lakefile.")
        or name == "lean-toolchain"
        or rel_dir.replace(os.sep, "/").endswith(".lake/config")
        or "/.lake/config/" in rel_dir.replace(os.sep, "/") + "/"
    )


def _stage_tree(src: Path, dst: Path, *, skip_nested_packages: bool) -> None:
    for root, dirs, files in os.walk(src):
        rel = os.path.relpath(root, src)
        dirs[:] = [
            d
            for d in dirs
            if d != ".git"
            and not (skip_nested_packages and rel == ".lake" and (d == "packages" or d.startswith(_STAGE_PREFIX)))
        ]
        if skip_nested_packages and rel == ".lake":
            files = [f for f in files if not f.endswith((".tar.gz", ".tar.gz.trace"))]
        out_dir = dst if rel == "." else dst / rel
        out_dir.mkdir(parents=True, exist_ok=True)
        for fname in files:
            s = os.path.join(root, fname)
            d = os.path.join(out_dir, fname)
            if os.path.islink(s):
                continue
            if not _is_mutable_lake_file(fname, rel):
                try:
                    os.link(s, d)
                    continue
                except OSError:
                    pass  # cross-device or protected hardlinks: fall back to a private copy
            with open(s, "rb") as fin:
                data = fin.read()
            with open(d, "wb") as fout:
                fout.write(data)
            st = os.stat(s)
            os.utime(d, ns=(st.st_atime_ns, st.st_mtime_ns))


def _stage_verleank_speccore(dst_pkg_dir: Path) -> None:
    """Stage a minimal zero-git `verleank` (`SpecCore`-only) package for Rust `--spec python` stages."""
    dst_pkg_dir.mkdir(parents=True, exist_ok=True)
    for fname in ("lean-toolchain", "SpecCore.lean"):
        src_f = CORE_LEAN_DIR / fname
        if src_f.exists():
            shutil.copy2(src_f, dst_pkg_dir / fname)
    sc_src = CORE_LEAN_DIR / "SpecCore"
    if sc_src.is_dir():
        shutil.copytree(
            sc_src,
            dst_pkg_dir / "SpecCore",
            dirs_exist_ok=True,
            ignore=shutil.ignore_patterns("PBT.lean"),
        )
    src_lib = CORE_LEAN_DIR / ".lake" / "build" / "lib" / "lean"
    dst_lib = dst_pkg_dir / ".lake" / "build" / "lib" / "lean"
    if src_lib.is_dir():
        dst_lib.mkdir(parents=True, exist_ok=True)
        for item in src_lib.glob("SpecCore*"):
            if item.is_dir():
                shutil.copytree(item, dst_lib / item.name, dirs_exist_ok=True)
            elif item.is_file():
                shutil.copy2(item, dst_lib / item.name)
    (dst_pkg_dir / "lakefile.toml").write_text(
        'name = "verleank"\n'
        'version = "0.1.0"\n'
        'defaultTargets = ["SpecCore"]\n\n'
        "[[lean_lib]]\n"
        'name = "SpecCore"\n',
        encoding="utf-8",
    )


def stage_aeneas_packages(
    toolchain: AeneasToolchain, packages_dir: Path, *, with_verleank: bool = False
) -> None:
    """Materialize `.lake/packages/{aeneas,mathlib,...}` (and optionally `verleank`) for `bwrap`.

    Immutable build artifacts (`.olean`, `.ilean`, `.c`, sources, ...) are hardlinked, so staging
    the multi-gigabyte Mathlib build takes seconds; small Lake metadata (`.trace`, `.hash`,
    manifests, compiled configuration) is copied so nothing Lake may rewrite is shared with the
    original checkout. `.git` directories and nested package directories are skipped.
    """
    packages_dir.mkdir(parents=True, exist_ok=True)
    _stage_tree(toolchain.lean_dir, packages_dir / "aeneas", skip_nested_packages=True)
    if with_verleank:
        _stage_verleank_speccore(packages_dir / "verleank")
    base = json.loads((toolchain.lean_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    for pkg in base.get("packages", []):
        name = str(pkg["name"])
        src = toolchain.packages_dir / name
        if not src.is_dir():
            raise AeneasError(f"Aeneas dependency `{name}` is missing under `{toolchain.packages_dir}`.")
        _stage_tree(src, packages_dir / name, skip_nested_packages=False)


def stage_parent_dir(project_dir: Path, toolchain: AeneasToolchain) -> Path:
    """Directory in which to create the `bwrap` stage: always on the Aeneas checkout's filesystem."""
    hidden = project_dir / ".verleank"
    try:
        hidden.mkdir(parents=True, exist_ok=True)
        if hidden.stat().st_dev == toolchain.lean_dir.stat().st_dev:
            return hidden
    except OSError:
        pass
    return toolchain.lean_dir / ".lake"


def make_stage_dir(project_dir: Path, toolchain: AeneasToolchain) -> Path:
    """Create a fresh, uniquely named stage directory (caller removes it)."""
    return Path(tempfile.mkdtemp(prefix=_STAGE_PREFIX, dir=stage_parent_dir(project_dir, toolchain)))


# ---------------------------------------------------------------------------
# Lean (Aeneas.Std) type -> Rust type mapping for generated test harnesses
# ---------------------------------------------------------------------------

_SCALAR_TYPES: dict[str, str] = {
    "U8": "u8",
    "U16": "u16",
    "U32": "u32",
    "U64": "u64",
    "U128": "u128",
    "Usize": "usize",
    "I8": "i8",
    "I16": "i16",
    "I32": "i32",
    "I64": "i64",
    "I128": "i128",
    "Isize": "isize",
}
_TYPE_TOKEN_RE = re.compile(r"\s*(×|\(|\)|[^\s()×]+)")
_STD_PREFIXES: tuple[str, ...] = ("Aeneas.Std.", "Std.")


class _LeanTypeParser:
    def __init__(self, text: str, *, rust_namespace: str, owned: bool, crate_prefix: str) -> None:
        self.text = text
        self.tokens = _TYPE_TOKEN_RE.findall(text)
        self.pos = 0
        self.rust_namespace = rust_namespace
        self.owned = owned
        self.crate_prefix = crate_prefix

    def _fail(self, why: str) -> AeneasError:
        return AeneasError(f"Cannot map Lean type `{self.text}` to a Rust type ({why}).")

    def _peek(self) -> str | None:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def _next(self) -> str:
        tok = self._peek()
        if tok is None:
            raise self._fail("unexpected end of type")
        self.pos += 1
        return tok

    def parse(self) -> str:
        result = self._prod()
        if self._peek() is not None:
            raise self._fail(f"unexpected `{self._peek()}`")
        return result

    def _prod(self) -> str:
        parts = [self._app()]
        while self._peek() == "×":
            self._next()
            parts.append(self._app())
        return parts[0] if len(parts) == 1 else "(" + ", ".join(parts) + ")"

    def _atom(self) -> str:
        tok = self._next()
        if tok == "(":
            inner = self._prod()
            if self._next() != ")":
                raise self._fail("unbalanced parentheses")
            return inner
        if tok in (")", "×"):
            raise self._fail(f"unexpected `{tok}`")
        return self._ident(tok, applied=False)

    def _app(self) -> str:
        tok = self._peek()
        if tok is None or tok in ("(", ")", "×"):
            return self._atom()
        self._next()
        return self._ident(tok, applied=True)

    def _ident(self, raw: str, *, applied: bool) -> str:
        name = raw
        for prefix in _STD_PREFIXES:
            if name.startswith(prefix):
                name = name[len(prefix) :]
                break
        if name in _SCALAR_TYPES:
            return _SCALAR_TYPES[name]
        if name == "Bool":
            return "bool"
        if name in ("Unit", "PUnit"):
            return "()"
        if name == "Char":
            return "char"
        if name == "Str":
            return "String" if self.owned else "&str"
        if name in ("String", "alloc.string.String"):
            return "String"
        if name in ("Slice", "alloc.vec.Vec", "Option", "Array"):
            if not applied:
                raise self._fail(f"`{name}` needs a type argument")
            elem = self._atom()
            if name == "Slice":
                return f"Vec<{elem}>" if self.owned else f"&[{elem}]"
            if name == "alloc.vec.Vec":
                return f"Vec<{elem}>"
            if name == "Option":
                return f"Option<{elem}>"
            length = self._next()
            m = re.fullmatch(r"(\d+)#usize", length)
            if m is None:
                raise self._fail(f"unsupported array length `{length}`")
            return f"[{elem}; {m.group(1)}]"
        ns_prefix = f"{self.rust_namespace}."
        if self.rust_namespace and name.startswith(ns_prefix):
            path = name[len(ns_prefix) :].split(".")
            if all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", seg) for seg in path):
                return self.crate_prefix + "::".join(path)
        raise self._fail(f"unsupported type `{raw}`")


def lean_type_to_rust_type(
    lean_ty: str,
    *,
    rust_namespace: str,
    owned: bool = False,
    crate_prefix: str = "",
) -> str:
    """Map an `Aeneas.Std` Lean type (as printed by the environment inspector) to Rust syntax.

    `owned=True` yields a type that can be generated and stored by a test harness (`Slice T`
    becomes `Vec<T>`, `Str` becomes `String`); otherwise the borrowed surface form (`&[T]`,
    `&str`) is produced. Local types `<Namespace>.a.B` map to `<crate_prefix>a::B`.
    """
    return _LeanTypeParser(
        lean_ty, rust_namespace=rust_namespace, owned=owned, crate_prefix=crate_prefix
    ).parse()


def pascal_case(name: str) -> str:
    """`rust_isqrt` / `my-crate` -> `RustIsqrt` / `MyCrate` (a valid Lean namespace component)."""
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", name) if p]
    result = "".join(p[0].upper() + p[1:] for p in parts)
    if not result or result[0].isdigit():
        result = f"Crate{result}"
    return result


# ---------------------------------------------------------------------------
# Locked `RustBridge.lean`: Aeneas machine types -> mathematical `pyspec` types
# ---------------------------------------------------------------------------

_SIGNED_SCALARS: frozenset[str] = frozenset({"I8", "I16", "I32", "I64", "I128", "Isize"})
_UNSIGNED_SCALARS: frozenset[str] = frozenset({"U8", "U16", "U32", "U64", "U128", "Usize"})


def _lean_field(name: str) -> str:
    return f"«{name}»" if name in LEAN_RESERVED_KEYWORDS else name


def _adt_field_bridge(value: str, rust_lean_ty: str, spec_lean_ty: str) -> str:
    # Emitted inside `namespace RustBridge`, where a recursive call must use the short name.
    return rust_bridge_expr(rust_lean_ty, spec_lean_ty, value).replace("RustBridge.", "")


def render_adt_bridges(spec_types: list[str], decls: list[PyDataDecl], adts: RustAdts) -> list[str]:
    """Lean functions mapping each user-defined Rust type to its Python counterpart.

    Covers every dataclass / union that occurs in `spec_types` (the Lean types of the targets'
    parameters and results), directly or inside another one. A type is matched with the Rust type of
    the same name, and its fields and variants must agree exactly by name.
    """
    by_name = {d.name: d for d in decls}
    done: list[str] = []
    active: list[str] = []
    out: list[str] = []

    def names_in(lean_ty: str) -> list[str]:
        return [w for w in re.findall(r"[^\W\d][\w']*", lean_ty) if w in by_name]

    def mismatch(kind: str, where: str, py: list[str], rs: list[str]) -> AeneasError:
        return AeneasError(
            f"{where}: Python {kind} {sorted(py)} do not match Rust {kind} {sorted(rs)} (they must agree by name)."
        )

    def visit(name: str) -> None:
        if name in done:
            return
        active.append(name)
        decl = by_name[name]
        found = [a for a in adts.values() if a.name == name]
        if len(found) != 1:
            raise AeneasError(
                f"Python type `{name}` needs exactly one Rust type named `{name}` "
                f"(found {[a.path for a in found] or 'none'}). Define it in `rust/src/types.rs`."
            )
        adt = found[0]
        if adt.is_generic:
            raise AeneasError(f"Rust type `{adt.path}` is generic; specification types must be monomorphic.")
        if adt.is_enum != decl.is_sum:
            want = "an enum" if decl.is_sum else "a struct"
            raise AeneasError(f"Rust type `{adt.path}` must be {want} to match Python type `{name}`.")
        rust_ctors = {c.name: c for c in adt.ctors}
        if decl.is_sum and set(rust_ctors) != {c.name for c in decl.constructors}:
            raise mismatch("variants", f"`{name}`", [c.name for c in decl.constructors], list(rust_ctors))
        lines: list[str] = []
        for py_ctor in decl.constructors:
            rust_ctor = rust_ctors[py_ctor.name if decl.is_sum else "mk"]
            where = f"`{name}.{py_ctor.name}`" if decl.is_sum else f"`{name}`"
            rust_fields, wrapped = named_fields(adt, rust_ctor, adts)
            rust_types = dict(rust_fields)
            if set(rust_types) != {f.name for f in py_ctor.fields}:
                raise mismatch("fields", where, [f.name for f in py_ctor.fields], list(rust_types))
            binders = [f"a{i}" if py_ctor.fields else "_" for i in range(len(rust_ctor.fields))]
            position = {field: i for i, (field, _) in enumerate(rust_fields)}
            values: list[str] = []
            for f in py_ctor.fields:
                spec_ty = print_type(lower_type(f.ty))
                for dep in names_in(spec_ty):
                    if dep in active and (dep != name or spec_ty.strip("() ") != name):
                        raise AeneasError(f"{where}: recursion through field `{f.name}` is not supported.")
                    if dep != name:
                        visit(dep)
                if not decl.is_sum:
                    source = f"r.{_lean_field(f.name)}"
                elif wrapped is not None:
                    source = f"a0.{_lean_field(f.name)}"
                else:
                    source = f"a{position[f.name]}"
                try:
                    values.append(_adt_field_bridge(source, rust_type_to_lean(rust_types[f.name], adts), spec_ty))
                except (RustTypeError, AeneasError) as exc:
                    raise AeneasError(f"{where}, field `{f.name}`: {exc}") from exc
            if decl.is_sum:
                lhs = " ".join([f".{_lean_field(rust_ctor.name)}", *binders])
                lines.append(f"  | {lhs} => {' '.join([f'.{_lean_field(py_ctor.name)}', *values])}")
            else:
                lines = [f"  {_lean_field(f.name)} := {v}" for f, v in zip(py_ctor.fields, values, strict=True)]
        head = f"@[simp] def toSpec_{name}"
        if decl.is_sum:
            out.append("\n".join([f"{head} : {adt.lean_name} → GeneratedTypes.{name}", *lines]))
        elif lines:
            out.append("\n".join([f"{head} (r : {adt.lean_name}) : GeneratedTypes.{name} where", *lines]))
        else:
            out.append(f"{head} (_ : {adt.lean_name}) : GeneratedTypes.{name} := ⟨⟩")
        active.pop()
        done.append(name)

    try:
        used = {name for ty in spec_types for name in names_in(ty)}
        for d in decls:
            if d.name in used:
                visit(d.name)
    except RustTypeError as exc:
        raise AeneasError(str(exc)) from exc
    return out


def project_rust_bridge_lean(
    spec_source: str, spec_types: list[str], adts: RustAdts, namespace: str
) -> str:
    """`lean/RustBridge.lean` for one project: the fixed scalar / container bridge plus its own types."""
    bridges = render_adt_bridges(spec_types, lower_data_decls(spec_source), adts)
    base = render_rust_bridge_lean()
    if not bridges:
        return base
    base = base.replace("import Aeneas\n", f"import Aeneas\nimport {namespace}.Types\nimport GeneratedTypes\n", 1)
    end = "end RustBridge\n"
    note = "/-! Types declared in both `spec/spec.py` and `rust/src/types.rs`, matched field by field by name. -/"
    return base.removesuffix(end) + "\n\n".join([note, *bridges, end])


def render_rust_bridge_lean() -> str:
    """The project-independent part of `lean/RustBridge.lean`: `Aeneas.Std` types to `pyspec` Lean types."""
    return """import Aeneas

/-!
LOCKED Rust <-> Python-spec value bridge generated by `verleank sync`. Do NOT edit.

Maps fixed-width `Aeneas.Std` machine types (`I64`, `U64`, `Usize`, `Slice`, `alloc.vec.Vec`, ...)
to the mathematical Lean types emitted by `pyspec` (`Int`, `Array`, `Option`, `Bool`).
-/

namespace RustBridge

open Aeneas.Std

@[simp] def toSpecInt_I8 (x : I8) : Int := x.val
@[simp] def toSpecInt_I16 (x : I16) : Int := x.val
@[simp] def toSpecInt_I32 (x : I32) : Int := x.val
@[simp] def toSpecInt_I64 (x : I64) : Int := x.val
@[simp] def toSpecInt_I128 (x : I128) : Int := x.val
@[simp] def toSpecInt_Isize (x : Isize) : Int := x.val

@[simp] def toSpecInt_U8 (x : U8) : Int := (x.val : Int)
@[simp] def toSpecInt_U16 (x : U16) : Int := (x.val : Int)
@[simp] def toSpecInt_U32 (x : U32) : Int := (x.val : Int)
@[simp] def toSpecInt_U64 (x : U64) : Int := (x.val : Int)
@[simp] def toSpecInt_U128 (x : U128) : Int := (x.val : Int)
@[simp] def toSpecInt_Usize (x : Usize) : Int := (x.val : Int)

@[simp] def toSpecNat_U8 (x : U8) : Nat := x.val
@[simp] def toSpecNat_U16 (x : U16) : Nat := x.val
@[simp] def toSpecNat_U32 (x : U32) : Nat := x.val
@[simp] def toSpecNat_U64 (x : U64) : Nat := x.val
@[simp] def toSpecNat_U128 (x : U128) : Nat := x.val
@[simp] def toSpecNat_Usize (x : Usize) : Nat := x.val

@[simp] def toSpecBool (b : Bool) : Bool := b
@[simp] def toSpecUnit (u : Unit) : Unit := u

@[simp] def toSpecSlice {α β : Type} (f : α → β) (s : Slice α) : Array β :=
  (s.val.map f).toArray

@[simp] def toSpecVec {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : Array β :=
  (v.val.map f).toArray

@[simp] def toSpecOption {α β : Type} (f : α → β) (o : Option α) : Option β :=
  o.map f

@[simp] def toSpecProd {α₁ α₂ β₁ β₂ : Type}
    (f : α₁ → β₁) (g : α₂ → β₂) (p : α₁ × α₂) : β₁ × β₂ :=
  (f p.1, g p.2)

@[simp] theorem toSpecSlice_size {α β : Type} (f : α → β) (s : Slice α) :
    (toSpecSlice f s).size = s.val.length := by
  simp [toSpecSlice]

@[simp] theorem toSpecVec_size {α β : Type} (f : α → β) (v : alloc.vec.Vec α) :
    (toSpecVec f v).size = v.val.length := by
  simp [toSpecVec]

@[simp] theorem toSpecSlice_getElem? {α β : Type} (f : α → β) (s : Slice α) (i : Nat) :
    (toSpecSlice f s)[i]? = (s.val[i]?).map f := by
  simp [toSpecSlice]

@[simp] theorem toSpecVec_getElem? {α β : Type} (f : α → β) (v : alloc.vec.Vec α) (i : Nat) :
    (toSpecVec f v)[i]? = (v.val[i]?).map f := by
  simp [toSpecVec]

end RustBridge
"""


def _strip_outer_parens(text: str) -> str:
    s = " ".join(text.strip().split())
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wraps = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    wraps = False
                    break
        if not wraps or depth != 0:
            break
        s = s[1:-1].strip()
    return s


def _split_top_prod(text: str) -> list[str]:
    """Components of a product type; `A × (B × C)` and `A × B × C` are the same Lean type."""
    s = _strip_outer_parens(text)
    parts: list[str] = []
    depth = 0
    start = 0
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "×" and depth == 0:
            parts.append(s[start:i].strip())
            start = i + 1
    last = s[start:].strip()
    return [*parts, *_split_top_prod(last)] if parts and _strip_outer_parens(last) != last else [*parts, last]


def _strip_std_prefix(name: str) -> str:
    for prefix in _STD_PREFIXES:
        if name.startswith(prefix):
            return name[len(prefix) :]
    return name


def _split_unary_app(text: str) -> tuple[str, str] | None:
    s = _strip_outer_parens(text)
    toks = _TYPE_TOKEN_RE.findall(s)
    if len(toks) < 2 or toks[0] in ("(", ")", "×"):
        return None
    head = _strip_std_prefix(toks[0])
    rest = s[len(toks[0]) :].strip()
    return head, _strip_outer_parens(rest)


def rust_bridge_fn(rust_lean_ty: str, spec_lean_ty: str) -> str:
    """Return a Lean function term `f : <rust_lean_ty> -> <spec_lean_ty>` in `RustBridge`.

    Raises `AeneasError` if the Rust machine type cannot be bridged to the `pyspec` Lean type.
    """
    r_parts = _split_top_prod(rust_lean_ty)
    s_parts = _split_top_prod(spec_lean_ty)
    if len(r_parts) > 1 or len(s_parts) > 1:
        if len(r_parts) != len(s_parts):
            raise AeneasError(
                f"Product arity mismatch between Rust type `{rust_lean_ty}` and Python spec type `{spec_lean_ty}`."
            )
        # Right-nested product folding to match Lean `×`.
        acc = rust_bridge_fn(r_parts[-1], s_parts[-1])
        for rp, sp in reversed(list(zip(r_parts[:-1], s_parts[:-1], strict=True))):
            left = rust_bridge_fn(rp, sp)
            acc = f"(RustBridge.toSpecProd {left} {acc})"
        return acc

    r_clean = _strip_std_prefix(_strip_outer_parens(rust_lean_ty))
    s_clean = _strip_outer_parens(spec_lean_ty)

    # User-defined types: `render_adt_bridges` generates this function and checks the fields.
    if "." in r_clean and re.fullmatch(r"[^\W\d][\w']*", s_clean) and r_clean.rsplit(".", 1)[-1] == s_clean:
        return f"RustBridge.toSpec_{s_clean}"

    if s_clean == "Int":
        if r_clean in _SIGNED_SCALARS or r_clean in _UNSIGNED_SCALARS:
            return f"RustBridge.toSpecInt_{r_clean}"
        raise AeneasError(
            f"Cannot bridge Rust type `{rust_lean_ty}` to Python spec `Int` (expected a Rust integer scalar)."
        )
    if s_clean == "Nat":
        if r_clean in _UNSIGNED_SCALARS:
            return f"RustBridge.toSpecNat_{r_clean}"
        raise AeneasError(
            f"Cannot bridge Rust type `{rust_lean_ty}` to Python spec `Nat` (expected an unsigned Rust integer)."
        )
    if s_clean == "Bool" and r_clean == "Bool":
        return "RustBridge.toSpecBool"
    if s_clean == "Unit" and r_clean in ("Unit", "PUnit"):
        return "RustBridge.toSpecUnit"

    r_app = _split_unary_app(rust_lean_ty)
    s_app = _split_unary_app(spec_lean_ty)
    if r_app is not None and s_app is not None:
        r_head, r_arg = r_app
        s_head, s_arg = s_app
        if s_head == "Array" and r_head == "Slice":
            elem_fn = rust_bridge_fn(r_arg, s_arg)
            return f"(RustBridge.toSpecSlice {elem_fn})"
        if s_head == "Array" and r_head == "alloc.vec.Vec":
            elem_fn = rust_bridge_fn(r_arg, s_arg)
            return f"(RustBridge.toSpecVec {elem_fn})"
        if s_head == "Option" and r_head == "Option":
            elem_fn = rust_bridge_fn(r_arg, s_arg)
            return f"(RustBridge.toSpecOption {elem_fn})"

    raise AeneasError(
        f"Cannot bridge Rust Lean type `{rust_lean_ty}` to Python spec Lean type `{spec_lean_ty}`."
    )


def rust_bridge_expr(rust_lean_ty: str, spec_lean_ty: str, expr: str) -> str:
    """Apply `rust_bridge_fn` to Lean expression `expr` (simplifying Bool/Unit identity cleanly)."""
    fn = rust_bridge_fn(rust_lean_ty, spec_lean_ty)
    if fn in ("RustBridge.toSpecBool", "RustBridge.toSpecUnit"):
        return expr
    return f"({fn} {expr})"
