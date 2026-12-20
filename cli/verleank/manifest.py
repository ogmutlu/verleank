"""Project manifest (`verleank.toml`) and SHA-256 lockfile (`.verleank/locks.json`)."""

from __future__ import annotations

import hashlib
import json
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

OriginKind = Literal["python", "lean", "rust"]
BodyKind = Literal["stub", "executable"]
ContractKind = Literal["bool", "prop", "none"]
ImplSource = Literal["lean", "python", "rust"]
SpecSource = Literal["python", "lean", "rust"]
PBTRelationKind = Literal["exact", "contract_and_status"]
TranspilerMode = Literal["python", "native"]

_MANIFEST_NAME = "verleank.toml"


def sha256_text(text: str) -> str:
    """Return hex SHA-256 digest of UTF-8 text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    """Return hex SHA-256 digest of a file's raw bytes."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


@dataclass
class TargetSpec:
    """Single verified entrypoint declared via `@target` (Python) or `verleank.toml` (Lean)."""

    name: str
    body: BodyKind
    contract: ContractKind
    contract_reason: str = ""
    params: list[tuple[str, str]] = field(default_factory=list)
    ret_type: str = "int"
    lean_params: list[tuple[str, str]] = field(default_factory=list)
    lean_ret_type: str = "Int"
    impl: ImplSource = "lean"
    lean_spec: bool = False
    oracle: str | None = None
    pbt_relation: PBTRelationKind = "exact"
    ffi: bool = True
    has_pre: bool = False
    pre_decidable: bool = True
    has_post: bool = False
    prop_tip: str = ""

    @property
    def uses_spec_post(self) -> bool:
        """True when `Challenge.lean` / `Proof.lean` target `<spec>_post` rather than `<spec>_spec`."""
        return self.has_post or self.lean_spec

    @property
    def has_spec_equiv(self) -> bool:
        """True when `SpecEquiv.lean` has at least one equivalence/refinement theorem for this target."""
        if not self.lean_spec:
            return self.has_pre or self.has_post or self.body == "executable"
        return self.has_pre or self.has_post or (self.body == "executable" and self.impl == "lean")

    @property
    def effective_oracle(self) -> str | None:
        """Executable function used as PBT oracle: explicit `@oracle`, else self if executable."""
        if self.oracle is not None:
            return self.oracle
        if self.body == "executable":
            return self.name
        return None


@dataclass
class ProjectManifest:
    """Typed representation of `<project>/verleank.toml`."""

    name: str
    origin: OriginKind
    idiomatic_spec: bool = True
    transpiler: TranspilerMode = "python"
    has_types: bool = False
    targets: list[TargetSpec] = field(default_factory=list)
    specs: list[str] = field(default_factory=list)
    oracles: dict[str, str] = field(default_factory=dict)  # oracle_fn -> target_name
    lean_pkg_name: str = ""
    # Rust + Aeneas projects only (`[rust]` section; all defaulted for Python/Lean projects)
    spec_source: SpecSource | None = None
    rust_crate_name: str = ""
    rust_namespace: str = ""
    lock_impl: bool = False
    aeneas_dir: str = ""

    @property
    def is_rust_project(self) -> bool:
        """True when verified implementations are safe Rust translated by Charon + Aeneas."""
        return self.origin == "rust"

    @property
    def effective_spec_source(self) -> SpecSource:
        """Language the ground-truth spec is written in (defaults to the origin; Lean for Rust crates)."""
        if self.spec_source is not None:
            return self.spec_source
        return "lean" if self.origin == "rust" else self.origin

    @property
    def needs_rust_impl(self) -> bool:
        """True when at least one target is implemented in `rust/src/lib.rs`."""
        return any(t.impl == "rust" for t in self.targets)

    @property
    def safe_pkg_name(self) -> str:
        if self.lean_pkg_name:
            return self.lean_pkg_name
        cleaned = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in self.name.lower())
        if not cleaned or cleaned[0].isdigit():
            cleaned = f"p_{cleaned}"
        return cleaned

    @property
    def needs_lean_impl(self) -> bool:
        """True when at least one target requires a hand/agent-written `lean/Impl.lean`."""
        return any(t.impl == "lean" for t in self.targets)

    @property
    def has_python_impl(self) -> bool:
        """True when at least one target directly verifies its transpiled Python body."""
        return any(t.impl == "python" for t in self.targets)

    @property
    def has_lean_spec(self) -> bool:
        """True when at least one target is marked `@lean_spec` (extended in `lean/Spec.lean`)."""
        return any(t.lean_spec for t in self.targets)

    @property
    def needs_spec_equiv(self) -> bool:
        """True when `lean/SpecEquiv.lean` has at least one theorem to prove."""
        return (
            self.origin == "python"
            and self.idiomatic_spec
            and any(t.has_spec_equiv for t in self.targets)
        )

    @property
    def mode_summary(self) -> str:
        """Human-readable summary of spec composition across targets."""
        if self.is_rust_project:
            if self.effective_spec_source == "rust":
                return "rust (rust spec, verify-existing)" if self.lock_impl else "rust (rust spec)"
            return "rust (verify-existing)" if self.lock_impl else "rust (lean spec)"
        if not self.targets:
            return "empty"
        has_oracle = any(t.oracle is not None for t in self.targets)
        if self.has_lean_spec:
            if not self.needs_lean_impl and self.has_python_impl:
                return (
                    "verify-python (lean_spec, with oracle)"
                    if has_oracle
                    else "verify-python (lean_spec)"
                )
            return "hybrid (lean_spec, with oracle)" if has_oracle else "hybrid (lean_spec)"
        if not self.needs_lean_impl and self.has_python_impl:
            return "verify-python (with oracle)" if has_oracle else "verify-python"
        if self.needs_lean_impl and self.has_python_impl:
            return "mixed (with oracle)" if has_oracle else "mixed (python + lean)"
        has_exec = any(t.body == "executable" for t in self.targets)
        has_stub = any(t.body == "stub" for t in self.targets)
        has_prop = any(t.contract == "prop" for t in self.targets)
        if has_exec and not has_stub and not has_prop:
            return "executable"
        if has_stub and not has_exec and not has_oracle and not self.specs:
            return "contract-only"
        if has_oracle:
            return "mixed (with oracle)"
        if (has_exec and has_stub) or (has_prop and bool(self.specs)):
            return "mixed (no oracle)"
        return "contract-only"


@dataclass
class LockState:
    """SHA-256 locks stored in `<project>/.verleank/locks.json`."""

    files: dict[str, str] = field(default_factory=dict)  # relpath -> sha256
    ffi_impl_sha256: str | None = None
    ffi_artifacts: dict[str, str] = field(default_factory=dict)  # relpath -> sha256
    # Rust + Aeneas: Lean declaration name -> sha256 of the exact block Aeneas emitted for
    # every item originating from locked `rust/src/types.rs` / `rust/src/spec.rs`.
    rust_locked_decls: dict[str, str] = field(default_factory=dict)

    def to_json(self) -> str:
        payload: dict[str, Any] = {"files": dict(sorted(self.files.items()))}
        if self.ffi_impl_sha256 is not None:
            payload["ffi_impl_sha256"] = self.ffi_impl_sha256
        if self.ffi_artifacts:
            payload["ffi_artifacts"] = dict(sorted(self.ffi_artifacts.items()))
        if self.rust_locked_decls:
            payload["rust_locked_decls"] = dict(sorted(self.rust_locked_decls.items()))
        return json.dumps(payload, indent=2) + "\n"

    @classmethod
    def from_json(cls, raw: str) -> LockState:
        data = json.loads(raw)
        files = {str(k): str(v) for k, v in data.get("files", {}).items()}
        ffi_hash = data.get("ffi_impl_sha256")
        ffi_arts = {str(k): str(v) for k, v in data.get("ffi_artifacts", {}).items()}
        rust_decls = {str(k): str(v) for k, v in data.get("rust_locked_decls", {}).items()}
        return cls(
            files=files,
            ffi_impl_sha256=str(ffi_hash) if ffi_hash is not None else None,
            ffi_artifacts=ffi_arts,
            rust_locked_decls=rust_decls,
        )


def _toml_str(s: str) -> str:
    escaped = s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    return f'"{escaped}"'


def _toml_bool(b: bool) -> str:
    return "true" if b else "false"


def _toml_str_list(items: list[str]) -> str:
    return "[" + ", ".join(_toml_str(x) for x in items) + "]"


def _toml_pair_list(pairs: list[tuple[str, str]]) -> str:
    return "[" + ", ".join(f"[{_toml_str(a)}, {_toml_str(b)}]" for a, b in pairs) + "]"


def dump_manifest(manifest: ProjectManifest) -> str:
    """Render `ProjectManifest` deterministically as clean TOML."""
    lines: list[str] = [
        "# verleank project manifest — updated by `verleank sync`",
        "[project]",
        f"name = {_toml_str(manifest.name)}",
        f"origin = {_toml_str(manifest.origin)}",
        f"idiomatic_spec = {_toml_bool(manifest.idiomatic_spec)}",
        f"transpiler = {_toml_str(manifest.transpiler)}",
        f"has_types = {_toml_bool(manifest.has_types)}",
        f"lean_pkg_name = {_toml_str(manifest.safe_pkg_name)}",
        f"specs = {_toml_str_list(manifest.specs)}",
    ]
    if manifest.oracles:
        oracle_pairs = ", ".join(
            f"{k} = {_toml_str(v)}" for k, v in sorted(manifest.oracles.items())
        )
        lines.append(f"oracles = {{ {oracle_pairs} }}")
    else:
        lines.append("oracles = {}")

    if manifest.is_rust_project:
        lines.extend(
            [
                "",
                "[rust]",
                f"spec_source = {_toml_str(manifest.effective_spec_source)}",
                f"crate_name = {_toml_str(manifest.rust_crate_name)}",
                f"namespace = {_toml_str(manifest.rust_namespace)}",
                f"lock_impl = {_toml_bool(manifest.lock_impl)}",
                f"aeneas_dir = {_toml_str(manifest.aeneas_dir)}",
            ]
        )

    for t in manifest.targets:
        lines.append("")
        lines.append("[[targets]]")
        lines.append(f"name = {_toml_str(t.name)}")
        lines.append(f"body = {_toml_str(t.body)}")
        lines.append(f"contract = {_toml_str(t.contract)}")
        if t.contract_reason:
            lines.append(f"contract_reason = {_toml_str(t.contract_reason)}")
        lines.append(f"params = {_toml_pair_list(t.params)}")
        lines.append(f"ret_type = {_toml_str(t.ret_type)}")
        lines.append(f"lean_params = {_toml_pair_list(t.lean_params)}")
        lines.append(f"lean_ret_type = {_toml_str(t.lean_ret_type)}")
        lines.append(f"impl = {_toml_str(t.impl)}")
        lines.append(f"lean_spec = {_toml_bool(t.lean_spec)}")
        if t.oracle is not None:
            lines.append(f"oracle = {_toml_str(t.oracle)}")
        lines.append(f"pbt_relation = {_toml_str(t.pbt_relation)}")
        lines.append(f"ffi = {_toml_bool(t.ffi)}")
        lines.append(f"has_pre = {_toml_bool(t.has_pre)}")
        lines.append(f"pre_decidable = {_toml_bool(t.pre_decidable)}")
        lines.append(f"has_post = {_toml_bool(t.has_post)}")

    return "\n".join(lines) + "\n"


def manifest_path(project_dir: Path) -> Path:
    """Return `<project>/verleank.toml`."""
    return project_dir / _MANIFEST_NAME


def save_manifest(project_dir: Path, manifest: ProjectManifest) -> Path:
    path = project_dir / _MANIFEST_NAME
    path.write_text(dump_manifest(manifest), encoding="utf-8")
    return path


def load_manifest(project_dir: Path) -> ProjectManifest:
    path = manifest_path(project_dir)
    if not path.exists():
        raise FileNotFoundError(
            f"Not a verleank project (missing {path}). Run `verleank init <dir>` first."
        )
    raw = tomllib.loads(path.read_text(encoding="utf-8"))
    proj = raw.get("project", {})
    origin_raw = str(proj.get("origin", "python"))
    origin: OriginKind = (
        "lean" if origin_raw == "lean" else ("rust" if origin_raw == "rust" else "python")
    )
    rust_raw = raw.get("rust", {})
    rust_cfg: dict[str, Any] = rust_raw if isinstance(rust_raw, dict) else {}
    spec_source: SpecSource | None = None
    if origin == "rust":
        spec_source = "rust" if str(rust_cfg.get("spec_source", "lean")) == "rust" else "lean"
    transpiler_raw = str(proj.get("transpiler", "python"))
    transpiler_mode: TranspilerMode = "native" if transpiler_raw == "native" else "python"
    idiomatic_default = origin == "python"
    oracles_raw = proj.get("oracles", {})
    oracles = {str(k): str(v) for k, v in oracles_raw.items()} if isinstance(oracles_raw, dict) else {}

    targets: list[TargetSpec] = []
    for entry in raw.get("targets", []):
        body_raw = str(entry.get("body", "stub"))
        body: BodyKind = "executable" if body_raw == "executable" else "stub"
        contract_raw = str(entry.get("contract", "none"))
        contract: ContractKind = (
            "prop" if contract_raw == "prop" else ("bool" if contract_raw == "bool" else "none")
        )
        rel_raw = str(entry.get("pbt_relation", "exact"))
        pbt_rel: PBTRelationKind = (
            "contract_and_status" if rel_raw == "contract_and_status" else "exact"
        )
        params = [(str(p[0]), str(p[1])) for p in entry.get("params", [])]
        lean_params = [(str(p[0]), str(p[1])) for p in entry.get("lean_params", [])]
        impl_raw = str(entry.get("impl", "lean"))
        impl: ImplSource = (
            "python" if impl_raw == "python" else ("rust" if impl_raw == "rust" else "lean")
        )
        oracle_val = entry.get("oracle")
        targets.append(
            TargetSpec(
                name=str(entry["name"]),
                body=body,
                contract=contract,
                contract_reason=str(entry.get("contract_reason", "")),
                params=params,
                ret_type=str(entry.get("ret_type", "int")),
                lean_params=lean_params,
                lean_ret_type=str(entry.get("lean_ret_type", "Int")),
                impl=impl,
                lean_spec=bool(entry.get("lean_spec", False)),
                oracle=str(oracle_val) if oracle_val else None,
                pbt_relation=pbt_rel,
                ffi=bool(entry.get("ffi", True)),
                has_pre=bool(entry.get("has_pre", False)),
                pre_decidable=bool(entry.get("pre_decidable", True)),
                has_post=bool(entry.get("has_post", False)),
            )
        )

    return ProjectManifest(
        name=str(proj.get("name", project_dir.name)),
        origin=origin,
        idiomatic_spec=bool(proj.get("idiomatic_spec", idiomatic_default)),
        transpiler=transpiler_mode,
        has_types=bool(proj.get("has_types", False)),
        targets=targets,
        specs=[str(s) for s in proj.get("specs", [])],
        oracles=oracles,
        lean_pkg_name=str(proj.get("lean_pkg_name", "")),
        spec_source=spec_source,
        rust_crate_name=str(rust_cfg.get("crate_name", "")),
        rust_namespace=str(rust_cfg.get("namespace", "")),
        lock_impl=bool(rust_cfg.get("lock_impl", False)),
        aeneas_dir=str(rust_cfg.get("aeneas_dir", "")),
    )


def locks_path(project_dir: Path) -> Path:
    return project_dir / ".verleank" / "locks.json"


def save_locks(project_dir: Path, locks: LockState) -> Path:
    lp = locks_path(project_dir)
    lp.parent.mkdir(parents=True, exist_ok=True)
    lp.write_text(locks.to_json(), encoding="utf-8")
    return lp


def load_locks(project_dir: Path) -> LockState:
    lp = locks_path(project_dir)
    if not lp.exists():
        raise FileNotFoundError(
            f"Missing lockfile {lp}. Run `verleank sync` before auditing."
        )
    return LockState.from_json(lp.read_text(encoding="utf-8"))


def ffi_source_hash(manifest: ProjectManifest, lean_dir: Path) -> str:
    """Compute deterministic SHA-256 of the Lean source(s) backing FFI exports."""
    ffi_targets = [t for t in manifest.targets if t.ffi]
    uses_lean_impl = any(t.impl == "lean" for t in ffi_targets)
    uses_py_impl = any(t.impl == "python" for t in ffi_targets)
    if uses_lean_impl and not uses_py_impl:
        return sha256_file(lean_dir / "Impl.lean")
    if uses_py_impl and not uses_lean_impl:
        return sha256_file(lean_dir / "GeneratedSpec.lean")
    if uses_lean_impl and uses_py_impl:
        return sha256_text(
            f"impl:{sha256_file(lean_dir / 'Impl.lean')}\n"
            f"spec:{sha256_file(lean_dir / 'GeneratedSpec.lean')}\n"
        )
    if manifest.needs_lean_impl and (lean_dir / "Impl.lean").exists():
        return sha256_file(lean_dir / "Impl.lean")
    return sha256_file(lean_dir / "GeneratedSpec.lean")


def verify_ffi_artifact_locks(project_dir: Path, locks: LockState) -> list[str]:
    """Return list of FFI artifact mismatch/missing error strings (empty iff all match)."""
    errors: list[str] = []
    for rel, expected in sorted(locks.ffi_artifacts.items()):
        p = project_dir / rel
        if not p.exists():
            errors.append(f"FFI artifact missing: {rel}")
            continue
        actual = sha256_file(p)
        if actual != expected:
            errors.append(
                f"FFI artifact modified: {rel} "
                f"(expected {expected[:12]}..., got {actual[:12]}...)"
            )
    return errors


def spec_fingerprint(project_dir: Path, locks: LockState) -> str:
    """SHA-256 over the *current* contents of every locked file plus the locked Rust declarations.

    `locks.json` lives in the project and is writable by the agent, so lock verification alone only
    proves self-consistency. A human records this fingerprint once after reviewing the spec and
    passes it to `verleank audit --expect-fingerprint`; swapping the spec (and re-locking) changes it.
    """
    h = hashlib.sha256()
    h.update(b"verleank-spec-fingerprint-v1\0")
    for rel in sorted(locks.files):
        p = project_dir / rel
        digest = sha256_file(p) if p.exists() else "missing"
        h.update(f"file\0{rel}\0{digest}\0".encode())
    for name, digest in sorted(locks.rust_locked_decls.items()):
        h.update(f"rust\0{name}\0{digest}\0".encode())
    return h.hexdigest()


def verify_locks(project_dir: Path, locks: LockState) -> list[str]:
    """Return list of lock mismatch/missing error strings (empty iff all locks match)."""
    errors: list[str] = []
    for rel, expected in sorted(locks.files.items()):
        p = project_dir / rel
        if not p.exists():
            errors.append(f"Locked file missing: {rel}")
            continue
        actual = sha256_file(p)
        if actual != expected:
            errors.append(
                f"Locked file modified: {rel} "
                f"(expected {expected[:12]}..., got {actual[:12]}...)"
            )
    return errors
