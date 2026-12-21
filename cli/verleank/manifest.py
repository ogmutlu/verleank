"""Project manifest (`verleank.toml`) and SHA-256 lockfile (`.verleank/locks.json`)."""

from __future__ import annotations

import hashlib
import json
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

SpecLang = Literal["python", "lean", "rust"]
ImplLang = Literal["lean", "rust", "python"]
SpecMode = Literal["idiomatic", "extend", "direct"]
# Aliases kept for clear readability across modules
SpecSource = SpecLang
ImplSource = ImplLang
BodyKind = Literal["stub", "executable"]
ContractKind = Literal["bool", "prop", "none"]
PBTRelationKind = Literal["exact", "contract_and_status"]
TranspilerMode = Literal["python", "native"]

_MANIFEST_NAME = "verleank.toml"


def default_spec_mode(spec_lang: SpecLang) -> SpecMode | None:
    """Return the default `--spec-mode` for a specification language."""
    if spec_lang == "lean":
        return None
    if spec_lang == "python":
        return "idiomatic"
    return "direct"


def validate_project_config(
    spec_lang: SpecLang,
    impl_lang: ImplLang,
    spec_mode: SpecMode | None,
) -> SpecMode | None:
    """Validate `(--spec, --impl, --spec-mode)` and return the resolved `SpecMode` (or `None`)."""
    if spec_lang == "rust" and impl_lang != "rust":
        raise ValueError("`--spec rust` requires `--impl rust`.")
    if spec_lang == "lean":
        if spec_mode is not None:
            raise ValueError(
                "`--spec-mode` does not apply when `--spec lean` "
                "(`lean/Spec.lean` is already the locked direct specification)."
            )
        return None
    return spec_mode if spec_mode is not None else default_spec_mode(spec_lang)


def sha256_text(text: str) -> str:
    """Return hex SHA-256 digest of UTF-8 text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    """Return hex SHA-256 digest of a file's raw bytes."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


@dataclass
class PropSpec:
    """Standalone `Spec.<name>_prop (args...) : Prop` theorem obligation in locked `lean/Spec.lean`."""

    name: str
    lean_params: list[tuple[str, str]] = field(default_factory=list)


@dataclass
class TargetSpec:
    """Single verified entrypoint declared via `@target` (Python), `spec.rs` (Rust), or `Spec.lean` (Lean)."""

    name: str
    body: BodyKind
    contract: ContractKind
    contract_reason: str = ""
    params: list[tuple[str, str]] = field(default_factory=list)
    ret_type: str = "int"
    lean_params: list[tuple[str, str]] = field(default_factory=list)
    lean_ret_type: str = "Int"
    # For `--spec python --impl rust`: mathematical Lean types of `GeneratedSpec.<t>_*`.
    spec_lean_params: list[tuple[str, str]] = field(default_factory=list)
    spec_lean_ret_type: str = ""
    impl: ImplLang = "lean"
    oracle: str | None = None
    pbt_relation: PBTRelationKind = "exact"
    ffi: bool = True
    has_pre: bool = False
    pre_decidable: bool = True
    has_post: bool = False
    has_time_bound: bool = False
    # For `--spec-mode extend`: tracks extra Lean-only targets & whether primary spec.py/spec.rs had clauses.
    lean_only: bool = False
    has_source_pre: bool | None = None
    has_source_post: bool | None = None
    has_source_time_bound: bool | None = None
    prop_tip: str = ""

    @property
    def source_has_pre(self) -> bool:
        """True if the primary `spec/spec.py` or `rust/src/spec.rs` declared `<t>_pre`."""
        if self.lean_only:
            return False
        return self.has_pre if self.has_source_pre is None else self.has_source_pre

    @property
    def source_has_post(self) -> bool:
        """True if the primary `spec/spec.py` or `rust/src/spec.rs` declared `<t>_post`."""
        if self.lean_only:
            return False
        return self.has_post if self.has_source_post is None else self.has_source_post

    @property
    def source_has_time_bound(self) -> bool:
        """True if the primary `spec/spec.py` declared `<t>_time_bound`."""
        if self.lean_only:
            return False
        return self.has_time_bound if self.has_source_time_bound is None else self.has_source_time_bound

    @property
    def uses_spec_post(self) -> bool:
        """True when `Challenge.lean` / `Proof.lean` target `<spec>_post` rather than `<spec>_spec`."""
        return self.has_post or self.lean_only

    def has_spec_equiv_for(self, mode: SpecMode | None) -> bool:
        """True when `SpecEquiv.lean` has at least one equivalence/implication theorem for this target."""
        if self.lean_only or mode not in ("idiomatic", "extend"):
            return False
        if mode == "idiomatic":
            return (
                self.source_has_pre
                or self.source_has_post
                or self.source_has_time_bound
                or self.body == "executable"
            )
        # `extend`: one-way implications for clauses present in the primary spec
        return (
            self.source_has_pre
            or self.source_has_post
            or self.source_has_time_bound
            or (self.body == "executable" and self.impl != "python")
        )

    @property
    def effective_oracle(self) -> str | None:
        """Executable function used as PBT oracle: explicit `@oracle`, else self if executable."""
        if self.lean_only:
            return None
        if self.oracle is not None:
            return self.oracle
        if self.body == "executable":
            return self.name
        return None


@dataclass
class ProjectManifest:
    """Typed representation of `<project>/verleank.toml`."""

    name: str
    spec_lang: SpecLang = "python"
    impl_lang: ImplLang = "lean"
    spec_mode: SpecMode | None = None
    transpiler: TranspilerMode = "python"
    has_types: bool = False
    targets: list[TargetSpec] = field(default_factory=list)
    props: list[PropSpec] = field(default_factory=list)
    specs: list[str] = field(default_factory=list)
    oracles: dict[str, str] = field(default_factory=dict)  # oracle_fn -> target_name
    lean_pkg_name: str = ""
    lock_impl: bool = False
    # Rust + Aeneas projects only (`[rust]` section; all defaulted for non-Rust impls)
    rust_crate_name: str = ""
    rust_namespace: str = ""
    aeneas_dir: str = ""
    # Optional bug-hunting configuration (`[hunt]` section; only serialized when configured)
    hunt_python: str = ""
    hunt_packages: list[str] = field(default_factory=list)
    hunt_timeout_s: float = 1.0
    hunt_max_examples: int = 300
    # Optional benchmarking & optimization goals (`[bench]` section; only serialized when configured)
    bench_timeout_s: float = 1.0
    bench_samples: int = 15
    bench_warmup_ms: float = 50.0
    bench_sample_ms: float = 80.0
    bench_min_speedup: dict[str, float] = field(default_factory=dict)
    bench_native_cpu: bool = False
    bench_lock: bool = False

    def __post_init__(self) -> None:
        if self.spec_lang == "lean":
            self.spec_mode = None
        elif self.spec_mode is None:
            self.spec_mode = default_spec_mode(self.spec_lang)

    @property
    def is_rust_project(self) -> bool:
        """True when verified implementations are safe Rust translated by Charon + Aeneas."""
        return self.impl_lang == "rust"

    @property
    def effective_spec_source(self) -> SpecLang:
        """Language the primary specification is written in (`python`, `lean`, or `rust`)."""
        return self.spec_lang

    @property
    def effective_spec_mode(self) -> SpecMode | None:
        """Resolved `SpecMode` (`None` when `spec_lang == 'lean'`)."""
        if self.spec_lang == "lean":
            return None
        return self.spec_mode if self.spec_mode is not None else default_spec_mode(self.spec_lang)

    @property
    def is_idiomatic(self) -> bool:
        return self.effective_spec_mode == "idiomatic"

    @property
    def is_extend(self) -> bool:
        return self.effective_spec_mode == "extend"

    @property
    def is_direct(self) -> bool:
        return self.effective_spec_mode == "direct"

    @property
    def has_user_locked_spec_lean(self) -> bool:
        """True when `lean/Spec.lean` is user-owned, SHA-256 locked, and directly imported by `Challenge.lean`."""
        return self.spec_lang == "lean" or self.is_extend

    @property
    def uses_spec_lean(self) -> bool:
        """True when the project uses `lean/Spec.lean` (locked or agent-authored idiomatic)."""
        return self.has_user_locked_spec_lean or self.is_idiomatic

    @property
    def uses_python_files(self) -> bool:
        """True when the project has `spec/spec.py` transpiled to `GeneratedSpec.lean`."""
        return self.spec_lang == "python" or self.impl_lang == "python"

    @property
    def needs_rust_impl(self) -> bool:
        """True when at least one target is implemented in `rust/src/lib.rs`."""
        return any(t.impl == "rust" for t in self.targets)

    @property
    def has_time_bounds(self) -> bool:
        """True when at least one target declares a `<target>_time_bound` complexity obligation."""
        return any(t.has_time_bound for t in self.targets)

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
    def needs_spec_equiv(self) -> bool:
        """True when `lean/SpecEquiv.lean` has at least one equivalence/implication theorem to prove."""
        mode = self.effective_spec_mode
        return mode in ("idiomatic", "extend") and any(t.has_spec_equiv_for(mode) for t in self.targets)

    @property
    def mode_summary(self) -> str:
        """Human-readable summary of `(spec -> impl, spec_mode)`."""
        base = f"spec={self.spec_lang}, impl={self.impl_lang}"
        parts: list[str] = []
        mode = self.effective_spec_mode
        if mode is not None:
            parts.append(f"spec_mode={mode}")
        if self.lock_impl:
            parts.append("lock_impl")
        if self.props:
            parts.append(f"{len(self.props)} prop(s)")
        return f"{base} ({', '.join(parts)})" if parts else base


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
        f"spec = {_toml_str(manifest.spec_lang)}",
        f"impl = {_toml_str(manifest.impl_lang)}",
    ]
    if manifest.effective_spec_mode is not None:
        lines.append(f"spec_mode = {_toml_str(manifest.effective_spec_mode)}")
    if manifest.uses_python_files:
        lines.append(f"transpiler = {_toml_str(manifest.transpiler)}")
        lines.append(f"has_types = {_toml_bool(manifest.has_types)}")
    lines.append(f"lean_pkg_name = {_toml_str(manifest.safe_pkg_name)}")
    if manifest.lock_impl:
        lines.append("lock_impl = true")
    lines.append(f"specs = {_toml_str_list(manifest.specs)}")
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
                f"crate_name = {_toml_str(manifest.rust_crate_name)}",
                f"namespace = {_toml_str(manifest.rust_namespace)}",
                f"aeneas_dir = {_toml_str(manifest.aeneas_dir)}",
            ]
        )

    if (
        manifest.hunt_python
        or manifest.hunt_packages
        or manifest.hunt_timeout_s != 1.0
        or manifest.hunt_max_examples != 300
    ):
        lines.extend(["", "[hunt]"])
        if manifest.hunt_python:
            lines.append(f"python = {_toml_str(manifest.hunt_python)}")
        if manifest.hunt_packages:
            lines.append(f"packages = {_toml_str_list(manifest.hunt_packages)}")
        if manifest.hunt_timeout_s != 1.0:
            lines.append(f"timeout_s = {manifest.hunt_timeout_s}")
        if manifest.hunt_max_examples != 300:
            lines.append(f"max_examples = {manifest.hunt_max_examples}")

    if (
        manifest.bench_timeout_s != 1.0
        or manifest.bench_samples != 15
        or manifest.bench_warmup_ms != 50.0
        or manifest.bench_sample_ms != 80.0
        or manifest.bench_min_speedup
        or manifest.bench_native_cpu
        or manifest.bench_lock
    ):
        lines.extend(["", "[bench]"])
        if manifest.bench_timeout_s != 1.0:
            lines.append(f"timeout_s = {manifest.bench_timeout_s}")
        if manifest.bench_samples != 15:
            lines.append(f"samples = {manifest.bench_samples}")
        if manifest.bench_warmup_ms != 50.0:
            lines.append(f"warmup_ms = {manifest.bench_warmup_ms}")
        if manifest.bench_sample_ms != 80.0:
            lines.append(f"sample_ms = {manifest.bench_sample_ms}")
        if manifest.bench_native_cpu:
            lines.append("native_cpu = true")
        if manifest.bench_lock:
            lines.append("lock = true")
        if manifest.bench_min_speedup:
            pairs = ", ".join(
                f"{k} = {v}" for k, v in sorted(manifest.bench_min_speedup.items())
            )
            lines.append(f"min_speedup = {{ {pairs} }}")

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
        if t.spec_lean_params:
            lines.append(f"spec_lean_params = {_toml_pair_list(t.spec_lean_params)}")
        if t.spec_lean_ret_type:
            lines.append(f"spec_lean_ret_type = {_toml_str(t.spec_lean_ret_type)}")
        lines.append(f"impl = {_toml_str(t.impl)}")
        if t.oracle is not None:
            lines.append(f"oracle = {_toml_str(t.oracle)}")
        lines.append(f"pbt_relation = {_toml_str(t.pbt_relation)}")
        lines.append(f"ffi = {_toml_bool(t.ffi)}")
        lines.append(f"has_pre = {_toml_bool(t.has_pre)}")
        lines.append(f"pre_decidable = {_toml_bool(t.pre_decidable)}")
        lines.append(f"has_post = {_toml_bool(t.has_post)}")
        if t.has_time_bound:
            lines.append("has_time_bound = true")
        if t.lean_only:
            lines.append("lean_only = true")
        if t.has_source_pre is not None and t.has_source_pre != t.has_pre:
            lines.append(f"has_source_pre = {_toml_bool(t.has_source_pre)}")
        if t.has_source_post is not None and t.has_source_post != t.has_post:
            lines.append(f"has_source_post = {_toml_bool(t.has_source_post)}")
        if t.has_source_time_bound is not None and t.has_source_time_bound != t.has_time_bound:
            lines.append(f"has_source_time_bound = {_toml_bool(t.has_source_time_bound)}")

    for p in manifest.props:
        lines.append("")
        lines.append("[[props]]")
        lines.append(f"name = {_toml_str(p.name)}")
        lines.append(f"lean_params = {_toml_pair_list(p.lean_params)}")

    return "\n".join(lines) + "\n"


def manifest_path(project_dir: Path) -> Path:
    """Return `<project>/verleank.toml`."""
    return project_dir / _MANIFEST_NAME


def save_manifest(project_dir: Path, manifest: ProjectManifest) -> Path:
    path = project_dir / _MANIFEST_NAME
    path.write_text(dump_manifest(manifest), encoding="utf-8")
    return path


def _parse_spec_lang(raw: str) -> SpecLang:
    if raw == "lean":
        return "lean"
    if raw == "rust":
        return "rust"
    return "python"


def _parse_impl_lang(raw: str) -> ImplLang:
    if raw == "rust":
        return "rust"
    if raw == "python":
        return "python"
    return "lean"


def _parse_spec_mode(raw: str | None, spec_lang: SpecLang) -> SpecMode | None:
    if spec_lang == "lean":
        return None
    if raw == "idiomatic":
        return "idiomatic"
    if raw == "extend":
        return "extend"
    if raw == "direct":
        return "direct"
    return default_spec_mode(spec_lang)


def load_manifest(project_dir: Path) -> ProjectManifest:
    path = manifest_path(project_dir)
    if not path.exists():
        raise FileNotFoundError(
            f"Not a verleank project (missing {path}). Run `verleank init <dir>` first."
        )
    raw = tomllib.loads(path.read_text(encoding="utf-8"))
    proj = raw.get("project", {})
    rust_raw = raw.get("rust", {})
    rust_cfg: dict[str, Any] = rust_raw if isinstance(rust_raw, dict) else {}
    hunt_raw = raw.get("hunt", {})
    hunt_cfg: dict[str, Any] = hunt_raw if isinstance(hunt_raw, dict) else {}
    bench_raw = raw.get("bench", {})
    bench_cfg: dict[str, Any] = bench_raw if isinstance(bench_raw, dict) else {}
    bench_min_raw = bench_cfg.get("min_speedup", {})
    bench_min_speedup = (
        {str(k): float(v) for k, v in bench_min_raw.items()}
        if isinstance(bench_min_raw, dict)
        else {}
    )

    if "spec" in proj or "impl" in proj:
        spec_lang = _parse_spec_lang(str(proj.get("spec", "python")))
        impl_lang = _parse_impl_lang(str(proj.get("impl", "lean")))
        sm_raw = proj.get("spec_mode")
        spec_mode = _parse_spec_mode(str(sm_raw) if sm_raw is not None else None, spec_lang)
        lock_impl = bool(proj.get("lock_impl", rust_cfg.get("lock_impl", False)))
    else:
        # Backward-compatible reader for pre-unification `origin` / `idiomatic_spec` / `[rust].spec_source`
        origin_raw = str(proj.get("origin", "python"))
        if origin_raw == "rust":
            impl_lang = "rust"
            spec_lang = _parse_spec_lang(str(rust_cfg.get("spec_source", "lean")))
        elif origin_raw == "lean":
            impl_lang = "lean"
            spec_lang = "lean"
        else:
            spec_lang = "python"
            raw_targets = raw.get("targets", [])
            all_py_impl = bool(raw_targets) and all(str(e.get("impl", "lean")) == "python" for e in raw_targets)
            impl_lang = "python" if all_py_impl else "lean"
        if spec_lang == "lean":
            spec_mode = None
        else:
            idiomatic_default = spec_lang == "python"
            use_idiom = bool(proj.get("idiomatic_spec", idiomatic_default))
            spec_mode = "idiomatic" if use_idiom else "direct"
        lock_impl = bool(rust_cfg.get("lock_impl", False))

    transpiler_raw = str(proj.get("transpiler", "python"))
    transpiler_mode: TranspilerMode = "native" if transpiler_raw == "native" else "python"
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
        spec_lean_params = [(str(p[0]), str(p[1])) for p in entry.get("spec_lean_params", [])]
        impl_raw = str(entry.get("impl", impl_lang))
        t_impl: ImplLang = _parse_impl_lang(impl_raw)
        oracle_val = entry.get("oracle")
        has_source_pre = entry.get("has_source_pre")
        has_source_post = entry.get("has_source_post")
        has_source_tb = entry.get("has_source_time_bound")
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
                spec_lean_params=spec_lean_params,
                spec_lean_ret_type=str(entry.get("spec_lean_ret_type", "")),
                impl=t_impl,
                oracle=str(oracle_val) if oracle_val else None,
                pbt_relation=pbt_rel,
                ffi=bool(entry.get("ffi", True)),
                has_pre=bool(entry.get("has_pre", False)),
                pre_decidable=bool(entry.get("pre_decidable", True)),
                has_post=bool(entry.get("has_post", False)),
                has_time_bound=bool(entry.get("has_time_bound", False)),
                lean_only=bool(entry.get("lean_only", False)),
                has_source_pre=bool(has_source_pre) if has_source_pre is not None else None,
                has_source_post=bool(has_source_post) if has_source_post is not None else None,
                has_source_time_bound=bool(has_source_tb) if has_source_tb is not None else None,
            )
        )

    props: list[PropSpec] = []
    for pentry in raw.get("props", []):
        props.append(
            PropSpec(
                name=str(pentry["name"]),
                lean_params=[(str(p[0]), str(p[1])) for p in pentry.get("lean_params", [])],
            )
        )

    return ProjectManifest(
        name=str(proj.get("name", project_dir.name)),
        spec_lang=spec_lang,
        impl_lang=impl_lang,
        spec_mode=spec_mode,
        transpiler=transpiler_mode,
        has_types=bool(proj.get("has_types", False)),
        targets=targets,
        props=props,
        specs=[str(s) for s in proj.get("specs", [])],
        oracles=oracles,
        lean_pkg_name=str(proj.get("lean_pkg_name", "")),
        lock_impl=lock_impl,
        rust_crate_name=str(rust_cfg.get("crate_name", "")),
        rust_namespace=str(rust_cfg.get("namespace", "")),
        aeneas_dir=str(rust_cfg.get("aeneas_dir", "")),
        hunt_python=str(hunt_cfg.get("python", "")),
        hunt_packages=[str(p) for p in hunt_cfg.get("packages", [])],
        hunt_timeout_s=float(hunt_cfg.get("timeout_s", 1.0)),
        hunt_max_examples=int(hunt_cfg.get("max_examples", 300)),
        bench_timeout_s=float(bench_cfg.get("timeout_s", 1.0)),
        bench_samples=int(bench_cfg.get("samples", 15)),
        bench_warmup_ms=float(bench_cfg.get("warmup_ms", 50.0)),
        bench_sample_ms=float(bench_cfg.get("sample_ms", 80.0)),
        bench_min_speedup=bench_min_speedup,
        bench_native_cpu=bool(bench_cfg.get("native_cpu", False)),
        bench_lock=bool(bench_cfg.get("lock", False)),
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


def rust_ffi_source_hash(rust_dir: Path) -> str:
    """Compute deterministic SHA-256 of the verified Rust crate sources backing PyO3 FFI."""
    parts: list[str] = []
    cargo_toml = rust_dir / "Cargo.toml"
    if cargo_toml.exists():
        parts.append(f"Cargo.toml:{sha256_file(cargo_toml)}")
    src_dir = rust_dir / "src"
    if src_dir.is_dir():
        for rs in sorted(src_dir.rglob("*.rs")):
            rel = rs.relative_to(rust_dir).as_posix()
            parts.append(f"{rel}:{sha256_file(rs)}")
    return sha256_text("\n".join(parts) + "\n")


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
