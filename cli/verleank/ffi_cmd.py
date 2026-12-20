"""FFI shared-library builder and benchmarker (`verleank ffi`)."""

from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
import time
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

from pyspec.ast_lower import lower_data_decls
from pyspec.ffi_gen import (
    BuiltFFILibrary,
    FFIAdtSpec,
    FFIBuildError,
    FFICtorSpec,
    FFIFuncSpec,
    FFIModuleSpec,
    FFIType,
    build_shared_library,
    ffi_adts_from_py_data,
    is_supported_ffi_type,
)
from verleank.manifest import (
    LockState,
    ProjectManifest,
    TargetSpec,
    ffi_source_hash,
    load_locks,
    load_manifest,
    save_locks,
    sha256_file,
)
from verleank.pbt_runner import PBTSuiteOutcome, run_python_pbt
from verleank.scaffold import (
    AUTOGEN_LEAN_HEADER,
    AUTOGEN_PY_HEADER,
    PLACEHOLDER_MARKER,
    _render_lean_sandbox,
    _render_python_sandbox,
    _write_if_missing_or_marker,
    has_scaffold_marker,
)
from verleank.scanner import scan_banned_constructs

_LEAN_ADT_INSPECTOR_PREFIX = "VERLEANK_ADT_JSON:"
_LEAN_ADT_INSPECTOR_SOURCE = """import Spec
import Lean

open Lean Meta in
private def cleanTypeStr (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => o.set `pp.unicode.fun true |>.set `pp.mvars false) do
    ppExpr e
  let parts := (fmt.pretty.splitOn "\\n").map (fun s => s.trimAscii.toString)
  pure (" ".intercalate (parts.filter (fun s => !s.isEmpty)))

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `Spec | throwError "Spec module not found"
  let constNames := env.header.moduleData[modIdx.toNat]!.constNames
  let mut items : Array Json := #[]
  for n in constNames do
    if n.isInternal || n.isInternalDetail || isPrivateName n then
      continue
    let shortName? : Option String :=
      match n with
      | .str (.str .anonymous "Spec") s => some s
      | .str .anonymous s => some s
      | _ => none
    let some shortName := shortName? | continue
    if shortName.startsWith "_" then
      continue
    let some (.inductInfo val) := env.find? n | continue
    let isProp ← forallTelescope val.type fun _ retTy => pure retTy.isProp
    if isProp || val.numParams != 0 || val.numIndices != 0 then
      continue
    let isStruct := isStructure env n
    let mut ctorsJson : Array Json := #[]
    for ctorName in val.ctors do
      let some cinfo := env.find? ctorName | continue
      let ctorShort := match ctorName with
        | .str _ s => s
        | _ => ctorName.toString
      let fieldsJson ← forallTelescope cinfo.type fun fvars _ => do
        let mut fs : Array Json := #[]
        let mut idx : Nat := 0
        for fv in fvars do
          let ldecl ← fv.fvarId!.getDecl
          if ldecl.binderInfo.isExplicit then
            let rawName := ldecl.userName.toString
            let fname := if rawName.isEmpty || rawName == "_" then s!"f{idx}" else rawName
            let tyStr ← cleanTypeStr ldecl.type
            fs := fs.push (Json.arr #[Json.str fname, Json.str tyStr])
            idx := idx + 1
        pure (Json.arr fs)
      ctorsJson := ctorsJson.push (Json.mkObj [
        ("name", Json.str ctorShort),
        ("fields", fieldsJson)
      ])
    items := items.push (Json.mkObj [
      ("name", Json.str shortName),
      ("lean_name", Json.str n.toString),
      ("is_sum", Json.bool (!isStruct)),
      ("constructors", Json.arr ctorsJson)
    ])
  IO.println ("VERLEANK_ADT_JSON:" ++ (Json.arr items).compress)
"""


@dataclass
class BenchEntry:
    """Single target speedup benchmark measurement (`native .so` vs Python reference)."""

    target: str
    native_ms: float
    python_ms: float
    speedup: float


@dataclass
class FFIBuildReport:
    """Result returned by `build_project_ffi`."""

    built: BuiltFFILibrary
    pbt_outcome: PBTSuiteOutcome | None = None
    benchmarks: list[BenchEntry] = field(default_factory=list)


def _discover_lean_adts(lean_dir: Path, *, timeout_s: float = 120.0) -> tuple[FFIAdtSpec, ...]:
    """Inspect non-`Prop` monomorphic structures/inductives declared in `lean/Spec.lean`."""
    lake_bin = shutil.which("lake")
    if lake_bin is None or not (lean_dir / "Spec.lean").exists():
        return ()
    inspector_path = lean_dir / "_verleankInspectAdts.lean"
    inspector_path.write_text(_LEAN_ADT_INSPECTOR_SOURCE, encoding="utf-8")
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", str(inspector_path)],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    finally:
        inspector_path.unlink(missing_ok=True)
    if proc.returncode != 0:
        return ()
    payload_line = next(
        (
            ln[len(_LEAN_ADT_INSPECTOR_PREFIX) :].strip()
            for ln in proc.stdout.splitlines()
            if ln.startswith(_LEAN_ADT_INSPECTOR_PREFIX)
        ),
        None,
    )
    if payload_line is None:
        return ()
    raw_items = json.loads(payload_line)
    out: list[FFIAdtSpec] = []
    for item in raw_items:
        ctors = tuple(
            FFICtorSpec(
                name=str(c["name"]),
                fields=tuple((str(pair[0]), str(pair[1])) for pair in c.get("fields", [])),
            )
            for c in item.get("constructors", [])
        )
        if not ctors:
            continue
        out.append(
            FFIAdtSpec(
                name=str(item["name"]),
                is_sum=bool(item["is_sum"]),
                constructors=ctors,
                lean_name=str(item.get("lean_name", item["name"])),
            )
        )
    return tuple(out)


def _discover_project_adts(
    proj_dir: Path,
    manifest: ProjectManifest,
    ffi_targets: Sequence[TargetSpec],
) -> tuple[FFIAdtSpec, ...]:
    """Collect user ADT schemas from `spec/spec.py` (Python-origin) or `lean/Spec.lean` (Lean-origin)."""
    if manifest.origin == "python":
        spec_py = proj_dir / "spec" / "spec.py"
        if not spec_py.exists():
            return ()
        data_decls = lower_data_decls(spec_py.read_text(encoding="utf-8"))
        if not data_decls:
            return ()
        ns = "GeneratedTypes" if manifest.has_types else "GeneratedSpec"
        return ffi_adts_from_py_data(data_decls, lean_namespace=ns)

    # Lean-origin: inspect `Spec.lean` ADTs only if any FFI target uses a non-builtin type.
    needs_lean_adts = False
    for t in ffi_targets:
        for (_, p_py), (_, p_lean) in zip(t.params, t.lean_params):
            if not (is_supported_ffi_type(p_py) or is_supported_ffi_type(p_lean)):
                needs_lean_adts = True
                break
        if not (is_supported_ffi_type(t.ret_type) or is_supported_ffi_type(t.lean_ret_type)):
            needs_lean_adts = True
    if not needs_lean_adts:
        return ()
    return _discover_lean_adts(proj_dir / "lean")


def _to_ffi_type(py_ty: str, lean_ty: str, adts: Sequence[FFIAdtSpec]) -> FFIType:
    for candidate in (py_ty.strip(), lean_ty.strip()):
        if candidate and is_supported_ffi_type(candidate, adts):
            return candidate
    adt_names = [a.name for a in adts]
    adt_hint = f" + project ADTs {adt_names}" if adt_names else ""
    raise FFIBuildError(
        f"Type `{py_ty}` / `{lean_ty}` is not supported by automatic C FFI marshaling "
        f"(supported: primitives `int`/`nat`/`bool`/`str`/`None`, `list[T]`, `Optional[T]`, "
        f"`tuple[...]`, `Graph`{adt_hint}). "
        "Set `ffi = false` on this target in `verleank.toml` or write a custom export adapter."
    )


def _target_to_ffi_func(
    t: TargetSpec,
    manifest: ProjectManifest,
    adts: Sequence[FFIAdtSpec],
    *,
    verified: bool,
) -> FFIFuncSpec:
    params: list[tuple[str, FFIType]] = []
    for (p_name, p_py), (_, p_lean) in zip(t.params, t.lean_params):
        params.append((p_name, _to_ffi_type(p_py, p_lean, adts)))
    ret_ffi = _to_ffi_type(t.ret_type, t.lean_ret_type, adts)

    py_origin = manifest.origin == "python"
    pre_mod = "GeneratedSpec" if py_origin else "Spec"
    thm_spec_mod = "Spec" if (not py_origin or manifest.idiomatic_spec) else "GeneratedSpec"

    pre_check_fn = ""
    pre_assumption_fn = ""
    if t.has_pre:
        if t.pre_decidable:
            pre_check_fn = f"{pre_mod}.{t.name}_pre"
        else:
            pre_assumption_fn = f"{thm_spec_mod}.{t.name}_pre"

    sound_spec_kind: Literal["none", "post", "eq_spec"] = "none"
    sound_spec_fn = ""
    sound_proof_thm = ""
    sound_pre_bridge = ""
    sound_pre_bridge_kind: Literal["none", "iff", "imp"] = "none"
    if verified:
        sound_proof_thm = f"{t.name}_correct"
        if t.uses_spec_post:
            sound_spec_kind = "post"
            sound_spec_fn = f"{thm_spec_mod}.{t.name}_post"
        else:
            sound_spec_kind = "eq_spec"
            sound_spec_fn = f"{thm_spec_mod}.{t.name}_spec"
        if py_origin and manifest.idiomatic_spec and t.has_pre and t.pre_decidable:
            if t.lean_spec:
                sound_pre_bridge = f"SpecEquiv.{t.name}_pre_refines"
                sound_pre_bridge_kind = "imp"
            else:
                sound_pre_bridge = f"SpecEquiv.{t.name}_pre_equiv"
                sound_pre_bridge_kind = "iff"

    return FFIFuncSpec(
        py_name=t.name,
        lean_fn=f"GeneratedSpec.{t.name}_spec" if t.impl == "python" else f"Impl.{t.name}",
        params=tuple(params),
        ret_type=ret_ffi,
        pre_check_fn=pre_check_fn,
        pre_assumption_fn=pre_assumption_fn,
        sound_spec_kind=sound_spec_kind,
        sound_spec_fn=sound_spec_fn,
        sound_proof_thm=sound_proof_thm,
        sound_pre_bridge=sound_pre_bridge,
        sound_pre_bridge_kind=sound_pre_bridge_kind,
    )


def _sample_bench_args(t: TargetSpec) -> list[Any] | None:
    """Construct representative non-trivial inputs for quick `--bench` timing."""
    args: list[Any] = []
    for _, ty in t.params:
        t_clean = ty.strip()
        if t_clean in ("int", "Int", "nat", "Nat"):
            args.append(10_000)
        elif t_clean in ("bool", "Bool"):
            args.append(True)
        elif t_clean in ("str", "String"):
            args.append("verleank_benchmark_string")
        elif t_clean in ("list[int]", "Array Int", "Array (Int)", "list[nat]", "Array Nat", "Array (Nat)"):
            args.append([(i * 17 - 400) for i in range(400)])
        else:
            return None
    return args


def _run_ffi_benchmarks(
    project_dir: Path,
    built: BuiltFFILibrary,
    targets: list[TargetSpec],
) -> list[BenchEntry]:
    spec_py = project_dir / "spec" / "spec.py"
    if not spec_py.exists():
        return []
    spec_load = importlib.util.spec_from_file_location("_verleank_bench_spec", spec_py)
    if spec_load is None or spec_load.loader is None:
        return []
    spec_mod = importlib.util.module_from_spec(spec_load)
    sys.modules["_verleank_bench_spec"] = spec_mod
    spec_load.loader.exec_module(spec_mod)

    native_mod = built.load_module()
    if hasattr(native_mod, "use_types"):
        native_mod.use_types(spec_mod)
    results: list[BenchEntry] = []
    iters = 40
    for t in targets:
        ora = t.effective_oracle
        if ora is None or not hasattr(spec_mod, ora) or not hasattr(native_mod, t.name):
            continue
        args = _sample_bench_args(t)
        if args is None:
            continue
        py_fn = getattr(spec_mod, ora)
        nat_fn = getattr(native_mod, t.name)
        try:
            py_fn(*args)
            nat_fn(*args)
        except Exception:  # noqa: BLE001
            continue

        t0 = time.perf_counter()
        for _ in range(iters):
            py_fn(*args)
        py_ms = (time.perf_counter() - t0) * 1000.0 / iters

        t1 = time.perf_counter()
        for _ in range(iters):
            nat_fn(*args)
        nat_ms = (time.perf_counter() - t1) * 1000.0 / iters

        speedup = py_ms / max(nat_ms, 1e-9)
        results.append(BenchEntry(target=t.name, native_ms=nat_ms, python_ms=py_ms, speedup=speedup))
    return results


def project_ffi_module_spec(
    proj_dir: Path, manifest: ProjectManifest, *, verified: bool
) -> FFIModuleSpec:
    """Deterministically derive the FFI module spec from `verleank.toml` + the project's Lean sources.

    Shared by `verleank ffi` (build) and `verleank audit` (byte-for-byte re-derivation of `dist/`).
    """
    ffi_targets = [t for t in manifest.targets if t.ffi]
    uses_lean_impl_ffi = any(t.impl == "lean" for t in ffi_targets)
    uses_py_impl_ffi = any(t.impl == "python" for t in ffi_targets)
    adts = _discover_project_adts(proj_dir, manifest, ffi_targets)
    ffi_funcs = tuple(_target_to_ffi_func(t, manifest, adts, verified=verified) for t in ffi_targets)

    lean_imports: list[str] = []

    def _add_imp(mod: str) -> None:
        if mod not in lean_imports:
            lean_imports.append(mod)

    if manifest.origin == "python" and manifest.has_types:
        _add_imp("GeneratedTypes")
    if uses_lean_impl_ffi:
        _add_imp("Impl")
    if uses_py_impl_ffi:
        _add_imp("GeneratedSpec")
    if manifest.origin == "lean" and adts:
        _add_imp("Spec")
    for fn in ffi_funcs:
        for qual in (fn.pre_check_fn, fn.pre_assumption_fn, fn.sound_spec_fn, fn.sound_pre_bridge):
            if qual and "." in qual:
                _add_imp(qual.split(".", 1)[0])
    if verified:
        _add_imp("Proof")

    mod_spec = FFIModuleSpec(
        module_name=manifest.safe_pkg_name,
        lean_module="FFIExports",
        lean_imports=tuple(lean_imports),
        funcs=ffi_funcs,
        adts=adts,
    )
    return mod_spec


def build_project_ffi(
    project_dir: Path,
    *,
    allow_unverified: bool = False,
    run_pbt: bool = True,
    bench: bool = False,
) -> FFIBuildReport:
    """Compile verified `lean/Impl.lean` to `dist/_<pkg>_capi.so` + typed Python wrapper."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)
    lean_dir = proj_dir / "lean"

    if manifest.is_rust_project:
        raise FFIBuildError(
            "`verleank ffi` does not apply to Rust + Aeneas projects: the verified artifact is the "
            "safe Rust crate in `rust/` itself (consume it with cargo; no Lean FFI is generated)."
        )

    ffi_targets = [t for t in manifest.targets if t.ffi]
    if not ffi_targets:
        raise FFIBuildError("No targets have `ffi = true` in `verleank.toml`.")

    uses_lean_impl_ffi = any(t.impl == "lean" for t in ffi_targets)
    uses_py_impl_ffi = any(t.impl == "python" for t in ffi_targets)
    need_impl_file = manifest.needs_lean_impl or uses_lean_impl_ffi

    if need_impl_file:
        impl_path = lean_dir / "Impl.lean"
        if not impl_path.exists():
            raise FFIBuildError(f"Missing {impl_path}. Implement `lean/Impl.lean` first.")
        impl_src = impl_path.read_text(encoding="utf-8")
        if has_scaffold_marker(impl_src, PLACEHOLDER_MARKER):
            raise FFIBuildError(
                f"{impl_path} is still a placeholder. Complete the Lean implementation before running `verleank ffi`."
            )
    else:
        impl_src = ""

    if not allow_unverified:
        if need_impl_file:
            violations = scan_banned_constructs(impl_src, "lean/Impl.lean")
            if violations:
                details = "; ".join(f"L{v.line}:{v.rule}" for v in violations)
                raise FFIBuildError(
                    f"Refusing to build FFI from unverified `Impl.lean` ({details}). "
                    "Fix violations or pass `--allow-unverified`."
                )
        proof_path = lean_dir / "Proof.lean"
        if not proof_path.exists() or has_scaffold_marker(
            proof_path.read_text(encoding="utf-8"), PLACEHOLDER_MARKER
        ):
            raise FFIBuildError(
                "Refusing to build FFI before `lean/Proof.lean` is completed "
                "(pass `--allow-unverified` to bypass for early testing)."
            )
        lake_bin = shutil.which("lake")
        if lake_bin is None:
            raise FFIBuildError("`lake` executable not found on PATH.")
        build_mods: list[str] = []
        if need_impl_file:
            build_mods.append("Impl")
        if uses_py_impl_ffi or manifest.has_python_impl:
            build_mods.append("GeneratedSpec")
        build_mods.append("Proof")
        proc = subprocess.run(
            [lake_bin, "build", *build_mods],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if proc.returncode != 0:
            raise FFIBuildError(
                f"`lake build {' '.join(build_mods)}` failed before FFI export:\n{proc.stdout}\n{proc.stderr}"
            )

    verified = not allow_unverified
    mod_spec = project_ffi_module_spec(proj_dir, manifest, verified=verified)

    out_dir = proj_dir / "dist"
    built = build_shared_library(
        mod_spec,
        out_dir,
        lean_project_dir=lean_dir,
        emit_lean_exports=True,
        build_lean=True,
    )

    # Record verified implementation source hash and built FFI artifact hashes in locks.json
    # so `verleank audit` detects both stale and tampered FFI binaries/wrappers/exports.
    try:
        locks = load_locks(proj_dir)
    except FileNotFoundError:
        locks = LockState()
    locks.ffi_impl_sha256 = ffi_source_hash(manifest, lean_dir)
    artifact_paths: list[Path] = [built.so_path, built.wrapper_path, built.c_shim_path]
    if built.lean_export_path is not None and built.lean_export_path.exists():
        artifact_paths.append(built.lean_export_path)
    locks.ffi_artifacts = {
        p.resolve().relative_to(proj_dir).as_posix(): sha256_file(p)
        for p in artifact_paths
    }
    save_locks(proj_dir, locks)

    pbt_outcome: PBTSuiteOutcome | None = None
    if run_pbt and manifest.origin == "python":
        pbt_outcome = run_python_pbt(proj_dir, ffi_only=True)

    benchmarks = _run_ffi_benchmarks(proj_dir, built, ffi_targets) if bench else []
    # Refresh autogenerated playgrounds so `Sandbox.lean` imports `Impl` (when present) and `sandbox.py` sees `dist/`
    _write_if_missing_or_marker(
        lean_dir / "Sandbox.lean",
        _render_lean_sandbox(manifest, impl_ready=manifest.needs_lean_impl),
        AUTOGEN_LEAN_HEADER,
    )
    _write_if_missing_or_marker(
        proj_dir / "sandbox.py",
        _render_python_sandbox(manifest),
        AUTOGEN_PY_HEADER,
    )

    return FFIBuildReport(built=built, pbt_outcome=pbt_outcome, benchmarks=benchmarks)
