"""FFI shared-library builder and benchmarker (`verleank ffi`)."""

from __future__ import annotations

import importlib.util
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from pyspec.ffi_gen import (
    BuiltFFILibrary,
    FFIBuildError,
    FFIFuncSpec,
    FFIModuleSpec,
    FFIType,
    build_shared_library,
)
from verleank.manifest import (
    LockState,
    TargetSpec,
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

_PY_TO_FFI_TYPE: dict[str, FFIType] = {
    "int": "int",
    "Int": "int",
    "nat": "nat",
    "Nat": "nat",
    "bool": "bool",
    "Bool": "bool",
    "str": "str",
    "String": "str",
    "list[int]": "list[int]",
    "Array Int": "list[int]",
    "Array (Int)": "list[int]",
    "list[nat]": "list[nat]",
    "Array Nat": "list[nat]",
    "Array (Nat)": "list[nat]",
    "Optional[int]": "Optional[int]",
    "int | None": "Optional[int]",
    "None | int": "Optional[int]",
    "Option Int": "Optional[int]",
    "Option (Int)": "Optional[int]",
    "Optional[nat]": "Optional[nat]",
    "Option Nat": "Optional[nat]",
    "Option (Nat)": "Optional[nat]",
    "Graph": "Graph",
}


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


def _to_ffi_type(py_ty: str, lean_ty: str) -> FFIType:
    for candidate in (py_ty.strip(), lean_ty.strip()):
        if candidate in _PY_TO_FFI_TYPE:
            return _PY_TO_FFI_TYPE[candidate]
    raise FFIBuildError(
        f"Type `{py_ty}` / `{lean_ty}` is not yet supported by automatic C FFI marshaling. "
        f"Supported types: {sorted(set(_PY_TO_FFI_TYPE.values()))}. "
        "Set `ffi = false` on this target in `verleank.toml` or write a custom export adapter."
    )


def _target_to_ffi_func(t: TargetSpec) -> FFIFuncSpec:
    params: list[tuple[str, FFIType]] = []
    for (p_name, p_py), (_, p_lean) in zip(t.params, t.lean_params):
        params.append((p_name, _to_ffi_type(p_py, p_lean)))
    ret_lean = t.lean_ret_type
    if t.fallible and ret_lean.startswith("Except "):
        # Strip `Except PyCompat.PyError (...)` wrapper for base FFIType lookup
        inner = ret_lean.split("(", 1)[1].rsplit(")", 1)[0] if "(" in ret_lean else t.ret_type
        ret_ffi = _to_ffi_type(t.ret_type, inner)
    else:
        ret_ffi = _to_ffi_type(t.ret_type, ret_lean)
    return FFIFuncSpec(
        py_name=t.name,
        lean_fn=f"Impl.{t.name}",
        params=tuple(params),
        ret_type=ret_ffi,
        fallible=t.fallible,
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


def build_project_ffi(
    project_dir: Path,
    *,
    allow_unverified: bool = False,
    run_pbt: bool = True,
    bench: bool = False,
) -> FFIBuildReport:
    """Compile verified `lean/Impl.lean` to `dist/lib<pkg>_native.so` + typed Python wrapper."""
    proj_dir = project_dir.resolve()
    manifest = load_manifest(proj_dir)
    lean_dir = proj_dir / "lean"
    impl_path = lean_dir / "Impl.lean"

    if not impl_path.exists():
        raise FFIBuildError(f"Missing {impl_path}. Implement `lean/Impl.lean` first.")
    impl_src = impl_path.read_text(encoding="utf-8")
    if has_scaffold_marker(impl_src, PLACEHOLDER_MARKER):
        raise FFIBuildError(
            f"{impl_path} is still a placeholder. Complete the Lean implementation before running `verleank ffi`."
        )

    if not allow_unverified:
        violations = scan_banned_constructs(
            impl_src, "lean/Impl.lean", allow_pycompat=manifest.uses_pycompat
        )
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
        proc = subprocess.run(
            [lake_bin, "build", "Impl", "Proof"],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if proc.returncode != 0:
            raise FFIBuildError(
                f"`lake build Impl Proof` failed before FFI export:\n{proc.stdout}\n{proc.stderr}"
            )

    ffi_targets = [t for t in manifest.targets if t.ffi]
    if not ffi_targets:
        raise FFIBuildError("No targets have `ffi = true` in `verleank.toml`.")

    ffi_funcs = tuple(_target_to_ffi_func(t) for t in ffi_targets)
    mod_spec = FFIModuleSpec(
        module_name=manifest.safe_pkg_name,
        lean_module="FFIExports",
        lean_imports=("Impl",),
        funcs=ffi_funcs,
        uses_pycompat=manifest.uses_pycompat,
    )

    out_dir = proj_dir / "dist"
    built = build_shared_library(
        mod_spec,
        out_dir,
        lean_project_dir=lean_dir,
        emit_lean_exports=True,
        build_lean=True,
    )

    # Record verified Impl.lean hash into locks.json so `verleank audit` can detect stale `.so`
    try:
        locks = load_locks(proj_dir)
    except FileNotFoundError:
        locks = LockState()
    locks.ffi_impl_sha256 = sha256_file(impl_path)
    save_locks(proj_dir, locks)

    pbt_outcome: PBTSuiteOutcome | None = None
    if run_pbt and manifest.origin == "python":
        pbt_outcome = run_python_pbt(proj_dir, ffi_only=True)

    benchmarks = _run_ffi_benchmarks(proj_dir, built, ffi_targets) if bench else []
    # Refresh autogenerated playgrounds so `Sandbox.lean` imports `Impl` and `sandbox.py` sees `dist/`
    _write_if_missing_or_marker(
        lean_dir / "Sandbox.lean",
        _render_lean_sandbox(manifest, impl_ready=True),
        AUTOGEN_LEAN_HEADER,
    )
    _write_if_missing_or_marker(
        proj_dir / "sandbox.py",
        _render_python_sandbox(manifest),
        AUTOGEN_PY_HEADER,
    )

    return FFIBuildReport(built=built, pbt_outcome=pbt_outcome, benchmarks=benchmarks)
