"""Project scaffolding (`verleank init`) and spec synchronization (`verleank sync`)."""

from __future__ import annotations

import json
import os
import platform
import shutil
import stat
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

from pyspec.ffi_gen import BuiltFFILibrary
from pyspec.transpiler import TranspileBackend, transpile_file
from pyspec.transpiler_native import NativeTranspiler, build_native_transpiler
from verleank.analyze import AnalysisResult, analyze_lean_spec, analyze_python_spec
from verleank.manifest import (
    LockState,
    OriginKind,
    ProjectManifest,
    TargetSpec,
    TranspilerMode,
    load_manifest,
    locks_path,
    manifest_path,
    save_locks,
    save_manifest,
    sha256_file,
)
from verleank.prompt_gen import write_agent_prompt

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
REPO_LEAN_DIR = REPO_ROOT / "lean"

PLACEHOLDER_MARKER = "-- verleank:placeholder"
AUTOGEN_LEAN_HEADER = "-- verleank:autogen (remove this line to preserve manual edits on `verleank sync`)"
AUTOGEN_PY_HEADER = "# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)"

_PLAUSIBLE_SIMPLE_TYPES: frozenset[str] = frozenset(
    {"Int", "Nat", "Bool", "String", "Array (Int)", "Array Int", "Array (Nat)", "Array Nat", "Array (Bool)", "Array Bool"}
)

_STARTER_PYTHON_SPEC = '''"""User specification for `{name}` (`verleank`).

Quick reference (run `verleank guide` for the full spec writing guide):
- `@target`                  : marks entrypoint(s) to implement, verify, and export via FFI.
- `@spec`                    : pure mathematical helper/predicate used in contracts.
- `@oracle(for_="...")`      : optional executable PBT oracle (never replaces the contract).
- `@requires` / `@ensures`   : preconditions & postconditions (`bool` = executable PBT;
                               `forall`/`exists`/`@inductive` = proof-only `Prop`).
"""

from __future__ import annotations

from pyspec import ensures, requires, target


@target
@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, r: r >= 0 and r * r <= n and n < (r + 1) * (r + 1), label="isqrt_bounds")
def isqrt(n: int) -> int:
    """Integer square root: largest non-negative integer `r` with `r^2 <= n < (r + 1)^2`."""
    ...
'''

_STARTER_LEAN_SPEC = '''/-!
User ground-truth Lean 4 specification for `{name}` (`verleank`).
Edit this file (add e.g. `import SpecCore.Order` / `import SpecCore.Bag` only if needed),
then run `verleank sync` to lock `Spec.lean`, generate `Challenge.lean`, `PBT.lean`, and
`prompts/agent_task.md`.
-/

namespace Spec

def isqrt_pre (_n : Nat) : Prop := True

def isqrt_post (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)

end Spec
'''


def _set_readonly(path: Path) -> None:
    if path.exists():
        path.chmod(stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)


def _set_writable(path: Path) -> None:
    if path.exists():
        path.chmod(stat.S_IRUSR | stat.S_IWUSR | stat.S_IRGRP | stat.S_IROTH)


def _write_locked(path: Path, content: str) -> None:
    _set_writable(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    _set_readonly(path)


def has_scaffold_marker(content: str, marker: str) -> bool:
    """Recognize scaffolds emitted before and after the project rename."""
    return marker in content or marker.replace("verleank", "pyverean") in content


def _write_if_missing_or_marker(path: Path, content: str, marker: str) -> bool:
    """Write `path` if absent or still carrying `marker`; return True if written."""
    if path.exists():
        existing = path.read_text(encoding="utf-8")
        if not has_scaffold_marker(existing, marker):
            return False
    _set_writable(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return True


def _lake_dep_path(target_dir: Path, project_lean_dir: Path) -> str:
    """Format a Lake `[[require]] path`: relative if both live inside `REPO_ROOT`, else absolute."""
    target_abs = target_dir.resolve()
    proj_abs = project_lean_dir.resolve()
    try:
        proj_abs.relative_to(REPO_ROOT.resolve())
        target_abs.relative_to(REPO_ROOT.resolve())
        return Path(os.path.relpath(target_abs, proj_abs)).as_posix()
    except ValueError:
        return target_abs.as_posix()


def _setup_lean_toolchain(project_lean_dir: Path, repo_lean_dir: Path = REPO_LEAN_DIR) -> None:
    """Create `<project>/lean/` with only the pinned `lean-toolchain` (no duplicated libraries)."""
    project_lean_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(repo_lean_dir / "lean-toolchain", project_lean_dir / "lean-toolchain")


def _render_lakefile(
    manifest: ProjectManifest,
    project_lean_dir: Path,
    repo_lean_dir: Path = REPO_LEAN_DIR,
) -> str:
    py_origin = manifest.origin == "python"
    use_idiomatic = py_origin and manifest.idiomatic_spec

    # Keep `defaultTargets` scoped to the proof root(s) so `lake build` compiles everything
    # `Proof` / `SpecEquiv` actually depend on without building unused libraries.
    default_targets: list[str] = ["SpecEquiv", "Proof"] if use_idiomatic else ["Proof"]
    libs: list[str] = []
    if py_origin:
        libs.append("GeneratedSpec")
    if use_idiomatic or not py_origin:
        libs.append("Spec")
    if use_idiomatic:
        libs.append("SpecEquiv")
    libs.extend(["Challenge", "Impl", "Proof", "FFIExports"])

    verleank_path = _lake_dep_path(repo_lean_dir, project_lean_dir)
    plausible_dir = repo_lean_dir / ".lake" / "packages" / "plausible"

    targets_toml = ", ".join(f'"{t}"' for t in default_targets)
    parts: list[str] = [
        f'name = "{manifest.safe_pkg_name}"',
        'version = "0.1.0"',
        f"defaultTargets = [{targets_toml}]",
        'testDriver = "pbt_tests"',
    ]
    if plausible_dir.is_dir():
        plausible_path = _lake_dep_path(plausible_dir, project_lean_dir)
        parts.extend(
            [
                "",
                "[[require]]",
                'name = "plausible"',
                f'path = "{plausible_path}"',
            ]
        )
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
    parts.extend(
        [
            "",
            "[[lean_exe]]",
            'name = "pbt_tests"',
            'root = "PBT"',
            "",
        ]
    )
    return "\n".join(parts)


def _lean_binders(params: list[tuple[str, str]]) -> str:
    return " ".join(f"({name} : {ty})" for name, ty in params)


def _lean_args(params: list[tuple[str, str]]) -> str:
    return " ".join(name for name, _ in params)


def _render_challenge_lean(manifest: ProjectManifest) -> tuple[str, list[str], list[str]]:
    """Generate locked `lean/Challenge.lean`, returning `(source, theorem_names, def_names)`."""
    py_origin = manifest.origin == "python"
    use_idiomatic = py_origin and manifest.idiomatic_spec
    spec_mod = "GeneratedSpec" if py_origin else "Spec"
    imports = [f"import {spec_mod}"]
    if manifest.uses_pycompat:
        imports.append("import PyCompat")

    lines: list[str] = [
        *imports,
        "",
        "/-! LOCKED Challenge obligations generated by `verleank sync`. Do NOT edit. -/",
        "",
    ]
    if py_origin:
        lines.append("open GeneratedSpec")
    if manifest.uses_pycompat:
        lines.append("open PyCompat")
    if py_origin or manifest.uses_pycompat:
        lines.append("")

    def_names: list[str] = []
    theorem_names: list[str] = []

    if use_idiomatic:
        lines.append("namespace Spec")
        lines.append("")
        for t in manifest.targets:
            binders = _lean_binders(t.lean_params)
            if t.has_pre:
                sig = f"{binders} : Prop" if binders else ": Prop"
                lines.append(f"def {t.name}_pre {sig} := sorry")
                def_names.append(f"Spec.{t.name}_pre")
            if t.has_post:
                post_binders = f"{binders} (res : {t.lean_ret_type})".strip()
                lines.append(f"def {t.name}_post {post_binders} : Prop := sorry")
                def_names.append(f"Spec.{t.name}_post")
            elif t.body == "executable":
                sig = f"{binders} : {t.lean_ret_type}" if binders else f": {t.lean_ret_type}"
                lines.append(f"def {t.name}_spec {sig} := sorry")
                def_names.append(f"Spec.{t.name}_spec")
        lines.append("")
        lines.append("end Spec")
        lines.append("")

    lines.append("namespace Impl")
    lines.append("")
    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        sig = f"{binders} : {t.lean_ret_type}" if binders else f": {t.lean_ret_type}"
        lines.append(f"def {t.name} {sig} := sorry")
        def_names.append(f"Impl.{t.name}")
    lines.append("")
    lines.append("end Impl")
    lines.append("")

    if use_idiomatic:
        lines.append("namespace SpecEquiv")
        lines.append("")
        for t in manifest.targets:
            binders = _lean_binders(t.lean_params)
            args = _lean_args(t.lean_params)
            if t.has_pre:
                thm_pre = f"{t.name}_pre_equiv"
                theorem_names.append(f"SpecEquiv.{thm_pre}")
                lines.append(f"theorem {thm_pre} {binders} :")
                lines.append(
                    f"    Spec.{t.name}_pre {args} ↔ GeneratedSpec.{t.name}_pre {args} := by"
                )
                lines.append("  sorry")
                lines.append("")
            if t.has_post:
                thm_post = f"{t.name}_post_equiv"
                theorem_names.append(f"SpecEquiv.{thm_post}")
                pre_binder = (
                    f" (h_pre : GeneratedSpec.{t.name}_pre {args})" if t.has_pre else ""
                )
                lines.append(
                    f"theorem {thm_post} {binders} (res : {t.lean_ret_type}){pre_binder} :"
                )
                lines.append(
                    f"    Spec.{t.name}_post {args} res ↔ GeneratedSpec.{t.name}_post {args} res := by"
                )
                lines.append("  sorry")
                lines.append("")
            elif t.body == "executable":
                thm_spec = f"{t.name}_spec_equiv"
                theorem_names.append(f"SpecEquiv.{thm_spec}")
                lines.append(f"theorem {thm_spec} {binders} :")
                lines.append(
                    f"    Spec.{t.name}_spec {args} = GeneratedSpec.{t.name}_spec {args} := by"
                )
                lines.append("  sorry")
                lines.append("")
        lines.append("end SpecEquiv")
        lines.append("")

    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        call = f"Impl.{t.name} {args}".strip()
        pre_binder = (
            f" (h_pre : {spec_mod}.{t.name}_pre {args})" if t.has_pre else ""
        )
        if t.has_post:
            goal = f"{spec_mod}.{t.name}_post {args} ({call})"
        else:
            ref_call = f"{spec_mod}.{t.name}_spec {args}".strip()
            goal = f"{call} = {ref_call}"
        thm = f"{t.name}_correct"
        theorem_names.append(thm)
        lines.append(f"theorem {thm} {binders}{pre_binder} :")
        lines.append(f"    {goal} := by")
        lines.append("  sorry")
        lines.append("")

    return "\n".join(lines), theorem_names, def_names


def _render_idiomatic_spec_stub(manifest: ProjectManifest) -> str:
    imports = ["import GeneratedSpec"]
    if manifest.uses_pycompat:
        imports.append("import PyCompat")
    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "-- Add minimal `SpecCore.*` imports (e.g. `import SpecCore.Order`) only when needed.",
        "",
        "/-!",
        "Idiomatic, human-auditable Lean 4 specification (AGENT-OWNED).",
        "Keep definitions pure functional / declarative (avoid `Id.run do` + `let mut` loops).",
        "Remove the `-- verleank:placeholder` header once completed.",
        "-/",
        "",
        "namespace Spec",
        "",
    ]
    if manifest.uses_pycompat:
        lines.append("open PyCompat")
    lines.append("open GeneratedSpec")
    lines.append("")

    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if t.has_pre:
            lines.append(f"def {t.name}_pre {binders} : Prop :=")
            lines.append(f"  GeneratedSpec.{t.name}_pre {args}")
            lines.append("")
        if t.has_post:
            lines.append(f"def {t.name}_post {binders} (res : {t.lean_ret_type}) : Prop :=")
            lines.append(f"  GeneratedSpec.{t.name}_post {args} res")
            lines.append("")
        elif t.body == "executable":
            lines.append(f"def {t.name}_spec {binders} : {t.lean_ret_type} :=")
            lines.append(f"  GeneratedSpec.{t.name}_spec {args}")
            lines.append("")

    lines.append("end Spec")
    lines.append("")
    return "\n".join(lines)


def _render_spec_equiv_stub(manifest: ProjectManifest) -> str:
    lines: list[str] = [
        PLACEHOLDER_MARKER,
        "import GeneratedSpec",
        "import Spec",
        "",
        "/-!",
        "Biconditional (`↔`) equivalence proofs between idiomatic `Spec` and locked `GeneratedSpec`.",
        "Remove `-- verleank:placeholder` once completed.",
        "-/",
        "",
        "namespace SpecEquiv",
        "",
        "open GeneratedSpec",
        "",
    ]
    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if t.has_pre:
            lines.append(f"theorem {t.name}_pre_equiv {binders} :")
            lines.append(f"    Spec.{t.name}_pre {args} ↔ GeneratedSpec.{t.name}_pre {args} := by")
            lines.append("  sorry")
            lines.append("")
        if t.has_post:
            pre_hyp = f" (h_pre : GeneratedSpec.{t.name}_pre {args})" if t.has_pre else ""
            lines.append(
                f"theorem {t.name}_post_equiv {binders} (res : {t.lean_ret_type}){pre_hyp} :"
            )
            lines.append(
                f"    Spec.{t.name}_post {args} res ↔ GeneratedSpec.{t.name}_post {args} res := by"
            )
            lines.append("  sorry")
            lines.append("")
        elif t.body == "executable":
            lines.append(f"theorem {t.name}_spec_equiv {binders} :")
            lines.append(
                f"    Spec.{t.name}_spec {args} = GeneratedSpec.{t.name}_spec {args} := by"
            )
            lines.append("  sorry")
            lines.append("")
    lines.append("end SpecEquiv")
    lines.append("")
    return "\n".join(lines)


def _render_impl_stub(manifest: ProjectManifest) -> str:
    spec_mod = "Spec" if (manifest.origin == "lean" or manifest.idiomatic_spec) else "GeneratedSpec"
    imports = [f"import {spec_mod}"]
    if manifest.origin == "python" and manifest.idiomatic_spec:
        imports.append("import GeneratedSpec")
    if manifest.uses_pycompat:
        imports.append("import PyCompat")
    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "",
        "/-!",
        "Verified Lean 4.36.0 implementation (AGENT-OWNED).",
        "Remove `-- verleank:placeholder` once implemented.",
        "-/",
        "",
        "namespace Impl",
        "",
    ]
    if manifest.origin == "python":
        lines.append("open GeneratedSpec")
    if manifest.uses_pycompat:
        lines.append("open PyCompat")
    lines.append("")
    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        sig = f"{binders} : {t.lean_ret_type}" if binders else f": {t.lean_ret_type}"
        lines.append(f"def {t.name} {sig} := sorry")
        lines.append("")
    lines.append("end Impl")
    lines.append("")
    return "\n".join(lines)


def _render_proof_stub(manifest: ProjectManifest) -> str:
    spec_mod = "GeneratedSpec" if manifest.origin == "python" else "Spec"
    imports = [f"import {spec_mod}"]
    if manifest.origin == "python" and manifest.idiomatic_spec:
        imports.extend(["import Spec", "import SpecEquiv"])
    imports.append("import Impl")
    if manifest.uses_pycompat:
        imports.append("import PyCompat")

    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "-- Add `import Std.WP` / `open Std.WP` / `set_option experimental.vcgen true` when using `vcgen`.",
        "",
    ]
    if manifest.origin == "python":
        lines.append("open GeneratedSpec")
    if manifest.uses_pycompat:
        lines.append("open PyCompat")
    if manifest.origin == "python" or manifest.uses_pycompat:
        lines.append("")
    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        call = f"Impl.{t.name} {args}".strip()
        pre_binder = f" (h_pre : {spec_mod}.{t.name}_pre {args})" if t.has_pre else ""
        if t.has_post:
            goal = f"{spec_mod}.{t.name}_post {args} ({call})"
        else:
            ref_call = f"{spec_mod}.{t.name}_spec {args}".strip()
            goal = f"{call} = {ref_call}"
        lines.append(f"theorem {t.name}_correct {binders}{pre_binder} :")
        lines.append(f"    {goal} := by")
        lines.append("  sorry")
        lines.append("")
    return "\n".join(lines)


def _is_plausible_compatible(t: TargetSpec) -> bool:
    if not t.lean_params or len(t.lean_params) > 4:
        return False
    return all(ty.strip() in _PLAUSIBLE_SIMPLE_TYPES for _, ty in t.lean_params)


def _render_lean_pbt(manifest: ProjectManifest, *, impl_ready: bool) -> str:
    spec_mod = "GeneratedSpec" if manifest.origin == "python" else "Spec"
    imports = ["import SpecCore.PBT", f"import {spec_mod}"]
    if manifest.uses_pycompat:
        imports.append("import PyCompat")
    if impl_ready:
        imports.append("import Impl")

    lines: list[str] = [
        AUTOGEN_LEAN_HEADER,
        *imports,
        "",
        "open SpecCore.PBT",
    ]
    if manifest.uses_pycompat:
        lines.append("open PyCompat")
    lines.append("")

    # Provide local Decidable instances for generated `bool` pre/post `def`s in Lean 4.36.0
    for t in manifest.targets:
        if not _is_plausible_compatible(t) or t.contract == "prop":
            continue
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if t.has_pre:
            lines.append(
                f"local instance {binders} : Decidable ({spec_mod}.{t.name}_pre {args}) := by"
            )
            lines.append(f"  unfold {spec_mod}.{t.name}_pre; infer_instance")
            lines.append("")
        if t.contract == "bool" and t.has_post and not t.fallible:
            lines.append(
                f"local instance {binders} (res : {t.lean_ret_type}) : "
                f"Decidable ({spec_mod}.{t.name}_post {args} res) := by"
            )
            lines.append(f"  unfold {spec_mod}.{t.name}_post; infer_instance")
            lines.append("")

    lines.append("def main : IO Unit := do")

    checks: list[str] = []
    for t in manifest.targets:
        if not _is_plausible_compatible(t):
            continue
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if impl_ready:
            call = f"Impl.{t.name} {args}"
            if t.body == "executable" and not t.fallible:
                ref_call = f"{spec_mod}.{t.name}_spec {args}"
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {call} = {ref_call})"
                    if t.has_pre and t.contract != "prop"
                    else f"(∀ {binders}, {call} = {ref_call})"
                )
                checks.append(f'    checkPropIO "{t.name}: Impl refines {spec_mod}"\n      {prop}')
            elif t.contract == "bool" and t.has_post:
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {spec_mod}.{t.name}_post {args} ({call}))"
                    if t.has_pre
                    else f"(∀ {binders}, {spec_mod}.{t.name}_post {args} ({call}))"
                )
                checks.append(f'    checkPropIO "{t.name}: Impl satisfies {spec_mod}_post"\n      {prop}')
            elif t.oracle is not None and t.pbt_relation == "exact" and not t.fallible:
                ora_call = f"{spec_mod}.{t.oracle}_spec {args}"
                checks.append(
                    f'    checkPropIO "{t.name}: Impl matches oracle {t.oracle}"\n'
                    f"      (∀ {binders}, {call} = {ora_call})"
                )
        else:
            # Step 0 (before Impl is written): fuzz executable target or oracle against decidable post
            ora = t.effective_oracle
            if ora is not None and t.contract == "bool" and t.has_post and not t.fallible:
                ora_call = f"{spec_mod}.{ora}_spec {args}"
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {spec_mod}.{t.name}_post {args} ({ora_call}))"
                    if t.has_pre
                    else f"(∀ {binders}, {spec_mod}.{t.name}_post {args} ({ora_call}))"
                )
                checks.append(
                    f'    checkPropIO "Step 0 ({t.name}): {ora} satisfies {spec_mod}_post"\n      {prop}'
                )

    if checks:
        lines.append("  runSuite [")
        lines.append(",\n".join(checks))
        lines.append("  ]")
    else:
        lines.append("  -- No auto-synthesized simple-type Plausible checks (custom ADTs or non-decidable Prop).")
        lines.append("  -- Remove the autogen header above and add custom `checkPropIO` checks here.")
        lines.append('  IO.println "PBT Summary: 0 auto-checks (add custom Plausible checks for ADT/Prop specs)."')
    lines.append("")
    return "\n".join(lines)


def _render_python_pbt(manifest: ProjectManifest) -> str:
    """Generate `pbt/test_spec_pbt.py` covering Step 0 spec/oracle PBT and optional FFI binary PBT."""
    lines: list[str] = [
        AUTOGEN_PY_HEADER,
        '"""Auto-generated Hypothesis PBT suite for `spec/spec.py` and compiled FFI `.so`."""',
        "",
        "from __future__ import annotations",
        "",
        "import importlib.util",
        "import os",
        "import sys",
        "from pathlib import Path",
        "from types import ModuleType",
        "",
        "import pytest",
        "",
        "from pyspec.decorators import get_metadata",
        "from pyspec.pbt import check_compiled_binary, check_function",
        "",
        "PROJECT_DIR = Path(__file__).resolve().parent.parent",
        "SPEC_PATH = PROJECT_DIR / 'spec' / 'spec.py'",
        f"NATIVE_WRAPPER = PROJECT_DIR / 'dist' / '{manifest.safe_pkg_name}_ffi.py'",
        "",
        "",
        "def _load_module(path: Path, mod_name: str) -> ModuleType:",
        "    spec = importlib.util.spec_from_file_location(mod_name, path)",
        "    assert spec is not None and spec.loader is not None, f'Cannot import {path}'",
        "    mod = importlib.util.module_from_spec(spec)",
        "    sys.modules[mod_name] = mod",
        "    spec.loader.exec_module(mod)",
        "    return mod",
        "",
        "",
        "def _bind_contract(target_fn: object, candidate_fn: object) -> None:",
        "    t_meta = get_metadata(target_fn)",
        "    c_meta = get_metadata(candidate_fn)",
        "    if not c_meta.requires:",
        "        c_meta.requires.extend(t_meta.requires)",
        "    if not c_meta.ensures:",
        "        c_meta.ensures.extend(t_meta.ensures)",
        "    for k, v in t_meta.strategies.items():",
        "        c_meta.strategies.setdefault(k, v)",
        "",
    ]

    for t in manifest.targets:
        ora = t.effective_oracle
        if ora is not None:
            lines.extend(
                [
                    "",
                    f"def test_step0_{t.name}_pbt() -> None:",
                    f"    mod = _load_module(SPEC_PATH, '_verleank_spec_{manifest.safe_pkg_name}')",
                    f"    target_fn = getattr(mod, '{t.name}')",
                    f"    runner_fn = getattr(mod, '{ora}')",
                ]
            )
            if ora != t.name:
                lines.append("    _bind_contract(target_fn, runner_fn)")
            lines.extend(
                [
                    "    report = check_function(runner_fn, max_examples=80)",
                    "    assert report.passed, report.failure_message",
                    "    assert report.examples_tested > 0",
                ]
            )
            if t.contract == "bool":
                lines.append("    assert report.skipped_prop_ensures == []")
        else:
            lines.extend(
                [
                    "",
                    f"def test_step0_{t.name}_contract_metadata() -> None:",
                    f"    mod = _load_module(SPEC_PATH, '_verleank_spec_{manifest.safe_pkg_name}')",
                    f"    target_fn = getattr(mod, '{t.name}')",
                    "    meta = get_metadata(target_fn)",
                    f"    assert len(meta.ensures) >= {1 if t.has_post else 0}",
                ]
            )

        if t.ffi:
            lines.extend(
                [
                    "",
                    f"def test_ffi_{t.name}_binary_pbt() -> None:",
                    "    if not NATIVE_WRAPPER.exists():",
                    "        pytest.skip('Native FFI library not built yet (run `verleank ffi`).')",
                    "    if os.environ.get('VERLEANK_TEST_FFI', '1') == '0':",
                    "        pytest.skip('FFI PBT disabled via VERLEANK_TEST_FFI=0')",
                    f"    spec_mod = _load_module(SPEC_PATH, '_verleank_spec_{manifest.safe_pkg_name}')",
                    f"    native_mod = _load_module(NATIVE_WRAPPER, '_verleank_native_{manifest.safe_pkg_name}')",
                    f"    spec_fn = getattr(spec_mod, '{t.name}')",
                    f"    native_fn = getattr(native_mod, '{t.name}')",
                ]
            )
            if ora is not None and t.pbt_relation == "exact":
                if ora == t.name:
                    lines.append(
                        "    report = check_compiled_binary(spec_fn, native_fn, compare_against_spec_body=True, max_examples=80)"
                    )
                else:
                    lines.append(f"    ref_fn = getattr(spec_mod, '{ora}')")
                    lines.append(
                        "    report = check_compiled_binary(spec_fn, native_fn, reference_fn=ref_fn, max_examples=80)"
                    )
            else:
                lines.append(
                    "    report = check_compiled_binary(spec_fn, native_fn, max_examples=80)"
                )
            lines.extend(
                [
                    "    assert report.passed, report.failure_message",
                    "    assert report.examples_tested > 0",
                ]
            )

    lines.append("")
    return "\n".join(lines)


@dataclass
class SyncReport:
    """Result summary returned by `sync_project`."""

    manifest: ProjectManifest
    locked_files: dict[str, str]
    notes: list[str] = field(default_factory=list)
    lean_compile_checked: bool = False
    prompt_path: Path | None = None


def resolve_transpiler_backend(
    mode: TranspilerMode,
    project_dir: Path,
    *,
    repo_lean_dir: Path = REPO_LEAN_DIR,
) -> TranspileBackend:
    """Resolve `"python"` or `"native"` (compiled Lean `TranspilerCore` `.so`) transpiler backend."""
    if mode == "python":
        return "verified"
    cache_dir = project_dir.resolve() / ".verleank" / "native_transpiler"
    ext = ".dylib" if platform.system() == "Darwin" else ".so"
    so_path = cache_dir / f"libverleank_transpiler{ext}"
    wrapper_path = cache_dir / "verleank_transpiler_ffi.py"
    shim_path = cache_dir / "verleank_transpiler_shim.c"
    if so_path.exists() and wrapper_path.exists():
        return NativeTranspiler(
            BuiltFFILibrary(
                module_name="verleank_transpiler",
                so_path=so_path,
                wrapper_path=wrapper_path,
                c_shim_path=shim_path,
                lean_export_path=None,
                init_symbol="cached",
            )
        )
    return build_native_transpiler(cache_dir, lean_project_dir=repo_lean_dir)


def init_project(
    project_dir: Path,
    *,
    origin: OriginKind = "python",
    name: str | None = None,
    idiomatic_spec: bool | None = None,
    transpiler: TranspilerMode = "python",
    force: bool = False,
    repo_lean_dir: Path = REPO_LEAN_DIR,
) -> ProjectManifest:
    """Create a fresh verleank project workspace with clean ownership layout."""
    proj_dir = project_dir.resolve()
    if manifest_path(proj_dir).exists() and not force:
        raise FileExistsError(
            f"Project already initialized at {proj_dir} (use `--force` to overwrite)."
        )

    proj_name = name or proj_dir.name
    use_idiomatic = (origin == "python") if idiomatic_spec is None else idiomatic_spec

    manifest = ProjectManifest(
        name=proj_name,
        origin=origin,
        idiomatic_spec=use_idiomatic,
        transpiler=transpiler,
    )

    proj_dir.mkdir(parents=True, exist_ok=True)
    (proj_dir / ".verleank").mkdir(parents=True, exist_ok=True)
    (proj_dir / "prompts").mkdir(parents=True, exist_ok=True)

    lean_dir = proj_dir / "lean"
    _setup_lean_toolchain(lean_dir, repo_lean_dir=repo_lean_dir)
    (lean_dir / "lakefile.toml").write_text(
        _render_lakefile(manifest, lean_dir, repo_lean_dir=repo_lean_dir),
        encoding="utf-8",
    )

    if origin == "python":
        (proj_dir / "spec").mkdir(parents=True, exist_ok=True)
        (proj_dir / "pbt").mkdir(parents=True, exist_ok=True)
        spec_file = proj_dir / "spec" / "spec.py"
        if force or not spec_file.exists():
            spec_file.write_text(_STARTER_PYTHON_SPEC.format(name=proj_name), encoding="utf-8")
    else:
        lean_spec = lean_dir / "Spec.lean"
        if force or not lean_spec.exists():
            _set_writable(lean_spec)
            lean_spec.write_text(_STARTER_LEAN_SPEC.format(name=proj_name), encoding="utf-8")

    save_manifest(proj_dir, manifest)
    return manifest


def sync_project(
    project_dir: Path,
    *,
    run_stage1: bool = True,
    compile_lean: bool = True,
    transpiler: TranspilerMode | None = None,
    repo_lean_dir: Path = REPO_LEAN_DIR,
) -> SyncReport:
    """Analyze user spec, generate locked Lean spec/challenge, PBT scaffolds, locks & prompt."""
    proj_dir = project_dir.resolve()
    existing = load_manifest(proj_dir)
    lean_dir = proj_dir / "lean"
    transpiler_mode: TranspilerMode = transpiler if transpiler is not None else existing.transpiler

    if existing.origin == "python":
        spec_py = proj_dir / "spec" / "spec.py"
        if not spec_py.exists():
            raise FileNotFoundError(f"Missing Python spec: {spec_py}")
        analysis: AnalysisResult = analyze_python_spec(
            spec_py,
            project_name=existing.name,
            idiomatic_spec=existing.idiomatic_spec,
            existing_manifest=existing,
            run_stage1=run_stage1,
        )
        manifest = analysis.manifest
        manifest.transpiler = transpiler_mode

        # Deterministic verified py2lean generation -> locked GeneratedSpec.lean
        backend = resolve_transpiler_backend(
            transpiler_mode, proj_dir, repo_lean_dir=repo_lean_dir
        )
        generated_lean = transpile_file(
            spec_py, namespace="GeneratedSpec", run_stage1=run_stage1, backend=backend
        )
        gen_path = lean_dir / "GeneratedSpec.lean"
        _write_locked(gen_path, generated_lean)
    else:
        spec_lean = lean_dir / "Spec.lean"
        analysis = analyze_lean_spec(
            spec_lean,
            project_name=existing.name,
            existing_manifest=existing,
        )
        manifest = analysis.manifest

    # Refresh lakefile.toml (referencing `verleank` / `plausible` via Lake path deps)
    if not (lean_dir / "lean-toolchain").exists():
        _setup_lean_toolchain(lean_dir, repo_lean_dir=repo_lean_dir)
    (lean_dir / "lakefile.toml").write_text(
        _render_lakefile(manifest, lean_dir, repo_lean_dir=repo_lean_dir),
        encoding="utf-8",
    )

    # Generate locked Challenge.lean + comparator.json
    challenge_src, theorem_names, def_names = _render_challenge_lean(manifest)
    challenge_path = lean_dir / "Challenge.lean"
    _write_locked(challenge_path, challenge_src)

    cmp_cfg = {
        "challenge_module": "Challenge",
        "solution_module": "Proof",
        "theorem_names": theorem_names,
        "definition_names": def_names,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }
    _write_locked(lean_dir / "comparator.json", json.dumps(cmp_cfg, indent=2) + "\n")

    # Generate agent starter stubs ONLY if missing or still marked placeholder
    if manifest.origin == "python" and manifest.idiomatic_spec:
        _write_if_missing_or_marker(
            lean_dir / "Spec.lean", _render_idiomatic_spec_stub(manifest), PLACEHOLDER_MARKER
        )
        _write_if_missing_or_marker(
            lean_dir / "SpecEquiv.lean", _render_spec_equiv_stub(manifest), PLACEHOLDER_MARKER
        )
    _write_if_missing_or_marker(
        lean_dir / "Impl.lean", _render_impl_stub(manifest), PLACEHOLDER_MARKER
    )
    _write_if_missing_or_marker(
        lean_dir / "Proof.lean", _render_proof_stub(manifest), PLACEHOLDER_MARKER
    )

    impl_ready = (
        (lean_dir / "Impl.lean").exists()
        and not has_scaffold_marker((lean_dir / "Impl.lean").read_text(encoding="utf-8"), PLACEHOLDER_MARKER)
    )

    # Generate PBT scaffolds (non-destructive if user removed autogen header)
    _write_if_missing_or_marker(
        lean_dir / "PBT.lean",
        _render_lean_pbt(manifest, impl_ready=impl_ready),
        AUTOGEN_LEAN_HEADER,
    )
    if manifest.origin == "python":
        _write_if_missing_or_marker(
            proj_dir / "pbt" / "test_spec_pbt.py",
            _render_python_pbt(manifest),
            AUTOGEN_PY_HEADER,
        )

    locked_files: dict[str, str] = {
        "lean/Challenge.lean": sha256_file(challenge_path),
        "lean/comparator.json": sha256_file(lean_dir / "comparator.json"),
    }
    if manifest.origin == "python":
        locked_files["spec/spec.py"] = sha256_file(proj_dir / "spec" / "spec.py")
        locked_files["lean/GeneratedSpec.lean"] = sha256_file(lean_dir / "GeneratedSpec.lean")
    else:
        locked_files["lean/Spec.lean"] = sha256_file(lean_dir / "Spec.lean")

    # Preserve any existing FFI build hash if present
    prev_ffi_hash: str | None = None
    locks_file = locks_path(proj_dir)
    if locks_file.exists():
        try:
            prev_ffi_hash = LockState.from_json(locks_file.read_text(encoding="utf-8")).ffi_impl_sha256
        except (ValueError, KeyError):
            prev_ffi_hash = None
    save_manifest(proj_dir, manifest)
    save_locks(proj_dir, LockState(files=locked_files, ffi_impl_sha256=prev_ffi_hash))

    # Generate manual agent prompt
    prompt_path = write_agent_prompt(proj_dir, manifest)

    # Optionally compile the ground-truth Lean spec immediately when `lake` is available
    lean_checked = False
    lake_bin = shutil.which("lake")
    if compile_lean and lake_bin is not None:
        target_mod = "GeneratedSpec" if manifest.origin == "python" else "Spec"
        proc = subprocess.run(
            [lake_bin, "build", target_mod],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"`lake build {target_mod}` failed during `verleank sync`:\n"
                f"{proc.stdout}\n{proc.stderr}"
            )
        lean_checked = True
    elif compile_lean:
        analysis.notes.append("`lake` not found on PATH; skipped Lean spec compilation during sync.")

    # Ensure owner write bit on user's spec file stays untouched while locks remain intact
    if manifest.origin == "lean":
        os.chmod(lean_dir / "Spec.lean", stat.S_IRUSR | stat.S_IWUSR | stat.S_IRGRP | stat.S_IROTH)

    return SyncReport(
        manifest=manifest,
        locked_files=locked_files,
        notes=analysis.notes,
        lean_compile_checked=lean_checked,
        prompt_path=prompt_path,
    )
