"""Project scaffolding (`verleank init`) and spec synchronization (`verleank sync`)."""

from __future__ import annotations

import json
import os
import shutil
import stat
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

from pyspec.ffi_gen import BuiltFFILibrary, extension_filename
from pyspec.transpiler import TranspileBackend, transpile_file_split
from pyspec.transpiler_native import NativeTranspiler, build_native_transpiler
from verleank.analyze import AnalysisResult, analyze_lean_spec, analyze_python_spec
from verleank.manifest import (
    LockState,
    OriginKind,
    ProjectManifest,
    SpecSource,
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
REPO_LEAN_DIR = REPO_ROOT / "core" / "lean"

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
- `@oracle(for_="...")`      : optional Python-only PBT/benchmark oracle (arbitrary Python allowed, never transpiled to Lean).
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
    """Return True if `content` still carries the scaffold marker."""
    return marker in content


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
    use_spec_equiv = use_idiomatic and (not manifest.targets or manifest.needs_spec_equiv)

    # Keep `defaultTargets` scoped to the proof root(s) so `lake build` compiles everything
    # `Proof` / `SpecEquiv` actually depend on without building unused libraries.
    default_targets: list[str] = ["SpecEquiv", "Proof"] if use_spec_equiv else ["Proof"]
    libs: list[str] = []
    if py_origin:
        if manifest.has_types:
            libs.append("GeneratedTypes")
        libs.append("GeneratedSpec")
    if use_idiomatic or not py_origin:
        libs.append("Spec")
    if use_spec_equiv:
        libs.append("SpecEquiv")
    libs.append("Challenge")
    if not manifest.targets or manifest.needs_lean_impl:
        libs.append("Impl")
    libs.extend(["Proof", "DomainPBT", "FFIExports"])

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
    imports: list[str] = []
    if py_origin and manifest.has_types:
        imports.append("import GeneratedTypes")
    imports.append(f"import {spec_mod}")

    lines: list[str] = [
        *imports,
        "",
        "/-! LOCKED Challenge obligations generated by `verleank sync`. Do NOT edit. -/",
        "",
    ]
    if py_origin and manifest.has_types:
        lines.append("open GeneratedTypes")
    if py_origin:
        lines.append("open GeneratedSpec")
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
            if t.uses_spec_post:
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

    lean_impl_targets = [t for t in manifest.targets if t.impl == "lean"]
    if lean_impl_targets:
        lines.append("namespace Impl")
        lines.append("")
        for t in lean_impl_targets:
            binders = _lean_binders(t.lean_params)
            sig = f"{binders} : {t.lean_ret_type}" if binders else f": {t.lean_ret_type}"
            lines.append(f"def {t.name} {sig} := sorry")
            def_names.append(f"Impl.{t.name}")
        lines.append("")
        lines.append("end Impl")
        lines.append("")

    if manifest.needs_spec_equiv:
        lines.append("namespace SpecEquiv")
        lines.append("")
        for t in manifest.targets:
            binders = _lean_binders(t.lean_params)
            args = _lean_args(t.lean_params)
            pre_binder = (
                f" (h_pre : GeneratedSpec.{t.name}_pre {args})" if t.has_pre else ""
            )
            if t.lean_spec:
                if t.has_pre:
                    thm_pre = f"{t.name}_pre_refines"
                    theorem_names.append(f"SpecEquiv.{thm_pre}")
                    lines.append(f"theorem {thm_pre} {binders} :")
                    lines.append(
                        f"    GeneratedSpec.{t.name}_pre {args} → Spec.{t.name}_pre {args} := by"
                    )
                    lines.append("  sorry")
                    lines.append("")
                if t.has_post:
                    thm_post = f"{t.name}_post_refines"
                    theorem_names.append(f"SpecEquiv.{thm_post}")
                    lines.append(
                        f"theorem {thm_post} {binders} (res : {t.lean_ret_type}){pre_binder} :"
                    )
                    lines.append(
                        f"    Spec.{t.name}_post {args} res → GeneratedSpec.{t.name}_post {args} res := by"
                    )
                    lines.append("  sorry")
                    lines.append("")
                elif t.body == "executable" and t.impl == "lean":
                    thm_post = f"{t.name}_post_refines"
                    theorem_names.append(f"SpecEquiv.{thm_post}")
                    lines.append(
                        f"theorem {thm_post} {binders} (res : {t.lean_ret_type}){pre_binder} :"
                    )
                    lines.append(
                        f"    Spec.{t.name}_post {args} res → res = GeneratedSpec.{t.name}_spec {args} := by"
                    )
                    lines.append("  sorry")
                    lines.append("")
            else:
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

    thm_spec_mod = "Spec" if (not py_origin or use_idiomatic) else "GeneratedSpec"
    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        call = (
            f"GeneratedSpec.{t.name}_spec {args}".strip()
            if t.impl == "python"
            else f"Impl.{t.name} {args}".strip()
        )
        pre_binder = (
            f" (h_pre : {thm_spec_mod}.{t.name}_pre {args})" if t.has_pre else ""
        )
        if t.uses_spec_post:
            goal = f"{thm_spec_mod}.{t.name}_post {args} ({call})"
        else:
            ref_call = f"{thm_spec_mod}.{t.name}_spec {args}".strip()
            goal = f"{call} = {ref_call}"
        thm = f"{t.name}_correct"
        theorem_names.append(thm)
        lines.append(f"theorem {thm} {binders}{pre_binder} :")
        lines.append(f"    {goal} := by")
        lines.append("  sorry")
        lines.append("")

    return "\n".join(lines), theorem_names, def_names


def _render_idiomatic_spec_stub(manifest: ProjectManifest) -> str:
    imports: list[str] = []
    if manifest.has_types:
        imports.append("import GeneratedTypes")
    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "-- Add minimal `SpecCore.*` imports (e.g. `import SpecCore.Order`) only when needed.",
        "",
        "/-!",
        "Idiomatic, human-auditable Lean 4 specification (AGENT-OWNED).",
        "Keep definitions pure functional / declarative (avoid `Id.run do` + `let mut` loops).",
        "Do NOT import `GeneratedSpec` here; shared ADTs (if any) come from `GeneratedTypes`.",
        "Remove the `-- verleank:placeholder` header once completed.",
        "-/",
        "",
        "namespace Spec",
        "",
    ]
    if manifest.has_types:
        lines.append("open GeneratedTypes")
        lines.append("")

    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        if t.has_pre:
            sig = f"{binders} : Prop" if binders else ": Prop"
            if t.lean_spec:
                lines.append(f"-- `@lean_spec`: must accept all inputs allowed by `GeneratedSpec.{t.name}_pre`.")
            lines.append(f"def {t.name}_pre {sig} := sorry")
            lines.append("")
        if t.uses_spec_post:
            post_binders = f"{binders} (res : {t.lean_ret_type})".strip()
            if t.lean_spec:
                lines.append(
                    f"-- `@lean_spec`: extended ground-truth Lean `Prop` contract (strengthens `GeneratedSpec`)."
                )
            lines.append(f"def {t.name}_post {post_binders} : Prop := sorry")
            lines.append("")
        elif t.body == "executable":
            sig = f"{binders} : {t.lean_ret_type}" if binders else f": {t.lean_ret_type}"
            lines.append(f"def {t.name}_spec {sig} := sorry")
            lines.append("")

    lines.append("end Spec")
    lines.append("")
    return "\n".join(lines)


def _render_spec_equiv_stub(manifest: ProjectManifest) -> str:
    imports = ["import GeneratedSpec", "import Spec"]
    header_doc = (
        "Equivalence (`↔`) and `@lean_spec` strengthening (`→`) proofs between `Spec` and locked `GeneratedSpec`."
        if manifest.has_lean_spec
        else "Biconditional (`↔`) equivalence proofs between idiomatic `Spec` and locked `GeneratedSpec`."
    )
    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "",
        "/-!",
        header_doc,
        "Remove `-- verleank:placeholder` once completed.",
        "-/",
        "",
        "namespace SpecEquiv",
        "",
    ]
    if manifest.has_types:
        lines.append("open GeneratedTypes")
    lines.extend(["open GeneratedSpec", ""])
    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        pre_hyp = f" (h_pre : GeneratedSpec.{t.name}_pre {args})" if t.has_pre else ""
        if t.lean_spec:
            if t.has_pre:
                lines.append(f"theorem {t.name}_pre_refines {binders} :")
                lines.append(
                    f"    GeneratedSpec.{t.name}_pre {args} → Spec.{t.name}_pre {args} := by"
                )
                lines.append("  sorry")
                lines.append("")
            if t.has_post:
                lines.append(
                    f"theorem {t.name}_post_refines {binders} (res : {t.lean_ret_type}){pre_hyp} :"
                )
                lines.append(
                    f"    Spec.{t.name}_post {args} res → GeneratedSpec.{t.name}_post {args} res := by"
                )
                lines.append("  sorry")
                lines.append("")
            elif t.body == "executable" and t.impl == "lean":
                lines.append(
                    f"theorem {t.name}_post_refines {binders} (res : {t.lean_ret_type}){pre_hyp} :"
                )
                lines.append(
                    f"    Spec.{t.name}_post {args} res → res = GeneratedSpec.{t.name}_spec {args} := by"
                )
                lines.append("  sorry")
                lines.append("")
        else:
            if t.has_pre:
                lines.append(f"theorem {t.name}_pre_equiv {binders} :")
                lines.append(f"    Spec.{t.name}_pre {args} ↔ GeneratedSpec.{t.name}_pre {args} := by")
                lines.append("  sorry")
                lines.append("")
            if t.has_post:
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
    use_idiomatic = manifest.origin == "python" and manifest.idiomatic_spec
    spec_mod = "Spec" if (manifest.origin == "lean" or use_idiomatic) else "GeneratedSpec"
    imports = [f"import {spec_mod}"]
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
    if manifest.origin == "python" and manifest.has_types:
        lines.append("open GeneratedTypes")
    elif manifest.origin == "python" and not use_idiomatic:
        lines.append("open GeneratedSpec")
    lines.append("")
    for t in manifest.targets:
        if t.impl != "lean":
            continue
        binders = _lean_binders(t.lean_params)
        sig = f"{binders} : {t.lean_ret_type}" if binders else f": {t.lean_ret_type}"
        lines.append(f"def {t.name} {sig} := sorry")
        lines.append("")
    lines.append("end Impl")
    lines.append("")
    return "\n".join(lines)


def _render_proof_stub(manifest: ProjectManifest) -> str:
    py_origin = manifest.origin == "python"
    use_idiomatic = py_origin and manifest.idiomatic_spec
    thm_spec_mod = "Spec" if (not py_origin or use_idiomatic) else "GeneratedSpec"
    imports = [f"import {thm_spec_mod}"]
    if manifest.needs_spec_equiv:
        imports.append("import SpecEquiv")
    if py_origin and manifest.has_python_impl and "import GeneratedSpec" not in imports:
        imports.append("import GeneratedSpec")
    if manifest.needs_lean_impl:
        imports.append("import Impl")

    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "-- Add `import Std.WP` / `open Std.WP` / `set_option experimental.vcgen true` when using `vcgen`.",
        "",
    ]
    if py_origin and manifest.has_types:
        lines.append("open GeneratedTypes")
    elif py_origin and not use_idiomatic:
        lines.append("open GeneratedSpec")
    if py_origin and (manifest.has_types or not use_idiomatic):
        lines.append("")
    for t in manifest.targets:
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        call = (
            f"GeneratedSpec.{t.name}_spec {args}".strip()
            if t.impl == "python"
            else f"Impl.{t.name} {args}".strip()
        )
        pre_binder = f" (h_pre : {thm_spec_mod}.{t.name}_pre {args})" if t.has_pre else ""
        if t.uses_spec_post:
            goal = f"{thm_spec_mod}.{t.name}_post {args} ({call})"
        else:
            ref_call = f"{thm_spec_mod}.{t.name}_spec {args}".strip()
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


def _render_domain_pbt_stub(manifest: ProjectManifest) -> str:
    """Create initial agent/user-owned `lean/DomainPBT.lean` (never overwritten once present)."""
    spec_mod = "GeneratedSpec" if manifest.origin == "python" else "Spec"
    imports = ["import SpecCore.PBT", f"import {spec_mod}"]
    lines: list[str] = [
        *imports,
        *(["-- Add `import Impl` once `Impl.lean` is ready."] if manifest.needs_lean_impl else []),
        "",
        "/-!",
        "Domain-specific Lean `Plausible` PBT checks (AGENT / USER-OWNED).",
        "Never overwritten by `verleank sync`. Add custom ADT generators, `checkPropIO`, and",
        "`expectFailsIO` mutant checks to `DomainPBT.checks`; `lean/PBT.lean` runs them",
        "automatically alongside auto-generated checks during `verleank pbt --lean` and `audit`.",
        "-/",
        "",
        "namespace DomainPBT",
        "",
        "open SpecCore.PBT",
        "",
        "def checks : List (IO Bool) := []",
        "",
        "end DomainPBT",
        "",
    ]
    return "\n".join(lines)


def _render_lean_pbt(
    manifest: ProjectManifest,
    *,
    impl_ready: bool,
    include_domain: bool = True,
) -> str:
    py_origin = manifest.origin == "python"
    spec_mod = "GeneratedSpec" if py_origin else "Spec"
    lean_impl_ready = impl_ready and manifest.needs_lean_impl
    imports = ["import SpecCore.PBT", f"import {spec_mod}"]
    if lean_impl_ready:
        imports.append("import Impl")
    if include_domain:
        imports.append("import DomainPBT")

    lines: list[str] = [
        AUTOGEN_LEAN_HEADER,
        *imports,
        "",
        "open SpecCore.PBT",
        "",
    ]

    # Provide local Decidable instances for decidable pre/post `def`s in Lean 4.36.0
    for t in manifest.targets:
        if not _is_plausible_compatible(t):
            continue
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if t.has_pre and t.pre_decidable:
            lines.append(
                f"local instance {binders} : Decidable ({spec_mod}.{t.name}_pre {args}) := by"
            )
            lines.append(f"  first | infer_instance | (unfold {spec_mod}.{t.name}_pre; infer_instance)")
            lines.append("")
        if t.contract == "bool" and t.has_post:
            lines.append(
                f"local instance {binders} (res : {t.lean_ret_type}) : "
                f"Decidable ({spec_mod}.{t.name}_post {args} res) := by"
            )
            lines.append(f"  first | infer_instance | (unfold {spec_mod}.{t.name}_post; infer_instance)")
            lines.append("")

    lines.append("def main : IO Unit := do")

    checks: list[str] = []
    for t in manifest.targets:
        if not _is_plausible_compatible(t):
            continue
        if t.has_pre and not t.pre_decidable:
            continue
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if t.impl == "python":
            call = f"GeneratedSpec.{t.name}_spec {args}"
            if t.contract == "bool" and t.has_post:
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {spec_mod}.{t.name}_post {args} ({call}))"
                    if t.has_pre
                    else f"(∀ {binders}, {spec_mod}.{t.name}_post {args} ({call}))"
                )
                checks.append(
                    f'    checkPropIO "{t.name}: Python impl satisfies {spec_mod}_post"\n      {prop}'
                )
        elif lean_impl_ready:
            call = f"Impl.{t.name} {args}"
            if t.body == "executable":
                ref_call = f"{spec_mod}.{t.name}_spec {args}"
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {call} = {ref_call})"
                    if t.has_pre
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
            elif not py_origin and t.oracle is not None and t.pbt_relation == "exact":
                ora_call = f"{spec_mod}.{t.oracle}_spec {args}"
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {call} = {ora_call})"
                    if t.has_pre
                    else f"(∀ {binders}, {call} = {ora_call})"
                )
                checks.append(
                    f'    checkPropIO "{t.name}: Impl matches oracle {t.oracle}"\n      {prop}'
                )
        else:
            # Step 0 (before Impl is written): fuzz executable Lean spec against decidable post
            lean_ora = (t.name if t.body == "executable" else None) if py_origin else t.effective_oracle
            if lean_ora is not None and t.contract == "bool" and t.has_post:
                ora_call = f"{spec_mod}.{lean_ora}_spec {args}"
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {spec_mod}.{t.name}_post {args} ({ora_call}))"
                    if t.has_pre
                    else f"(∀ {binders}, {spec_mod}.{t.name}_post {args} ({ora_call}))"
                )
                checks.append(
                    f'    checkPropIO "Step 0 ({t.name}): {lean_ora} satisfies {spec_mod}_post"\n      {prop}'
                )

    if checks:
        lines.append("  let autoChecks : List (IO Bool) := [")
        lines.append(",\n".join(checks))
        lines.append("  ]")
    else:
        lines.append("  let autoChecks : List (IO Bool) := []")

    if include_domain:
        lines.append("  let allChecks := autoChecks ++ DomainPBT.checks")
    else:
        lines.append("  let allChecks := autoChecks")
    lines.extend(
        [
            "  if allChecks.isEmpty then",
            '    IO.println "PBT Summary: 0 checks (add custom Plausible checks in `lean/DomainPBT.lean`)."',
            "  else",
            "    runSuite allChecks",
            "",
        ]
    )
    return "\n".join(lines)


def _render_python_pbt(manifest: ProjectManifest) -> str:
    """Generate idiomatic `@given(...)` Hypothesis PBT suite in `pbt/test_spec_pbt.py`."""
    pkg = manifest.safe_pkg_name
    lines: list[str] = [
        AUTOGEN_PY_HEADER,
        '"""Auto-generated idiomatic Hypothesis PBT suite for `spec/spec.py` and compiled FFI `.so`.',
        "",
        "Managed by `verleank sync`. Put domain-specific PBT, edge cases, and mutant checks in a",
        "separate file `pbt/test_domain_pbt.py` (automatically discovered by `verleank pbt` / `audit`).",
        '"""',
        "",
        "from __future__ import annotations",
        "",
        "import copy",
        "import importlib.util",
        "import os",
        "import sys",
        "from collections.abc import Callable",
        "from pathlib import Path",
        "from types import ModuleType",
        "from typing import Any",
        "",
        "import pytest",
        "from hypothesis import HealthCheck, assume, given, settings",
        "",
        "from pyspec.decorators import get_metadata",
        "from pyspec.logic import Prop",
        "from verleank.pbt import strategies_for_function",
        "",
        "PROJECT_DIR = Path(__file__).resolve().parent.parent",
        "SPEC_PATH = PROJECT_DIR / 'spec' / 'spec.py'",
        f"NATIVE_WRAPPER = PROJECT_DIR / 'dist' / '{pkg}_ffi.py'",
        "_SETTINGS = settings(",
        "    max_examples=80,",
        "    derandomize=True,",
        "    database=None,",
        "    deadline=None,",
        "    suppress_health_check=[HealthCheck.filter_too_much, HealthCheck.too_slow],",
        ")",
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
        f"SPEC_MOD = _load_module(SPEC_PATH, '_verleank_spec_{pkg}')",
        "_NATIVE_MOD: ModuleType | None = None",
        "",
        "",
        "def _native_fn(name: str) -> Callable[..., Any]:",
        "    global _NATIVE_MOD",
        "    if _NATIVE_MOD is None:",
        f"        _NATIVE_MOD = _load_module(NATIVE_WRAPPER, '_verleank_native_{pkg}')",
        "        if hasattr(_NATIVE_MOD, 'use_types'):",
        "            _NATIVE_MOD.use_types(SPEC_MOD)",
        "    return getattr(_NATIVE_MOD, name)",
        "",
        "",
        "def _assume_requires(spec_fn: Callable[..., Any], args: tuple[Any, ...]) -> None:",
        "    for clause in get_metadata(spec_fn).requires:",
        "        verdict = clause.predicate(*copy.deepcopy(args))",
        "        if isinstance(verdict, Prop):",
        "            continue",
        "        assume(bool(verdict))",
        "",
        "",
        "def _assert_ensures(",
        "    spec_fn: Callable[..., Any], args: tuple[Any, ...], res: Any, *, allow_prop: bool",
        ") -> None:",
        "    for idx, clause in enumerate(get_metadata(spec_fn).ensures):",
        "        verdict = clause.predicate(*copy.deepcopy(args), res)",
        "        if isinstance(verdict, Prop):",
        "            assert allow_prop, f'Unexpected non-executable Prop clause #{idx} in bool contract'",
        "            continue",
        "        label = clause.label or f'ensures[{idx}]'",
        "        assert bool(verdict), f'@ensures `{label}` failed for args={args!r}, result={res!r}'",
        "",
        "",
        "def _status_tag(value: object) -> object:",
        "    if isinstance(value, bool) or value is None:",
        "        return value",
        "    if isinstance(value, list):",
        "        return (len(value) > 0, value[0] if value else None)",
        "    return type(value)",
        "",
        "",
        "def _ffi_disabled() -> bool:",
        "    return (not NATIVE_WRAPPER.exists()) or os.environ.get('VERLEANK_TEST_FFI', '1') == '0'",
        "",
    ]

    for t in manifest.targets:
        ora = t.effective_oracle
        pnames = [p for p, _ in t.params]
        param_sig = ", ".join(f"{p}: Any" for p in pnames)
        args_tuple = f"({pnames[0]},)" if len(pnames) == 1 else f"({', '.join(pnames)})"
        allow_prop = "True" if t.contract == "prop" else "False"

        if t.impl == "python" and t.oracle is not None:
            strat_call = f"strategies_for_function(SPEC_MOD.{t.name}, fallback_fn=SPEC_MOD.{t.oracle})"
            lines.append("")
            if pnames:
                lines.append("@_SETTINGS")
                lines.append(f"@given(**{strat_call})")
            lines.append(f"def test_step0_{t.name}_pbt({param_sig}) -> None:")
            lines.append(f"    args = {args_tuple}")
            lines.append(f"    _assume_requires(SPEC_MOD.{t.name}, args)")
            lines.append(f"    res = SPEC_MOD.{t.name}(*copy.deepcopy(args))")
            lines.append(f"    expected = SPEC_MOD.{t.oracle}(*copy.deepcopy(args))")
            lines.append(f"    _assert_ensures(SPEC_MOD.{t.name}, args, res, allow_prop={allow_prop})")
            lines.append(f"    _assert_ensures(SPEC_MOD.{t.name}, args, expected, allow_prop={allow_prop})")
            if t.pbt_relation == "exact":
                lines.append(
                    "    assert res == expected, f'oracle mismatch for args={args!r}: py={res!r}, oracle={expected!r}'"
                )
            else:
                lines.append(
                    "    assert _status_tag(res) == _status_tag(expected), "
                    "f'status mismatch for args={args!r}: py={res!r}, oracle={expected!r}'"
                )
        elif ora is not None:
            strat_call = (
                f"strategies_for_function(SPEC_MOD.{ora}, fallback_fn=SPEC_MOD.{t.name})"
                if ora != t.name
                else f"strategies_for_function(SPEC_MOD.{t.name})"
            )
            lines.append("")
            if pnames:
                lines.append("@_SETTINGS")
                lines.append(f"@given(**{strat_call})")
            lines.append(f"def test_step0_{t.name}_pbt({param_sig}) -> None:")
            lines.append(f"    args = {args_tuple}")
            lines.append(f"    _assume_requires(SPEC_MOD.{t.name}, args)")
            lines.append(f"    res = SPEC_MOD.{ora}(*copy.deepcopy(args))")
            lines.append(f"    _assert_ensures(SPEC_MOD.{t.name}, args, res, allow_prop={allow_prop})")
        else:
            lines.extend(
                [
                    "",
                    f"def test_step0_{t.name}_contract_metadata() -> None:",
                    f"    meta = get_metadata(SPEC_MOD.{t.name})",
                    f"    assert len(meta.ensures) >= {1 if t.has_post else 0}",
                ]
            )

        if t.ffi:
            lines.append("")
            lines.append(
                "@pytest.mark.skipif(_ffi_disabled(), reason='Native FFI library not built or VERLEANK_TEST_FFI=0')"
            )
            if pnames:
                lines.append("@_SETTINGS")
                lines.append(f"@given(**strategies_for_function(SPEC_MOD.{t.name}))")
            lines.append(f"def test_ffi_{t.name}_binary_pbt({param_sig}) -> None:")
            lines.append(f"    native_fn = _native_fn('{t.name}')")
            lines.append(f"    args = {args_tuple}")
            lines.append(f"    _assume_requires(SPEC_MOD.{t.name}, args)")
            lines.append("    got = native_fn(*copy.deepcopy(args))")
            lines.append(
                f"    _assert_ensures(SPEC_MOD.{t.name}, args, got, allow_prop={allow_prop})"
            )
            if ora is not None:
                lines.append(f"    expected = SPEC_MOD.{ora}(*copy.deepcopy(args))")
                if t.pbt_relation == "exact":
                    lines.append(
                        "    assert got == expected, f'FFI mismatch for args={args!r}: native={got!r}, oracle={expected!r}'"
                    )
                else:
                    lines.append(
                        "    assert _status_tag(got) == _status_tag(expected), "
                        "f'status mismatch for args={args!r}: native={got!r}, oracle={expected!r}'"
                    )

    lines.append("")
    return "\n".join(lines)


def _lean_sample_arg(lean_ty: str) -> str | None:
    """Return a runnable Lean literal for simple types, or None for custom ADTs."""
    t = lean_ty.strip()
    mapping = {
        "Int": "3",
        "Nat": "3",
        "Bool": "true",
        "String": '"hello"',
        "Array Int": "#[1, 2, 3]",
        "Array (Int)": "#[1, 2, 3]",
        "Array Nat": "#[1, 2, 3]",
        "Array (Nat)": "#[1, 2, 3]",
        "Array Bool": "#[true, false]",
        "Array (Bool)": "#[true, false]",
    }
    return mapping.get(t)


def _py_sample_arg(py_ty: str) -> str | None:
    """Return a runnable Python literal for simple types, or None for custom ADTs."""
    t = py_ty.strip()
    mapping = {
        "int": "3",
        "nat": "3",
        "bool": "True",
        "str": '"hello"',
        "list[int]": "[1, 2, 3]",
        "list[nat]": "[1, 2, 3]",
        "list[bool]": "[True, False]",
    }
    return mapping.get(t)


def _render_lean_sandbox(manifest: ProjectManifest, *, impl_ready: bool) -> str:
    """Generate an interactive Lean 4 playground (`lean/Sandbox.lean`) importing verified `Impl`."""
    py_origin = manifest.origin == "python"
    spec_mod = "GeneratedSpec" if py_origin else "Spec"
    lean_impl_ready = impl_ready and manifest.needs_lean_impl
    imports = [f"import {spec_mod}"]
    if lean_impl_ready:
        imports.append("import Impl")

    lines: list[str] = [
        AUTOGEN_LEAN_HEADER,
        *imports,
        "",
        "/-!",
        f"Interactive Lean 4 sandbox for `{manifest.name}`.",
        "Open in VS Code (Lean InfoView) or run from the project directory:",
        "  cd lean && lake env lean Sandbox.lean",
        "Remove the `-- verleank:autogen` header on line 1 to preserve your edits on `verleank sync`.",
        "Note: `Sandbox.lean` is excluded from `verleank audit` so you can freely experiment with `#eval`.",
        "-/",
        "",
    ]
    if manifest.origin == "python":
        if manifest.has_types:
            lines.append("open GeneratedTypes")
        lines.append("open GeneratedSpec")
    else:
        lines.append("open Spec")
    lines.append("")

    for t in manifest.targets:
        sample_args = [_lean_sample_arg(ty) for _, ty in t.lean_params]
        param_desc = ", ".join(f"{n} : {ty}" for n, ty in t.lean_params)
        lines.append(f"-- Target `{t.name}` ({param_desc}) -> {t.lean_ret_type}")
        lean_ora = (t.name if t.body == "executable" else None) if py_origin else t.effective_oracle
        if all(a is not None for a in sample_args):
            args_s = " ".join(str(a) for a in sample_args)
            if t.impl == "python":
                lines.append(f"#eval {spec_mod}.{t.name}_spec {args_s}")
            else:
                if lean_impl_ready:
                    lines.append(f"#eval Impl.{t.name} {args_s}")
                else:
                    lines.append(f"-- #eval Impl.{t.name} {args_s}  -- uncomment once Impl.lean is ready")
                if lean_ora is not None:
                    lines.append(f"#eval {spec_mod}.{lean_ora}_spec {args_s}")
        else:
            placeholders = " ".join(f"<{n}>" for n, _ in t.lean_params)
            if t.impl == "python":
                lines.append(f"-- #eval {spec_mod}.{t.name}_spec {placeholders}")
            else:
                if lean_impl_ready:
                    lines.append(f"-- #eval Impl.{t.name} {placeholders}")
                else:
                    lines.append(f"-- #eval Impl.{t.name} {placeholders}  -- uncomment once Impl.lean is ready")
                if lean_ora is not None:
                    lines.append(f"-- #eval {spec_mod}.{lean_ora}_spec {placeholders}")
        lines.append("")

    return "\n".join(lines)


def _render_python_sandbox(manifest: ProjectManifest) -> str:
    """Generate an interactive Python playground (`sandbox.py`) importing spec, oracle & FFI `.so`."""
    pkg = manifest.safe_pkg_name
    py_origin = manifest.origin == "python"
    ffi_targets = [t for t in manifest.targets if t.ffi]

    lines: list[str] = [
        AUTOGEN_PY_HEADER,
        f'"""Interactive Python sandbox for `{manifest.name}` (`verleank`).',
        "",
        "Run directly or drop into an interactive REPL with everything pre-loaded:",
        "  uv run python <project>/sandbox.py",
        "  uv run python -i <project>/sandbox.py",
        "",
        "Remove the `# verleank:autogen` header on line 1 to preserve your edits on `verleank sync`.",
        '"""',
        "",
        "from __future__ import annotations",
        "",
        "import importlib.util",
        "import sys",
        "from pathlib import Path",
        "from types import ModuleType",
        "",
        "PROJECT_DIR = Path(__file__).resolve().parent",
        f"VERLEANK_CORE_PY_DIR = Path({str((REPO_ROOT / 'core' / 'python').resolve())!r})",
        f"VERLEANK_CLI_DIR = Path({str((REPO_ROOT / 'cli').resolve())!r})",
        "for _p in (VERLEANK_CORE_PY_DIR, VERLEANK_CLI_DIR):",
        "    if _p.is_dir() and str(_p) not in sys.path:",
        "        sys.path.insert(0, str(_p))",
        "",
        "",
        "def _load_optional(path: Path, mod_name: str) -> ModuleType | None:",
        "    if not path.exists():",
        "        return None",
        "    spec = importlib.util.spec_from_file_location(mod_name, path)",
        "    if spec is None or spec.loader is None:",
        "        return None",
        "    mod = importlib.util.module_from_spec(spec)",
        "    sys.modules[mod_name] = mod",
        "    spec.loader.exec_module(mod)",
        "    return mod",
        "",
        "",
        f"spec_mod = _load_optional(PROJECT_DIR / 'spec' / 'spec.py', '_verleank_sandbox_spec_{pkg}')",
        f"ffi_mod = _load_optional(PROJECT_DIR / 'dist' / '{pkg}_ffi.py', '_verleank_sandbox_ffi_{pkg}')",
        "if spec_mod is not None and ffi_mod is not None and hasattr(ffi_mod, 'use_types'):",
        "    ffi_mod.use_types(spec_mod)",
        "",
    ]

    # Bind available executable targets & oracles as convenient top-level names
    exported_py: list[str] = []
    if py_origin:
        for t in manifest.targets:
            if t.body == "executable" and t.name not in exported_py:
                exported_py.append(t.name)
            if t.oracle is not None and t.oracle not in exported_py:
                exported_py.append(t.oracle)
        for fn_name in exported_py:
            lines.append(
                f"{fn_name} = getattr(spec_mod, '{fn_name}', None) if spec_mod is not None else None"
            )
    if ffi_targets:
        for t in ffi_targets:
            lines.append(
                f"ffi_{t.name} = getattr(ffi_mod, '{t.name}', None) if ffi_mod is not None else None"
            )

    lines.extend(
        [
            "",
            "",
            "def main() -> None:",
            f"    print('=== verleank Sandbox: {manifest.name} ===')",
            "    print('  spec_mod (Python spec/oracle):', 'loaded' if spec_mod is not None else 'not present')",
            "    print('  ffi_mod  (compiled Lean .so) :', 'loaded' if ffi_mod is not None else 'not built yet (run `verleank ffi`)')",
        ]
    )
    if exported_py:
        lines.append(f"    print('  Python callables             :', {', '.join(repr(x) for x in exported_py)})")
    if ffi_targets:
        lines.append(
            f"    print('  Native FFI callables         :', {', '.join(repr('ffi_' + t.name) for t in ffi_targets)})"
        )
    lines.append("")

    for t in manifest.targets:
        sample_args = [_py_sample_arg(ty) for _, ty in t.params]
        can_run = all(a is not None for a in sample_args)
        args_s = ", ".join(str(a) for a in sample_args) if can_run else ", ".join(f"<{n}>" for n, _ in t.params)
        ora = t.effective_oracle
        if py_origin and ora is not None:
            if can_run:
                lines.append(f"    if {ora} is not None:")
                lines.append(f"        print('  [python] {ora}({args_s}) =', {ora}({args_s}))")
            else:
                lines.append(f"    # Example (Python): print({ora}({args_s}))")
        if t.ffi:
            if can_run:
                lines.append(f"    if ffi_{t.name} is not None:")
                lines.append(f"        print('  [ffi]    ffi_{t.name}({args_s}) =', ffi_{t.name}({args_s}))")
            else:
                lines.append(f"    # Example (FFI):    print(ffi_{t.name}({args_s}))")

    lines.extend(["", "", "if __name__ == '__main__':", "    main()", ""])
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
    so_path = cache_dir / extension_filename("verleank_transpiler")
    wrapper_path = cache_dir / "verleank_transpiler_ffi.py"
    shim_path = cache_dir / "verleank_transpiler_shim.c"
    stamp_path = cache_dir / "transpiler_lean.sha256"
    transpiler_lean = repo_lean_dir.resolve() / "FFI" / "Transpiler.lean"
    expected_stamp = sha256_file(transpiler_lean) if transpiler_lean.exists() else ""
    if (
        so_path.exists()
        and wrapper_path.exists()
        and stamp_path.exists()
        and stamp_path.read_text(encoding="utf-8").strip() == expected_stamp
        and "def transpile_module(" in wrapper_path.read_text(encoding="utf-8")
    ):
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
    built = build_native_transpiler(cache_dir, lean_project_dir=repo_lean_dir)
    if expected_stamp:
        stamp_path.write_text(expected_stamp + "\n", encoding="utf-8")
    return built


def init_project(
    project_dir: Path,
    *,
    origin: OriginKind = "python",
    name: str | None = None,
    idiomatic_spec: bool | None = None,
    transpiler: TranspilerMode = "python",
    force: bool = False,
    repo_lean_dir: Path = REPO_LEAN_DIR,
    spec_source: SpecSource | None = None,
    lock_impl: bool = False,
    aeneas_dir: str | None = None,
) -> ProjectManifest:
    """Create a fresh verleank project workspace with clean ownership layout."""
    if origin == "rust":
        # Optional Rust + Aeneas frontend (lazy import keeps Python/Lean workflows independent).
        from verleank.rust_scaffold import init_rust_project

        return init_rust_project(
            project_dir,
            name=name,
            spec_source=spec_source if spec_source is not None else "lean",
            lock_impl=lock_impl,
            aeneas_dir=aeneas_dir,
            force=force,
        )
    if spec_source is not None or lock_impl or aeneas_dir is not None:
        raise ValueError("`--spec`, `--lock-impl`, and `--aeneas-dir` require `--from rust`.")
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
    aeneas_dir: str | None = None,
) -> SyncReport:
    """Analyze user spec, generate locked Lean spec/challenge, PBT scaffolds, locks & prompt."""
    proj_dir = project_dir.resolve()
    existing = load_manifest(proj_dir)
    if existing.is_rust_project:
        from verleank.rust_scaffold import sync_rust_project

        return sync_rust_project(proj_dir, aeneas_dir=aeneas_dir)
    if aeneas_dir is not None:
        raise ValueError("`--aeneas-dir` only applies to Rust + Aeneas projects (`--from rust`).")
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

        # Deterministic verified py2lean generation -> locked GeneratedTypes (if ADTs) + GeneratedSpec (`@oracle` skipped)
        backend = resolve_transpiler_backend(
            transpiler_mode, proj_dir, repo_lean_dir=repo_lean_dir
        )
        split = transpile_file_split(
            spec_py,
            types_namespace="GeneratedTypes",
            spec_namespace="GeneratedSpec",
            run_stage1=run_stage1,
            backend=backend,
        )
        manifest.has_types = split.types_lean is not None
        types_path = lean_dir / "GeneratedTypes.lean"
        if split.types_lean is not None:
            _write_locked(types_path, split.types_lean)
        elif types_path.exists():
            _set_writable(types_path)
            types_path.unlink()
        gen_path = lean_dir / "GeneratedSpec.lean"
        _write_locked(gen_path, split.spec_lean)
    else:
        spec_lean = lean_dir / "Spec.lean"
        analysis = analyze_lean_spec(
            spec_lean,
            project_name=existing.name,
            existing_manifest=existing,
            use_lean=compile_lean,
        )
        manifest = analysis.manifest
        manifest.has_types = False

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
        if manifest.needs_spec_equiv:
            _write_if_missing_or_marker(
                lean_dir / "SpecEquiv.lean", _render_spec_equiv_stub(manifest), PLACEHOLDER_MARKER
            )
        else:
            equiv_stub_path = lean_dir / "SpecEquiv.lean"
            if equiv_stub_path.exists() and has_scaffold_marker(
                equiv_stub_path.read_text(encoding="utf-8"), PLACEHOLDER_MARKER
            ):
                _set_writable(equiv_stub_path)
                equiv_stub_path.unlink()
    if manifest.needs_lean_impl:
        _write_if_missing_or_marker(
            lean_dir / "Impl.lean", _render_impl_stub(manifest), PLACEHOLDER_MARKER
        )
    else:
        impl_stub_path = lean_dir / "Impl.lean"
        if impl_stub_path.exists() and has_scaffold_marker(
            impl_stub_path.read_text(encoding="utf-8"), PLACEHOLDER_MARKER
        ):
            _set_writable(impl_stub_path)
            impl_stub_path.unlink()
    _write_if_missing_or_marker(
        lean_dir / "Proof.lean", _render_proof_stub(manifest), PLACEHOLDER_MARKER
    )

    impl_ready = (
        manifest.needs_lean_impl
        and (lean_dir / "Impl.lean").exists()
        and not has_scaffold_marker((lean_dir / "Impl.lean").read_text(encoding="utf-8"), PLACEHOLDER_MARKER)
    )

    # Generate PBT scaffolds:
    # - `lean/DomainPBT.lean`: agent/user-owned domain checks (created once, never overwritten)
    # - `lean/PBT.lean`: auto-generated runner combining autoChecks ++ DomainPBT.checks
    domain_pbt_path = lean_dir / "DomainPBT.lean"
    if not domain_pbt_path.exists():
        domain_pbt_path.write_text(_render_domain_pbt_stub(manifest), encoding="utf-8")
    _write_if_missing_or_marker(
        lean_dir / "PBT.lean",
        _render_lean_pbt(manifest, impl_ready=impl_ready, include_domain=True),
        AUTOGEN_LEAN_HEADER,
    )
    if manifest.origin == "python":
        _write_if_missing_or_marker(
            proj_dir / "pbt" / "test_spec_pbt.py",
            _render_python_pbt(manifest),
            AUTOGEN_PY_HEADER,
        )

    # Generate interactive Lean & Python playgrounds (non-destructive if user removes autogen header)
    _write_if_missing_or_marker(
        lean_dir / "Sandbox.lean",
        _render_lean_sandbox(manifest, impl_ready=impl_ready),
        AUTOGEN_LEAN_HEADER,
    )
    _write_if_missing_or_marker(
        proj_dir / "sandbox.py",
        _render_python_sandbox(manifest),
        AUTOGEN_PY_HEADER,
    )

    locked_files: dict[str, str] = {
        "lean/Challenge.lean": sha256_file(challenge_path),
        "lean/comparator.json": sha256_file(lean_dir / "comparator.json"),
    }
    if manifest.origin == "python":
        locked_files["spec/spec.py"] = sha256_file(proj_dir / "spec" / "spec.py")
        if manifest.has_types:
            locked_files["lean/GeneratedTypes.lean"] = sha256_file(lean_dir / "GeneratedTypes.lean")
        locked_files["lean/GeneratedSpec.lean"] = sha256_file(lean_dir / "GeneratedSpec.lean")
    else:
        locked_files["lean/Spec.lean"] = sha256_file(lean_dir / "Spec.lean")

    # Preserve any existing FFI build hashes if present
    prev_ffi_hash: str | None = None
    prev_ffi_artifacts: dict[str, str] = {}
    locks_file = locks_path(proj_dir)
    if locks_file.exists():
        try:
            prev_locks = LockState.from_json(locks_file.read_text(encoding="utf-8"))
            prev_ffi_hash = prev_locks.ffi_impl_sha256
            prev_ffi_artifacts = prev_locks.ffi_artifacts
        except (ValueError, KeyError):
            prev_ffi_hash = None
            prev_ffi_artifacts = {}
    save_manifest(proj_dir, manifest)
    save_locks(
        proj_dir,
        LockState(
            files=locked_files,
            ffi_impl_sha256=prev_ffi_hash,
            ffi_artifacts=prev_ffi_artifacts,
        ),
    )

    # Generate manual agent prompt
    prompt_path = write_agent_prompt(proj_dir, manifest)

    # Optionally compile the ground-truth Lean spec immediately when `lake` is available
    lean_checked = False
    lake_bin = shutil.which("lake")
    if compile_lean and lake_bin is not None:
        target_mods: list[str] = []
        if manifest.origin == "python":
            if manifest.has_types:
                target_mods.append("GeneratedTypes")
            target_mods.append("GeneratedSpec")
        else:
            target_mods.append("Spec")
        proc = subprocess.run(
            [lake_bin, "build", *target_mods],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"`lake build {' '.join(target_mods)}` failed during `verleank sync`:\n"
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
