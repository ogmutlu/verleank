"""Project scaffolding (`verleank init`) and spec synchronization (`verleank sync`)."""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import shutil
import stat
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from pyspec import ffi_gen, transpiler_core
from pyspec.ffi_gen import BuiltFFILibrary, extension_filename
from pyspec.transpiler import TranspileBackend, transpile_file_split
from pyspec.transpiler_native import NativeTranspiler, build_native_transpiler
from verleank.analyze import (
    AnalysisResult,
    analyze_lean_spec,
    analyze_python_spec,
    merge_lean_spec_extension,
)
from verleank.manifest import (
    ImplLang,
    LockState,
    ProjectManifest,
    SpecLang,
    SpecMode,
    TargetSpec,
    TranspilerMode,
    load_manifest,
    locks_path,
    manifest_path,
    save_locks,
    save_manifest,
    sha256_file,
    validate_project_config,
)
from verleank.pbt import load_counterexamples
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
@ensures(lambda n, res: res >= 0 and res * res <= n and n < (res + 1) * (res + 1), label="isqrt_bounds")
def isqrt(n: int) -> int:
    """Integer square root: largest non-negative integer `res` with `res^2 <= n < (res + 1)^2`."""
    ...
'''

_STARTER_PYTHON_EXEC_SPEC = '''"""Executable Python implementation for `{name}` (`verleank`, `--impl python`).

Quick reference (run `verleank guide` for the full spec writing guide):
- `@target`                  : marks entrypoint(s) whose transpiled Python body is verified directly.
- `@requires` / `@ensures`   : preconditions & postconditions (`--spec python`).
"""

from __future__ import annotations

from pyspec import ensures, requires, target


@target
@requires(lambda n: n >= 0, label="nonneg")
@ensures(lambda n, res: 2 * res == n * (n + 1), label="tri_sum_formula")
def tri_sum(n: int) -> int:
    """Sum of integers `0 + 1 + ... + n`."""
    total: int = 0
    for i in range(n + 1):
        total = total + i
    return total
'''

_STARTER_PYTHON_IMPL_ONLY_SPEC = '''"""Executable Python implementation for `{name}` (`verleank`, `--spec lean --impl python`).

Edit the executable `@target` function(s) here and specify their ground-truth contracts in
`lean/Spec.lean`, then run `verleank sync` to lock both files.
"""

from __future__ import annotations

from pyspec import target


@target
def tri_sum(n: int) -> int:
    """Sum of integers `0 + 1 + ... + n`."""
    total: int = 0
    for i in range(n + 1):
        total = total + i
    return total
'''

_STARTER_LEAN_SPEC = '''/-!
User ground-truth Lean 4 specification for `{name}` (`verleank`).
Edit this file (add e.g. `import SpecCore.Order` / `import SpecCore.Bag` only if needed),
then run `verleank sync` to lock `Spec.lean`, generate `Challenge.lean`, `PBT.lean`, and
`prompts/agent_task.md`.
You may also add standalone `def <name>_prop (args...) : Prop := ...` obligations.
-/

namespace Spec

def isqrt_pre (_n : Nat) : Prop := True

def isqrt_post (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)

end Spec
'''

_STARTER_EXTEND_ISQRT_LEAN_SPEC = '''/-!
User-owned extended Lean 4 specification for `{name}` (`verleank --spec-mode extend`).
This file is SHA-256 locked by `verleank sync` and imported directly by `Challenge.lean`.
- Strengthen contracts from `spec/spec.py` (only one-way implication in `SpecEquiv.lean` is required).
- Add extra Lean-only targets (`def <extra>_post ... : Prop`) or standalone properties
  (`def <name>_prop ... : Prop`) freely.
-/

namespace Spec

def isqrt_pre (n : Int) : Prop :=
  0 ≤ n

def isqrt_post (n r : Int) : Prop :=
  0 ≤ r ∧ r * r ≤ n ∧ n < (r + 1) * (r + 1)

end Spec
'''

_STARTER_EXTEND_TRISUM_LEAN_SPEC = '''/-!
User-owned Lean 4 specification for `{name}` (`verleank`).
This file is SHA-256 locked by `verleank sync` and imported directly by `Challenge.lean`.
You may also add standalone `def <name>_prop (args...) : Prop := ...` obligations.
-/

namespace Spec

def tri_sum_pre (n : Int) : Prop :=
  0 ≤ n

def tri_sum_post (n r : Int) : Prop :=
  2 * r = n * (n + 1)

end Spec
'''

_STARTER_LOCKED_LEAN_IMPL = '''/-!
User-owned locked Lean 4 implementation for `{name}` (`verleank --lock-impl`).
Edit this file before running `verleank sync` so it is SHA-256 locked and directly imported
by `Challenge.lean`.
-/

namespace Impl

def isqrt (n : {ty}) : {ty} :=
  {body}

end Impl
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
    uses_py = manifest.uses_python_files
    use_spec = manifest.uses_spec_lean
    use_spec_equiv = (
        manifest.effective_spec_mode in ("idiomatic", "extend")
        and (not manifest.targets or manifest.needs_spec_equiv)
    )

    # Keep `defaultTargets` scoped to the proof root(s) so `lake build` compiles everything
    # `Proof` / `SpecEquiv` actually depend on without building unused libraries.
    default_targets: list[str] = ["SpecEquiv", "Proof"] if use_spec_equiv else ["Proof"]
    libs: list[str] = []
    if uses_py:
        if manifest.has_types:
            libs.append("GeneratedTypes")
        libs.append("GeneratedSpec")
    if use_spec:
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
    uses_py = manifest.uses_python_files
    use_idiomatic = manifest.is_idiomatic
    locked_spec = manifest.has_user_locked_spec_lean
    lean_impl_targets = [t for t in manifest.targets if t.impl == "lean"]
    lock_lean_impl = manifest.lock_impl and bool(lean_impl_targets)

    imports: list[str] = []
    if uses_py and manifest.has_types:
        imports.append("import GeneratedTypes")
    if uses_py:
        imports.append("import GeneratedSpec")
    if locked_spec:
        imports.append("import Spec")
    if lock_lean_impl:
        imports.append("import Impl")

    lines: list[str] = [
        *imports,
        "",
        "/-! LOCKED Challenge obligations generated by `verleank sync`. Do NOT edit. -/",
        "",
    ]
    if uses_py and manifest.has_types:
        lines.append("open GeneratedTypes")
    if uses_py:
        lines.append("open GeneratedSpec")
        lines.append("")

    def_names: list[str] = []
    theorem_names: list[str] = []

    if use_idiomatic:
        # Agent-authored `Spec.lean` cannot be imported into Challenge (prevents instance/notation hijacking).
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

    if lean_impl_targets and not lock_lean_impl:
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
        mode = manifest.effective_spec_mode
        lines.append("namespace SpecEquiv")
        lines.append("")
        for t in manifest.targets:
            if not t.has_spec_equiv_for(mode):
                continue
            binders = _lean_binders(t.lean_params)
            args = _lean_args(t.lean_params)
            if mode == "extend":
                if t.source_has_pre:
                    thm_pre = f"{t.name}_pre_implies"
                    theorem_names.append(f"SpecEquiv.{thm_pre}")
                    lines.append(f"theorem {thm_pre} {binders} :")
                    lines.append(
                        f"    GeneratedSpec.{t.name}_pre {args} → Spec.{t.name}_pre {args} := by"
                    )
                    lines.append("  sorry")
                    lines.append("")
                if t.source_has_pre:
                    pre_binder = f" (h_pre : GeneratedSpec.{t.name}_pre {args})"
                elif t.has_pre:
                    pre_binder = f" (h_pre : Spec.{t.name}_pre {args})"
                else:
                    pre_binder = ""
                if t.source_has_post:
                    thm_post = f"{t.name}_post_implies"
                    theorem_names.append(f"SpecEquiv.{thm_post}")
                    lines.append(
                        f"theorem {thm_post} {binders} (res : {t.lean_ret_type}){pre_binder} :"
                    )
                    lines.append(
                        f"    Spec.{t.name}_post {args} res → GeneratedSpec.{t.name}_post {args} res := by"
                    )
                    lines.append("  sorry")
                    lines.append("")
                elif t.body == "executable" and t.impl != "python":
                    thm_post = f"{t.name}_post_implies"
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
                pre_binder = (
                    f" (h_pre : GeneratedSpec.{t.name}_pre {args})" if t.has_pre else ""
                )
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

    thm_spec_mod = "Spec" if manifest.uses_spec_lean else "GeneratedSpec"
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

    for p in manifest.props:
        p_binders = _lean_binders(p.lean_params)
        p_args = _lean_args(p.lean_params)
        p_goal = f"Spec.{p.name} {p_args}".strip()
        theorem_names.append(p.name)
        head = f"theorem {p.name} {p_binders}".rstrip()
        lines.append(f"{head} :")
        lines.append(f"    {p_goal} := by")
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
            lines.append(f"def {t.name}_pre {sig} := sorry")
            lines.append("")
        if t.uses_spec_post:
            post_binders = f"{binders} (res : {t.lean_ret_type})".strip()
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
    mode = manifest.effective_spec_mode
    header_doc = (
        "One-way Hoare-consequence implication (`→`) proofs from locked `Spec` to locked `GeneratedSpec`."
        if mode == "extend"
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
        if not t.has_spec_equiv_for(mode):
            continue
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if mode == "extend":
            if t.source_has_pre:
                lines.append(f"theorem {t.name}_pre_implies {binders} :")
                lines.append(
                    f"    GeneratedSpec.{t.name}_pre {args} → Spec.{t.name}_pre {args} := by"
                )
                lines.append("  sorry")
                lines.append("")
            if t.source_has_pre:
                pre_hyp = f" (h_pre : GeneratedSpec.{t.name}_pre {args})"
            elif t.has_pre:
                pre_hyp = f" (h_pre : Spec.{t.name}_pre {args})"
            else:
                pre_hyp = ""
            if t.source_has_post:
                lines.append(
                    f"theorem {t.name}_post_implies {binders} (res : {t.lean_ret_type}){pre_hyp} :"
                )
                lines.append(
                    f"    Spec.{t.name}_post {args} res → GeneratedSpec.{t.name}_post {args} res := by"
                )
                lines.append("  sorry")
                lines.append("")
            elif t.body == "executable" and t.impl != "python":
                lines.append(
                    f"theorem {t.name}_post_implies {binders} (res : {t.lean_ret_type}){pre_hyp} :"
                )
                lines.append(
                    f"    Spec.{t.name}_post {args} res → res = GeneratedSpec.{t.name}_spec {args} := by"
                )
                lines.append("  sorry")
                lines.append("")
        else:
            pre_hyp = f" (h_pre : GeneratedSpec.{t.name}_pre {args})" if t.has_pre else ""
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
    spec_mod = "Spec" if manifest.uses_spec_lean else "GeneratedSpec"
    imports = [f"import {spec_mod}"]
    if manifest.uses_python_files and manifest.has_types and "import GeneratedTypes" not in imports:
        imports.insert(0, "import GeneratedTypes")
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
    if manifest.uses_python_files and manifest.has_types:
        lines.append("open GeneratedTypes")
    elif manifest.uses_python_files and not manifest.uses_spec_lean:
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
    uses_py = manifest.uses_python_files
    thm_spec_mod = "Spec" if manifest.uses_spec_lean else "GeneratedSpec"
    imports = [f"import {thm_spec_mod}"]
    if manifest.needs_spec_equiv:
        imports.append("import SpecEquiv")
    if uses_py and manifest.has_python_impl and "import GeneratedSpec" not in imports:
        imports.append("import GeneratedSpec")
    if uses_py and manifest.has_types and "import GeneratedTypes" not in imports:
        imports.insert(0, "import GeneratedTypes")
    if manifest.needs_lean_impl:
        imports.append("import Impl")

    lines: list[str] = [
        PLACEHOLDER_MARKER,
        *imports,
        "-- Add `import Std.WP` / `open Std.WP` / `set_option experimental.vcgen true` when using `vcgen`.",
        "",
    ]
    if uses_py and manifest.has_types:
        lines.append("open GeneratedTypes")
    elif uses_py and not manifest.uses_spec_lean:
        lines.append("open GeneratedSpec")
    if uses_py and (manifest.has_types or not manifest.uses_spec_lean):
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
    for p in manifest.props:
        p_binders = _lean_binders(p.lean_params)
        p_args = _lean_args(p.lean_params)
        p_goal = f"Spec.{p.name} {p_args}".strip()
        head = f"theorem {p.name} {p_binders}".rstrip()
        lines.append(f"{head} :")
        lines.append(f"    {p_goal} := by")
        lines.append("  sorry")
        lines.append("")
    return "\n".join(lines)


def _is_plausible_compatible(t: TargetSpec) -> bool:
    if not t.lean_params or len(t.lean_params) > 4:
        return False
    return all(ty.strip() in _PLAUSIBLE_SIMPLE_TYPES for _, ty in t.lean_params)


def _render_domain_pbt_stub(manifest: ProjectManifest) -> str:
    """Create initial agent/user-owned `lean/DomainPBT.lean` (never overwritten once present)."""
    imports = ["import SpecCore.PBT"]
    if manifest.uses_python_files:
        imports.append("import GeneratedSpec")
    if manifest.has_user_locked_spec_lean:
        imports.append("import Spec")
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


def _lean_pbt_contract_mod(manifest: ProjectManifest, t: TargetSpec) -> str:
    """Return the locked Lean spec module to use for Plausible PBT on target `t`."""
    if manifest.spec_lang == "lean" or t.lean_only:
        return "Spec"
    if manifest.is_extend and not t.source_has_post and t.has_post and t.impl == "python":
        return "Spec"
    return "GeneratedSpec"


def _render_lean_pbt(
    manifest: ProjectManifest,
    *,
    impl_ready: bool,
    include_domain: bool = True,
) -> str:
    lean_impl_ready = impl_ready and manifest.needs_lean_impl
    contract_mods = {_lean_pbt_contract_mod(manifest, t) for t in manifest.targets}
    imports = ["import SpecCore.PBT"]
    if manifest.uses_python_files:
        imports.append("import GeneratedSpec")
    if manifest.has_user_locked_spec_lean or "Spec" in contract_mods:
        imports.append("import Spec")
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
        spec_mod = _lean_pbt_contract_mod(manifest, t)
        t_has_pre = t.source_has_pre if spec_mod == "GeneratedSpec" else t.has_pre
        t_has_post = t.source_has_post if spec_mod == "GeneratedSpec" else t.has_post
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if t_has_pre and t.pre_decidable:
            lines.append(
                f"local instance {binders} : Decidable ({spec_mod}.{t.name}_pre {args}) := by"
            )
            lines.append(f"  first | infer_instance | (unfold {spec_mod}.{t.name}_pre; infer_instance)")
            lines.append("")
        if t.contract == "bool" and t_has_post:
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
        spec_mod = _lean_pbt_contract_mod(manifest, t)
        t_has_pre = t.source_has_pre if spec_mod == "GeneratedSpec" else t.has_pre
        t_has_post = t.source_has_post if spec_mod == "GeneratedSpec" else t.has_post
        if t_has_pre and not t.pre_decidable:
            continue
        binders = _lean_binders(t.lean_params)
        args = _lean_args(t.lean_params)
        if t.impl == "python":
            call = f"GeneratedSpec.{t.name}_spec {args}"
            if t.contract == "bool" and t_has_post:
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {spec_mod}.{t.name}_post {args} ({call}))"
                    if t_has_pre
                    else f"(∀ {binders}, {spec_mod}.{t.name}_post {args} ({call}))"
                )
                checks.append(
                    f'    checkPropIO "{t.name}: Python impl satisfies {spec_mod}_post"\n      {prop}'
                )
        elif lean_impl_ready:
            call = f"Impl.{t.name} {args}"
            if t.body == "executable":
                ref_mod = "GeneratedSpec" if (manifest.uses_python_files and not t.lean_only) else "Spec"
                ref_call = f"{ref_mod}.{t.name}_spec {args}"
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {call} = {ref_call})"
                    if t_has_pre
                    else f"(∀ {binders}, {call} = {ref_call})"
                )
                checks.append(f'    checkPropIO "{t.name}: Impl refines {ref_mod}"\n      {prop}')
            elif t.contract == "bool" and t_has_post:
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {spec_mod}.{t.name}_post {args} ({call}))"
                    if t_has_pre
                    else f"(∀ {binders}, {spec_mod}.{t.name}_post {args} ({call}))"
                )
                checks.append(f'    checkPropIO "{t.name}: Impl satisfies {spec_mod}_post"\n      {prop}')
            elif spec_mod == "Spec" and t.oracle is not None and t.pbt_relation == "exact":
                ora_call = f"Spec.{t.oracle}_spec {args}"
                prop = (
                    f"(∀ {binders}, Spec.{t.name}_pre {args} → {call} = {ora_call})"
                    if t_has_pre
                    else f"(∀ {binders}, {call} = {ora_call})"
                )
                checks.append(
                    f'    checkPropIO "{t.name}: Impl matches oracle {t.oracle}"\n      {prop}'
                )
        else:
            # Step 0 (before Impl is written): fuzz executable Lean spec against decidable post
            lean_ora = (
                (t.name if t.body == "executable" else None)
                if spec_mod == "GeneratedSpec"
                else t.effective_oracle
            )
            if lean_ora is not None and t.contract == "bool" and t_has_post:
                ora_call = f"{spec_mod}.{lean_ora}_spec {args}"
                prop = (
                    f"(∀ {binders}, {spec_mod}.{t.name}_pre {args} → {spec_mod}.{t.name}_post {args} ({ora_call}))"
                    if t_has_pre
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
    """Generate a clean, readable Hypothesis PBT suite in `pbt/test_spec_pbt.py`."""
    pkg = manifest.safe_pkg_name
    py_targets = [t for t in manifest.targets if not t.lean_only]
    has_ffi = any(t.ffi for t in py_targets)
    uses_step0_oracle = any(
        (t.impl == "python" and t.oracle is not None) or (t.effective_oracle is not None)
        for t in py_targets
    )
    uses_metadata = any(
        not (t.impl == "python" and t.oracle is not None) and t.effective_oracle is None
        for t in py_targets
    )
    uses_given = any(
        bool(t.params)
        and (
            t.ffi
            or (t.impl == "python" and t.oracle is not None)
            or (t.effective_oracle is not None)
        )
        for t in py_targets
    )
    uses_rust_ffi_given = manifest.is_rust_project and any(
        t.ffi and bool(t.params) for t in py_targets
    )
    uses_strategies_for_fn = any(
        bool(t.params)
        and (
            (t.impl == "python" and t.oracle is not None)
            or (t.effective_oracle is not None)
            or (t.ffi and not manifest.is_rust_project)
        )
        for t in py_targets
    )

    pbt_imports = ["load_spec_module"]
    if uses_given:
        pbt_imports.append("DEFAULT_PBT_SETTINGS")
    if uses_step0_oracle or has_ffi:
        pbt_imports.extend(["assume_requires", "check_result"])
    if uses_rust_ffi_given:
        pbt_imports.extend(["ffi_strategy", "unpack_args"])
    if has_ffi:
        pbt_imports.append("replay_counterexamples")
    if uses_strategies_for_fn:
        pbt_imports.append("strategies_for_function")
    pbt_imports = sorted(set(pbt_imports))

    lines: list[str] = [
        AUTOGEN_PY_HEADER,
        f'"""Auto-generated Hypothesis PBT suite for `{manifest.name}` (`spec/spec.py` and FFI drop-in).',
        "",
        "Managed by `verleank sync`. Put hand-written edge cases and domain tests in",
        "`pbt/test_domain_pbt.py` (automatically discovered by `verleank pbt` / `audit`).",
        '"""',
        "",
        "from __future__ import annotations",
        "",
    ]
    if uses_step0_oracle:
        lines.append("import copy")
    if has_ffi:
        lines.extend(["import os", "import sys"])
    lines.extend(["from pathlib import Path", "from typing import Any", ""])
    if has_ffi:
        lines.append("import pytest")
    if uses_given:
        lines.append("from hypothesis import given")
    if has_ffi or uses_given:
        lines.append("")
    if uses_metadata:
        lines.append("from pyspec.decorators import get_metadata")
    lines.append("from verleank.pbt import (")
    for imp in pbt_imports:
        lines.append(f"    {imp},")
    lines.extend(
        [
            ")",
            "",
            "PROJECT_DIR = Path(__file__).resolve().parent.parent",
            f'spec = load_spec_module(PROJECT_DIR, "{pkg}")',
        ]
    )

    if has_ffi:
        lines.extend(
            [
                "",
                f'_FFI_PATH = PROJECT_DIR / "dist" / "{pkg}_ffi.py"',
                '_USE_FFI = _FFI_PATH.exists() and os.environ.get("VERLEANK_TEST_FFI", "1") != "0"',
                "verified: Any = None",
                "if _USE_FFI:",
                '    sys.path.insert(0, str(PROJECT_DIR / "dist"))',
                f"    import {pkg}_ffi as verified",
                "",
                '    if hasattr(verified, "use_types"):',
                "        verified.use_types(spec)",
                "",
                "_SKIP_FFI = pytest.mark.skipif(",
                "    verified is None,",
                '    reason="Native FFI library not built (`verleank ffi`) or VERLEANK_TEST_FFI=0",',
                ")",
            ]
        )

    def _check_kwargs(
        *,
        allow_prop: bool,
        oracle: str | None = None,
        relation: str = "exact",
        check_oracle_ensures: bool = False,
    ) -> str:
        kw: list[str] = []
        if allow_prop:
            kw.append("allow_prop=True")
        if oracle is not None:
            kw.append(f"oracle=spec.{oracle}")
            if relation != "exact":
                kw.append(f'relation="{relation}"')
            if check_oracle_ensures:
                kw.append("check_oracle_ensures=True")
        return (", " + ", ".join(kw)) if kw else ""

    for t in py_targets:
        ora = t.effective_oracle
        pnames = (
            [p for p, _ in t.spec_lean_params]
            if (manifest.is_rust_project and t.spec_lean_params)
            else [p for p, _ in t.params]
        )
        param_sig = ", ".join(f"{p}: Any" for p in pnames)
        call_args = ", ".join(pnames)
        args_tuple = (
            "()"
            if not pnames
            else (f"({pnames[0]},)" if len(pnames) == 1 else f"({call_args})")
        )
        args_var = "_args" if "args" in pnames else "args"
        got_var = "_got" if "got" in pnames else "got"
        allow_prop = t.contract == "prop"

        if t.impl == "python" and t.oracle is not None:
            strat_call = f"strategies_for_function(spec.{t.name}, fallback_fn=spec.{t.oracle})"
            lines.append("")
            if pnames:
                lines.append("@DEFAULT_PBT_SETTINGS")
                lines.append(f"@given(**{strat_call})")
            lines.append(f"def test_step0_{t.name}_pbt({param_sig}) -> None:")
            lines.append(f"    {args_var} = {args_tuple}")
            lines.append(f"    assume_requires(spec.{t.name}, {args_var})")
            lines.append(f"    {got_var} = spec.{t.name}(*copy.deepcopy({args_var}))")
            ck = _check_kwargs(
                allow_prop=allow_prop,
                oracle=t.oracle,
                relation=t.pbt_relation,
                check_oracle_ensures=True,
            )
            lines.append(f"    check_result(spec.{t.name}, {args_var}, {got_var}{ck})")
        elif ora is not None:
            strat_call = (
                f"strategies_for_function(spec.{ora}, fallback_fn=spec.{t.name})"
                if ora != t.name
                else f"strategies_for_function(spec.{t.name})"
            )
            lines.append("")
            if pnames:
                lines.append("@DEFAULT_PBT_SETTINGS")
                lines.append(f"@given(**{strat_call})")
            lines.append(f"def test_step0_{t.name}_pbt({param_sig}) -> None:")
            lines.append(f"    {args_var} = {args_tuple}")
            lines.append(f"    assume_requires(spec.{t.name}, {args_var})")
            lines.append(f"    {got_var} = spec.{ora}(*copy.deepcopy({args_var}))")
            ck = _check_kwargs(allow_prop=allow_prop)
            lines.append(f"    check_result(spec.{t.name}, {args_var}, {got_var}{ck})")
        else:
            lines.extend(
                [
                    "",
                    f"def test_step0_{t.name}_contract_metadata() -> None:",
                    f"    assert len(get_metadata(spec.{t.name}).ensures) >= {1 if t.source_has_post else 0}",
                ]
            )

        if t.ffi:
            ck_ffi = _check_kwargs(
                allow_prop=allow_prop,
                oracle=ora,
                relation=t.pbt_relation,
            )
            lines.append("")
            lines.append("@_SKIP_FFI")
            if manifest.is_rust_project and pnames:
                pnames_lit = ", ".join(repr(p) for p in pnames)
                if len(pnames) == 1:
                    pnames_lit += ","
                unpack_lhs = f"{pnames[0]}," if len(pnames) == 1 else call_args
                lines.append("@DEFAULT_PBT_SETTINGS")
                lines.append(f'@given(ffi_strategy(PROJECT_DIR, "{t.name}", spec.{t.name}))')
                lines.append(f"def test_ffi_{t.name}_binary_pbt(_raw: Any) -> None:")
                lines.append(f"    {unpack_lhs} = unpack_args(_raw, ({pnames_lit}))")
            else:
                if pnames:
                    lines.append("@DEFAULT_PBT_SETTINGS")
                    lines.append(f"@given(**strategies_for_function(spec.{t.name}))")
                lines.append(f"def test_ffi_{t.name}_binary_pbt({param_sig}) -> None:")
            lines.append(f"    {args_var} = {args_tuple}")
            lines.append(f"    assume_requires(spec.{t.name}, {args_var})")
            lines.append(f"    {got_var} = verified.{t.name}({call_args})")
            lines.append(f"    check_result(spec.{t.name}, {args_var}, {got_var}{ck_ffi})")

            lines.append("")
            lines.append("@_SKIP_FFI")
            lines.append(f"def test_ffi_{t.name}_counterexamples() -> None:")
            lines.append(
                f'    replay_counterexamples(PROJECT_DIR, "{t.name}", spec.{t.name}, verified.{t.name}{ck_ffi})'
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


def _render_lean_sandbox(manifest: ProjectManifest, *, impl_ready: bool) -> str:
    """Generate an interactive Lean 4 playground (`lean/Sandbox.lean`) importing verified `Impl`."""
    uses_py = manifest.uses_python_files
    lean_impl_ready = impl_ready and manifest.needs_lean_impl
    imports: list[str] = []
    if uses_py:
        imports.append("import GeneratedSpec")
    if manifest.has_user_locked_spec_lean:
        imports.append("import Spec")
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
    if uses_py:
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
        spec_mod = "Spec" if (manifest.spec_lang == "lean" or t.lean_only) else "GeneratedSpec"
        lean_ora = (t.name if t.body == "executable" else None) if uses_py and not t.lean_only else t.effective_oracle
        if all(a is not None for a in sample_args):
            args_s = " ".join(str(a) for a in sample_args)
            if t.impl == "python":
                lines.append(f"#eval GeneratedSpec.{t.name}_spec {args_s}")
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
                lines.append(f"-- #eval GeneratedSpec.{t.name}_spec {placeholders}")
            else:
                if lean_impl_ready:
                    lines.append(f"-- #eval Impl.{t.name} {placeholders}")
                else:
                    lines.append(f"-- #eval Impl.{t.name} {placeholders}  -- uncomment once Impl.lean is ready")
                if lean_ora is not None:
                    lines.append(f"-- #eval {spec_mod}.{lean_ora}_spec {placeholders}")
        lines.append("")

    return "\n".join(lines)


def _manifest_uses_numpy(manifest: ProjectManifest) -> bool:
    if "numpy" in manifest.hunt_packages:
        return True
    if not manifest.is_rust_project:
        return False
    for t in manifest.targets:
        if not t.ffi:
            continue
        for _, ty in t.params:
            s = ty.strip()
            if s.startswith("&[") or s.startswith("Vec<"):
                return True
        rt = t.ret_type.strip()
        if rt.startswith("&[") or rt.startswith("Vec<"):
            return True
    return False


_RUST_NP_DTYPES: dict[str, str] = {
    "i64": "np.int64",
    "i32": "np.int32",
    "i16": "np.int16",
    "i8": "np.int8",
    "u64": "np.uint64",
    "u32": "np.uint32",
    "u16": "np.uint16",
    "u8": "np.uint8",
    "usize": "np.uintp",
    "isize": "np.intp",
    "bool": "np.bool_",
}


def _playground_sample_arg(name: str, ty: str, *, uses_numpy: bool) -> str | None:
    """Return a friendly, runnable Python expression for a playground demo call."""
    t = ty.strip()
    clean_name = name.lstrip("_")
    if t in ("int", "nat", "i64", "i32", "i16", "i8", "u64", "u32", "u16", "u8", "usize", "isize"):
        if clean_name == "start":
            return "0"
        if clean_name == "stop":
            return "10"
        if clean_name == "step":
            return "2"
        if clean_name in ("max_len", "limit", "cap"):
            return "16"
        if clean_name == "num_vars":
            return "2"
        return "3"
    if t == "bool":
        return "True"
    if t == "str":
        return '"hello"'
    if t == "list[int]" or t == "list[nat]":
        if clean_name in ("flat_clauses", "dimacs"):
            return "[1, 2, 0, -1, 2, 0]"
        return "[1, 2, 3]"
    if t == "list[bool]":
        return "[True, False]"
    elem: str | None = None
    if t.startswith("&[") and t.endswith("]"):
        elem = t[2:-1].strip()
    elif t.startswith("Vec<") and t.endswith(">"):
        elem = t[4:-1].strip()
    if elem is not None and elem in _RUST_NP_DTYPES:
        dtype = _RUST_NP_DTYPES[elem]
        if elem == "bool":
            return f"np.array([True, False, True], dtype={dtype})" if uses_numpy else "[True, False, True]"
        vals = "[-1, 0, 5]" if (clean_name in ("indices", "idx", "idxs") and elem.startswith("i")) else "[10, 20, 30]"
        return f"np.array({vals}, dtype={dtype})" if uses_numpy else vals
    return None


def render_playground_py(manifest: ProjectManifest, project_dir: Path | None = None) -> str:
    """Generate a clean, interactive `playground.py` importing `<pkg>_ffi` and/or `spec` naturally."""
    pkg = manifest.safe_pkg_name
    uses_py = manifest.uses_python_files
    ffi_targets = [t for t in manifest.targets if t.ffi]
    has_ffi = bool(ffi_targets)
    uses_numpy = _manifest_uses_numpy(manifest)
    with_flags = " ".join(f"--with {p}" for p in manifest.hunt_packages)
    if uses_numpy and "--with numpy" not in with_flags:
        with_flags = f"{with_flags} --with numpy".strip()
    run_prefix = f"uv run {with_flags} python" if with_flags else "uv run python"

    py_callables: list[str] = []
    if uses_py:
        for t in manifest.targets:
            if t.lean_only:
                continue
            if t.body == "executable" and t.name not in py_callables:
                py_callables.append(t.name)
            if t.oracle is not None and t.oracle not in py_callables:
                py_callables.append(t.oracle)

    need_spec = manifest.has_types or bool(py_callables) or (uses_py and not has_ffi)
    ffi_optional = has_ffi and bool(py_callables)

    rel_hint = "<project>"
    if project_dir is not None:
        try:
            rel_hint = project_dir.resolve().relative_to(REPO_ROOT.resolve()).as_posix()
        except ValueError:
            rel_hint = str(project_dir)

    if has_ffi and need_spec:
        preloaded = "`verified` and `spec`"
    elif has_ffi:
        preloaded = "`verified`"
    else:
        preloaded = "`spec`"

    title_suffix = " verified FFI" if (has_ffi and not py_callables) else ""
    doc_suffix = " verified FFI drop-in" if (has_ffi and not py_callables) else ""
    lines: list[str] = [
        AUTOGEN_PY_HEADER,
        f'"""Interactive playground for `{manifest.name}`{doc_suffix}.',
        "",
        f"Run directly or drop into an interactive REPL with {preloaded} pre-loaded:",
        f"  {run_prefix} {rel_hint}/playground.py",
        f"  {run_prefix} -i {rel_hint}/playground.py",
        "",
        "Remove `# verleank:autogen` on line 1 to preserve your edits across `verleank sync`/`ffi`.",
        '"""',
        "",
        "from __future__ import annotations",
        "",
        "import sys",
        "from pathlib import Path",
        "",
        "PROJECT_DIR = Path(__file__).resolve().parent",
    ]
    if has_ffi:
        lines.append('sys.path.insert(0, str(PROJECT_DIR / "dist"))')
    if need_spec:
        lines.extend(
            [
                f"VERLEANK_CORE_PY = Path({str((REPO_ROOT / 'core' / 'python').resolve())!r})",
                "if VERLEANK_CORE_PY.is_dir() and str(VERLEANK_CORE_PY) not in sys.path:",
                "    sys.path.insert(0, str(VERLEANK_CORE_PY))",
                'sys.path.insert(0, str(PROJECT_DIR / "spec"))',
            ]
        )
    lines.append("")
    if uses_numpy:
        lines.append("import numpy as np")
    if need_spec:
        if manifest.has_types and py_callables:
            spec_comment = "Python spec/oracles and custom ADT definitions from spec/spec.py"
        elif manifest.has_types:
            spec_comment = "custom ADT definitions from spec/spec.py"
        else:
            spec_comment = "Python spec/oracles from spec/spec.py"
        lines.append(f"import spec  # {spec_comment}")
    if uses_numpy or need_spec:
        lines.append("")

    if has_ffi:
        if ffi_optional:
            lines.extend(
                [
                    "try:",
                    f"    import {pkg}_ffi as verified",
                    "except ModuleNotFoundError as exc:",
                    f'    if exc.name != "{pkg}_ffi":',
                    "        raise",
                    "    verified = None",
                ]
            )
            if manifest.has_types:
                lines.extend(
                    [
                        "",
                        'if verified is not None and hasattr(verified, "use_types"):',
                        "    verified.use_types(spec)",
                    ]
                )
        else:
            lines.extend(
                [
                    "try:",
                    f"    import {pkg}_ffi as verified",
                    "except ModuleNotFoundError as exc:",
                    f'    if exc.name == "{pkg}_ffi":',
                    "        raise SystemExit(",
                    '            "Compiled FFI drop-in not found in `dist/`. Build it first with:\\n"',
                    '            f"  verleank ffi {PROJECT_DIR}"',
                    "        ) from exc",
                    "    raise",
                ]
            )
            if manifest.has_types:
                lines.extend(
                    [
                        "",
                        'if hasattr(verified, "use_types"):',
                        "    verified.use_types(spec)",
                    ]
                )

    if manifest.spec_lang == "python" and any(t.source_has_pre and t.pre_decidable for t in ffi_targets):
        lines.extend(["", "# Off by default: report calls that violate `@requires` instead of running them."])
        if ffi_optional:
            lines.extend(["if verified is not None:", "    verified.CHECK_REQUIRES = True"])
        else:
            lines.append("verified.CHECK_REQUIRES = True")

    target_names_csv = ", ".join(t.name for t in ffi_targets) if ffi_targets else "(none)"
    py_names_csv = ", ".join(py_callables)
    lines.extend(
        [
            "",
            "",
            "def main() -> None:",
            f'    print("=== {manifest.name}{title_suffix} playground ===")',
        ]
    )
    if py_callables:
        lines.append('    print("Python spec:     ", spec.__file__)')
        lines.append(f'    print("Python callables: {py_names_csv}")')
        if has_ffi:
            lines.extend(
                [
                    "    if verified is not None:",
                    '        print("Verified FFI:    ", verified.__file__)',
                    f'        print("FFI targets:      {target_names_csv}\\n")',
                    "    else:",
                    '        print(f"Verified FFI:     not built yet (run `verleank ffi {PROJECT_DIR}`)\\n")',
                ]
            )
        else:
            lines.append("    print()")
    elif has_ffi:
        lines.extend(
            [
                '    print("Drop-in module:", verified.__file__)',
                f'    print("Targets: {target_names_csv}\\n")',
            ]
        )
    else:
        lines.append('    print("Python spec:", spec.__file__, "\\n")')

    lines.extend(["", "    # Quick demo calls"])

    demo_targets = [t for t in manifest.targets if not t.lean_only] if uses_py else ffi_targets
    for t in demo_targets:
        samples = [_playground_sample_arg(n, ty, uses_numpy=uses_numpy) for n, ty in t.params]
        can_run = all(s is not None for s in samples)
        args_expr = ", ".join(str(s) for s in samples) if can_run else ""
        placeholders = ", ".join(f"<{n}: {ty}>" for n, ty in t.params)
        ora = t.effective_oracle if uses_py else None

        if ora is not None:
            if can_run:
                lines.append(
                    f'    print("[python] spec.{ora}({args_expr}) ->", spec.{ora}({args_expr}))'
                )
            else:
                lines.append(
                    f"    # Example (Python; construct custom ADT from `spec`): spec.{ora}({placeholders})"
                )

        if t.ffi:
            if can_run:
                call_expr = f"verified.{t.name}({args_expr})"
                prefix = "[ffi]    " if py_callables else ""
                indent = "        " if ffi_optional else "    "
                if ffi_optional:
                    lines.append("    if verified is not None:")
                if t.has_pre:
                    lines.extend(
                        [
                            f"{indent}try:",
                            f'{indent}    print("{prefix}{t.name}({args_expr}) ->", {call_expr})',
                            f"{indent}except ValueError as exc:",
                            f'{indent}    print("{prefix}{t.name}({args_expr}) -> precondition rejected:", exc)',
                        ]
                    )
                else:
                    lines.append(f'{indent}print("{prefix}{t.name}({args_expr}) ->", {call_expr})')
            else:
                label = "verified FFI; construct custom ADT from `spec`" if py_callables else "construct custom ADT from `spec`"
                lines.append(f"    # Example ({label}): verified.{t.name}({placeholders})")

    if project_dir is not None and has_ffi:
        ffi_names = {t.name for t in ffi_targets}
        ces = [ce for ce in load_counterexamples(project_dir) if ce.target in ffi_names]
        if ces:
            indent = "        " if ffi_optional else "    "
            lines.append("")
            if ffi_optional:
                lines.append("    if verified is not None:")
            lines.extend(
                [
                    f"{indent}# Saved bug-hunt counterexamples (verified drop-in passes where the SUT failed)",
                    f'{indent}print("\\n--- Counterexamples from pbt/counterexamples.json ---")',
                ]
            )
            for ce in ces:
                lib_tag = ce.library or "SUT"
                args_repr = ", ".join(repr(a) for a in ce.args)
                desc = f"[{ce.target}] {lib_tag} failed ({ce.kind}): {ce.sut_outcome}"
                lines.append(f"{indent}print({f'  {desc}'!r})")
                lines.append(
                    f"{indent}print({f'    verified.{ce.target}({args_repr}) ->'!r}, verified.{ce.target}({args_repr}))"
                )

    lines.extend(
        [
            "",
            "    # --- Try your own inputs below (or run with `-i` for an interactive REPL) ---",
            "",
            "",
            'if __name__ == "__main__":',
            "    main()",
            "",
        ]
    )
    return "\n".join(lines)


def _remove_legacy_sandbox_py(proj_dir: Path) -> None:
    """Remove obsolete autogenerated `sandbox.py` (preserving user-edited files)."""
    legacy = proj_dir / "sandbox.py"
    if legacy.exists() and has_scaffold_marker(legacy.read_text(encoding="utf-8"), AUTOGEN_PY_HEADER):
        _set_writable(legacy)
        legacy.unlink()


@dataclass
class SyncReport:
    """Result summary returned by `sync_project`."""

    manifest: ProjectManifest
    locked_files: dict[str, str]
    notes: list[str] = field(default_factory=list)
    lean_compile_checked: bool = False
    prompt_path: Path | None = None


def _native_transpiler_stamp(repo_lean_dir: Path) -> str:
    """Digest of everything the compiled transpiler is built from."""
    digest = hashlib.sha256()
    sources = [
        repo_lean_dir / "lean-toolchain",
        repo_lean_dir / "TranspilerCore.lean",
        *sorted((repo_lean_dir / "FFI").iterdir()),
        *(Path(m.__file__) for m in (ffi_gen, transpiler_core)),
    ]
    for src in sources:
        digest.update(f"{src.name} {sha256_file(src)}\n".encode())
    return digest.hexdigest()[:32]


def resolve_transpiler_backend(
    mode: TranspilerMode,
    *,
    repo_lean_dir: Path = REPO_LEAN_DIR,
) -> TranspileBackend:
    """Resolve `"python"` or `"native"` (compiled Lean `TranspilerCore` `.so`) transpiler backend.

    The compiled backend is loaded into this process, so it is cached next to verleank's own Lean
    build products and never inside a project, where the agent could replace it.
    """
    if mode == "python":
        return "verified"
    lean_dir = repo_lean_dir.resolve()
    cache_root = lean_dir / ".lake" / "native_transpiler"
    cache_dir = cache_root / _native_transpiler_stamp(lean_dir)
    if not cache_dir.is_dir():
        cache_root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="build-", dir=cache_root) as tmp:
            build_native_transpiler(Path(tmp) / "out", lean_project_dir=lean_dir)
            # Publish atomically; if a concurrent run got there first, use its identical build.
            with contextlib.suppress(OSError):
                (Path(tmp) / "out").rename(cache_dir)
    return NativeTranspiler(
        BuiltFFILibrary(
            module_name="verleank_transpiler",
            so_path=cache_dir / extension_filename("verleank_transpiler"),
            wrapper_path=cache_dir / "verleank_transpiler_ffi.py",
            c_shim_path=cache_dir / "verleank_transpiler_shim.c",
            lean_export_path=None,
            init_symbol="cached",
        )
    )


def init_project(
    project_dir: Path,
    *,
    spec_lang: SpecLang = "python",
    impl_lang: ImplLang = "lean",
    spec_mode: SpecMode | None = None,
    name: str | None = None,
    transpiler: TranspilerMode = "python",
    force: bool = False,
    repo_lean_dir: Path = REPO_LEAN_DIR,
    lock_impl: bool = False,
    aeneas_dir: str | None = None,
) -> ProjectManifest:
    """Create a fresh verleank project workspace with clean ownership layout."""
    resolved_mode = validate_project_config(spec_lang, impl_lang, spec_mode)
    if impl_lang == "rust":
        # Optional Rust + Aeneas frontend (lazy import keeps Python/Lean workflows independent).
        from verleank.rust_scaffold import init_rust_project

        return init_rust_project(
            project_dir,
            name=name,
            spec_lang=spec_lang,
            spec_mode=resolved_mode,
            transpiler=transpiler,
            lock_impl=lock_impl,
            aeneas_dir=aeneas_dir,
            force=force,
        )
    if aeneas_dir is not None:
        raise ValueError("`--aeneas-dir` requires `--impl rust`.")
    if impl_lang == "python" and lock_impl:
        raise ValueError("`--lock-impl` is unnecessary with `--impl python` (`spec/spec.py` is already locked).")
    if transpiler != "python" and not (spec_lang == "python" or impl_lang == "python"):
        raise ValueError("`--transpiler` only applies when Python (`spec/spec.py`) is used.")
    proj_dir = project_dir.resolve()
    if manifest_path(proj_dir).exists() and not force:
        raise FileExistsError(
            f"Project already initialized at {proj_dir} (use `--force` to overwrite)."
        )

    proj_name = name or proj_dir.name
    manifest = ProjectManifest(
        name=proj_name,
        spec_lang=spec_lang,
        impl_lang=impl_lang,
        spec_mode=resolved_mode,
        transpiler=transpiler,
        lock_impl=lock_impl,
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

    if manifest.uses_python_files:
        (proj_dir / "spec").mkdir(parents=True, exist_ok=True)
        (proj_dir / "pbt").mkdir(parents=True, exist_ok=True)
        spec_file = proj_dir / "spec" / "spec.py"
        if force or not spec_file.exists():
            if impl_lang == "python" and spec_lang == "lean":
                starter_py = _STARTER_PYTHON_IMPL_ONLY_SPEC
            elif impl_lang == "python":
                starter_py = _STARTER_PYTHON_EXEC_SPEC
            else:
                starter_py = _STARTER_PYTHON_SPEC
            spec_file.write_text(starter_py.format(name=proj_name), encoding="utf-8")

    if manifest.has_user_locked_spec_lean:
        lean_spec = lean_dir / "Spec.lean"
        if force or not lean_spec.exists():
            _set_writable(lean_spec)
            if impl_lang == "python":
                starter_lean = _STARTER_EXTEND_TRISUM_LEAN_SPEC
            elif resolved_mode == "extend":
                starter_lean = _STARTER_EXTEND_ISQRT_LEAN_SPEC
            else:
                starter_lean = _STARTER_LEAN_SPEC
            lean_spec.write_text(starter_lean.format(name=proj_name), encoding="utf-8")

    if lock_impl and impl_lang == "lean":
        lean_impl = lean_dir / "Impl.lean"
        if force or not lean_impl.exists():
            _set_writable(lean_impl)
            if spec_lang == "lean":
                ty, body = "Nat", "Nat.sqrt n"
            else:
                ty, body = "Int", "Int.ofNat (Nat.sqrt n.toNat)"
            lean_impl.write_text(
                _STARTER_LOCKED_LEAN_IMPL.format(name=proj_name, ty=ty, body=body),
                encoding="utf-8",
            )

    save_manifest(proj_dir, manifest)
    return manifest


def sync_project(
    project_dir: Path,
    *,
    run_stage1: bool = True,
    compile_lean: bool = True,
    transpiler: TranspilerMode | None = None,
    spec_mode: SpecMode | None = None,
    repo_lean_dir: Path = REPO_LEAN_DIR,
    aeneas_dir: str | None = None,
) -> SyncReport:
    """Analyze user spec, generate locked Lean spec/challenge, PBT scaffolds, locks & prompt."""
    proj_dir = project_dir.resolve()
    existing = load_manifest(proj_dir)
    if spec_mode is not None:
        resolved_mode = validate_project_config(existing.spec_lang, existing.impl_lang, spec_mode)
        existing.spec_mode = resolved_mode
    if existing.is_rust_project:
        from verleank.rust_scaffold import sync_rust_project

        return sync_rust_project(
            proj_dir,
            aeneas_dir=aeneas_dir,
            run_stage1=run_stage1,
            transpiler=transpiler,
            spec_mode=spec_mode,
        )
    if aeneas_dir is not None:
        raise ValueError("`--aeneas-dir` only applies to Rust + Aeneas projects (`--impl rust`).")
    lean_dir = proj_dir / "lean"
    transpiler_mode: TranspilerMode = transpiler if transpiler is not None else existing.transpiler
    lake_bin = shutil.which("lake")

    if existing.uses_python_files:
        spec_py = proj_dir / "spec" / "spec.py"
        if not spec_py.exists():
            raise FileNotFoundError(f"Missing Python spec: {spec_py}")
        analysis: AnalysisResult = analyze_python_spec(
            spec_py,
            project_name=existing.name,
            spec_lang=existing.spec_lang,
            impl_lang=existing.impl_lang,
            spec_mode=existing.effective_spec_mode,
            existing_manifest=existing,
            run_stage1=run_stage1,
        )
        manifest = analysis.manifest
        manifest.transpiler = transpiler_mode

        # Deterministic verified py2lean generation -> locked GeneratedTypes (if ADTs) + GeneratedSpec (`@oracle` skipped)
        backend = resolve_transpiler_backend(transpiler_mode, repo_lean_dir=repo_lean_dir)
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

        # Ensure lakefile exists & build GeneratedSpec first when locked Spec.lean may import it
        if not (lean_dir / "lean-toolchain").exists():
            _setup_lean_toolchain(lean_dir, repo_lean_dir=repo_lean_dir)
        if manifest.has_user_locked_spec_lean:
            spec_lean = lean_dir / "Spec.lean"
            if not spec_lean.exists():
                raise FileNotFoundError(
                    f"Missing locked Lean spec `{spec_lean}` (required for `{manifest.mode_summary}`)."
                )
            _set_writable(spec_lean)
            (lean_dir / "lakefile.toml").write_text(
                _render_lakefile(manifest, lean_dir, repo_lean_dir=repo_lean_dir),
                encoding="utf-8",
            )
            if compile_lean and lake_bin is not None:
                pre_mods = [*(["GeneratedTypes"] if manifest.has_types else []), "GeneratedSpec"]
                pre_proc = subprocess.run(
                    [lake_bin, "build", *pre_mods],
                    cwd=lean_dir,
                    capture_output=True,
                    text=True,
                    timeout=180,
                    check=False,
                )
                if pre_proc.returncode != 0:
                    raise RuntimeError(
                        f"`lake build {' '.join(pre_mods)}` failed during `verleank sync`:\n"
                        f"{pre_proc.stdout}\n{pre_proc.stderr}"
                    )
            analysis = merge_lean_spec_extension(
                analysis, spec_lean, use_lean=compile_lean
            )
            manifest = analysis.manifest
            manifest.transpiler = transpiler_mode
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

    if manifest.lock_impl and manifest.needs_lean_impl:
        impl_path = lean_dir / "Impl.lean"
        if not impl_path.exists():
            raise FileNotFoundError(
                f"Missing locked implementation `{impl_path}` (required by `--lock-impl`)."
            )
        _set_writable(impl_path)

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
    if manifest.is_idiomatic:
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
    if manifest.needs_lean_impl and not manifest.lock_impl:
        _write_if_missing_or_marker(
            lean_dir / "Impl.lean", _render_impl_stub(manifest), PLACEHOLDER_MARKER
        )
    elif not manifest.needs_lean_impl:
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
    if manifest.uses_python_files:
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
    _remove_legacy_sandbox_py(proj_dir)
    if any(t.ffi for t in manifest.targets) or manifest.uses_python_files:
        _write_if_missing_or_marker(
            proj_dir / "playground.py",
            render_playground_py(manifest, proj_dir),
            AUTOGEN_PY_HEADER,
        )

    locked_files: dict[str, str] = {
        "lean/Challenge.lean": sha256_file(challenge_path),
        "lean/comparator.json": sha256_file(lean_dir / "comparator.json"),
    }
    if manifest.uses_python_files:
        locked_files["spec/spec.py"] = sha256_file(proj_dir / "spec" / "spec.py")
        if manifest.has_types:
            locked_files["lean/GeneratedTypes.lean"] = sha256_file(lean_dir / "GeneratedTypes.lean")
        locked_files["lean/GeneratedSpec.lean"] = sha256_file(lean_dir / "GeneratedSpec.lean")
    if manifest.has_user_locked_spec_lean:
        locked_files["lean/Spec.lean"] = sha256_file(lean_dir / "Spec.lean")
    if manifest.lock_impl and manifest.needs_lean_impl:
        locked_files["lean/Impl.lean"] = sha256_file(lean_dir / "Impl.lean")
    if manifest.bench_lock:
        for brel in ("pbt/bench.py", "pbt/sut.py"):
            if (proj_dir / brel).exists():
                locked_files[brel] = sha256_file(proj_dir / brel)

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
    if compile_lean and lake_bin is not None:
        target_mods: list[str] = []
        if manifest.uses_python_files:
            if manifest.has_types:
                target_mods.append("GeneratedTypes")
            target_mods.append("GeneratedSpec")
        if manifest.has_user_locked_spec_lean:
            target_mods.append("Spec")
        if manifest.lock_impl and manifest.needs_lean_impl:
            target_mods.append("Impl")
        target_mods.append("Challenge")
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
    if manifest.has_user_locked_spec_lean:
        os.chmod(lean_dir / "Spec.lean", stat.S_IRUSR | stat.S_IWUSR | stat.S_IRGRP | stat.S_IROTH)

    return SyncReport(
        manifest=manifest,
        locked_files=locked_files,
        notes=analysis.notes,
        lean_compile_checked=lean_checked,
        prompt_path=prompt_path,
    )
