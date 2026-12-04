"""Manual agent prompt generator (`prompts/agent_task.md`) for verleank projects."""

from __future__ import annotations

from pathlib import Path

from verleank.manifest import ProjectManifest, TargetSpec, locks_path, manifest_path


def _target_summary_lines(manifest: ProjectManifest, t: TargetSpec) -> list[str]:
    spec_ns = "Spec" if (manifest.origin == "lean" or manifest.idiomatic_spec) else "GeneratedSpec"
    args = " ".join(p for p, _ in t.lean_params)
    binders = " ".join(f"({p} : {ty})" for p, ty in t.lean_params)
    lines = [
        f"- **`{t.name}`** (`def Impl.{t.name} {binders} : {t.lean_ret_type}`)",
        f"  - Body shape: `{t.body}` | Contract: `{t.contract}`"
        + (f" ({t.contract_reason})" if t.contract_reason else ""),
        f"  - Oracle: `{t.oracle}` (`pbt_relation = {t.pbt_relation}`)"
        if t.oracle is not None
        else (
            f"  - Oracle: self (`{t.name}` executable spec)"
            if t.body == "executable"
            else "  - Oracle: none"
        ),
    ]
    if t.has_post:
        pre_part = f"{spec_ns}.{t.name}_pre {args} → " if t.has_pre else ""
        lines.append(
            f"  - Required theorem (`Challenge.lean`): `{t.name}_correct : ∀ ..., {pre_part}{spec_ns}.{t.name}_post {args} (Impl.{t.name} {args})`"
        )
    else:
        pre_part = f"{spec_ns}.{t.name}_pre {args} → " if t.has_pre else ""
        lines.append(
            f"  - Required theorem (`Challenge.lean`): `{t.name}_correct : ∀ ..., {pre_part}Impl.{t.name} {args} = {spec_ns}.{t.name}_spec {args}`"
        )
    return lines


def render_agent_prompt(project_dir: Path, manifest: ProjectManifest) -> str:
    """Build a self-contained prompt that the user can paste into any AI coding agent."""
    py_origin = manifest.origin == "python"
    use_idiomatic = py_origin and manifest.idiomatic_spec

    lines: list[str] = [
        f"# Verification Task Prompt — `{manifest.name}` (`verleank`)",
        "",
        f"You are working in the `verleank` project at `{project_dir.resolve()}`.",
        f"- **Origin:** `{manifest.origin}` (`mode`: {manifest.mode_summary})",
        "- **Lean Toolchain (pinned — do NOT change):** `leanprover/lean4:v4.36.0` (`Std.WP`, `vcgen`, `grind`, `Plausible`)",
        "",
        "---",
        "",
        "## 1. Targets & Verification Obligations",
        "",
    ]

    for t in manifest.targets:
        lines.extend(_target_summary_lines(manifest, t))
    lines.append("")

    lines.extend(
        [
            "---",
            "",
            "## 2. File Ownership Rules (Strictly Enforced by `verleank audit`)",
            "",
            "### LOCKED Read-Only Files (DO NOT MODIFY)",
        ]
    )
    if py_origin:
        lines.append("- `spec/spec.py` — user's original Python specification (SHA-256 locked)")
        if manifest.has_types:
            lines.append(
                "- `lean/GeneratedTypes.lean` — shared ADT declarations from `spec/spec.py` (SHA-256 locked; import in `Spec.lean` instead of `GeneratedSpec.lean`)"
            )
        lines.append(
            "- `lean/GeneratedSpec.lean` — deterministic `py2lean` output (SHA-256 locked & re-transpile checked; only `SpecEquiv.lean` needs to import it)"
        )
    else:
        lines.append("- `lean/Spec.lean` — user's ground-truth Lean specification (SHA-256 locked)")
    lines.append("- `lean/Challenge.lean` — exact required theorem signatures (SHA-256 locked & `lake comparator` checked)")
    lines.append(f"- `{locks_path(project_dir).relative_to(project_dir)}` and `lean/comparator.json`")
    lines.append("")

    lines.append("### Files YOU Own & Must Complete")
    if use_idiomatic:
        lines.extend(
            [
                "1. **`lean/Spec.lean`** — Write a clean, human-auditable **idiomatic Lean 4 specification**:",
                "   - Keep `Spec.lean` **pure functional / declarative** (`Array.any`, `Array.all`, structural recursion, `match`, clean `Prop`s) and do **not** import `GeneratedSpec` (import `GeneratedTypes` if custom ADTs exist).",
                "   - Avoid `Id.run do` + `let mut` + imperative loops in `Spec.lean` (straight-line monadic `do` with `←` on `Option`/`Except` is fine when clearer).",
                "   - Keep imports minimal (avoid pulling in unneeded helper libraries; `SpecCore` is fine when a predicate genuinely matches, e.g. `Sorted` / `Perm`).",
                "   - Use the exact same parameter/result signatures as `GeneratedSpec` for `Spec.<target>_pre`, `Spec.<target>_post`, and/or `Spec.<target>_spec` so biconditional equivalence theorems type-check cleanly.",
                "2. **`lean/SpecEquiv.lean`** — Prove **biconditional (`↔`) equivalence** between `Spec` and `GeneratedSpec`:",
                "   - For every target with a precondition: `theorem SpecEquiv.<target>_pre_equiv ... : Spec.<target>_pre ... ↔ GeneratedSpec.<target>_pre ...`",
                "   - For every target with a postcondition: `theorem SpecEquiv.<target>_post_equiv ... : Spec.<target>_post ... ↔ GeneratedSpec.<target>_post ...`",
                "   - For executable targets without `@ensures`: `theorem SpecEquiv.<target>_spec_equiv ... : Spec.<target>_spec ... = GeneratedSpec.<target>_spec ...`",
                "   - Biconditional (`↔`) is mandatory so the user can safely audit clean `Spec.lean` instead of raw `GeneratedSpec.lean`.",
                "3. **`lean/Impl.lean`** — Import `Spec` (if custom spec types are needed; avoid importing `GeneratedSpec` directly) and implement fast, verified Lean 4.36.0 code (`namespace Impl`, remove `-- verleank:placeholder`):",
                "   - Imperative `do`-notation (`Id.run do` / `Except PyError`), Perceus single-owner in-place `Array` updates, `UInt64`/`USize` where safe, `while ... decreasing` (never `partial def`).",
                "4. **`lean/Proof.lean`** — Import `Spec`, `SpecEquiv`, and `Impl`, and prove every `<target>_correct` theorem directly against `Spec.lean` as required by `lean/Challenge.lean` (`lake comparator` verifies both `SpecEquiv.*_equiv` and `<target>_correct` in `Proof`).",
            ]
        )
    elif py_origin:
        lines.extend(
            [
                "1. **`lean/Impl.lean`** — Implement fast, verified Lean 4.36.0 code (`namespace Impl`, remove `-- verleank:placeholder`) directly targeting `GeneratedSpec.lean`.",
                "   - Use imperative `do`-notation (`Id.run do` / `Except PyError`), Perceus single-owner in-place `Array` updates, and `while ... decreasing` (never `partial def`).",
                "2. **`lean/Proof.lean`** — Prove every `<target>_correct` theorem required by `lean/Challenge.lean` directly against `GeneratedSpec.lean`.",
            ]
        )
    else:
        lines.extend(
            [
                "1. **`lean/Impl.lean`** — Implement fast, verified Lean 4.36.0 code (`namespace Impl`, remove `-- verleank:placeholder`) against `lean/Spec.lean`.",
                "   - Use imperative `do`-notation (`Id.run do` / `Except PyError`), Perceus single-owner in-place `Array` updates, and `while ... decreasing` (never `partial def`).",
                "2. **`lean/Proof.lean`** — Prove every `<target>_correct` theorem required by `lean/Challenge.lean` against `lean/Spec.lean`.",
            ]
        )
    lines.append(
        "- **`lean/DomainPBT.lean`** *(recommended)* — Write domain-specific Lean `Plausible` PBT checks inside `def DomainPBT.checks : List (IO Bool) := [...]` (custom ADT generators, `checkPropIO`, and `expectFailsIO` mutant checks; import `GeneratedOracle` if using `@oracle` functions; keep `<= 4` quantified variables per property) and run `verleank pbt --lean` **before** investing in long proofs. Leave autogenerated `lean/PBT.lean` untouched—it imports and runs `DomainPBT.checks` automatically."
    )
    if py_origin:
        lines.append(
            "- **`pbt/test_domain_pbt.py`** *(recommended)* — Write domain-specific idiomatic Hypothesis `@given(...)` tests, structured edge cases (e.g., boundary inputs, exhaustive small-domain `Prop` quantifier checks), and mutant-rejection tests in this **separate** file (leave autogenerated `pbt/test_spec_pbt.py` untouched). Prefix any tests calling `dist/<pkg>_ffi.py` with `test_ffi_` and skip them via `@pytest.mark.skipif` when `dist/` is missing or `VERLEANK_TEST_FFI == '0'`; `verleank pbt` and `verleank audit` automatically run all `pbt/test_*.py` files."
        )
    lines.append("")

    lines.extend(
        [
            "---",
            "",
            "## 3. Lean 4.36.0 Proof & Soundness Rules",
            "",
            "- **Allowed axioms ONLY:** `propext`, `Classical.choice`, `Quot.sound`.",
            "- **Strictly banned anywhere in Lean code:** `sorry`, `admit`, custom `axiom`, `opaque`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `partial def`, `set_option debug.*`, `Lean.ofReduceBool`, `Lean.trustCompiler`.",
            "- Use `import Std.WP`, `open Std.WP`, `set_option experimental.vcgen true`, and supply `while` loop invariants externally in `Proof.lean` via `vcgen invariants` (put only `decreasing <measure>` on `while` in `Impl.lean`).",
            "- Keep `Plausible` properties to at most 4 top-level quantified variables (or bundle inputs into a structure/tuple).",
            f"- For Lean 4.36.0 Perceus `Array`, `UInt64`, and `vcgen`/`grind` patterns, see `{(Path(__file__).resolve().parent.parent.parent / 'docs' / 'lean_style_guide.md')}`.",
            "",
            "---",
            "",
            "## 4. Verification Loop & Acceptance Commands",
            "",
            f"1. Read `{manifest_path(project_dir).name}`, "
            + ("`spec/spec.py`, `lean/GeneratedSpec.lean`, " if py_origin else "`lean/Spec.lean`, ")
            + "and `lean/Challenge.lean`.",
            "2. Implement `lean/Impl.lean` first and fast-fail test it with Lean `Plausible` PBT:",
            "   ```bash",
            f"   verleank pbt {project_dir.resolve()} --lean",
            "   ```",
            "3. Complete "
            + ("`lean/Spec.lean`, `lean/SpecEquiv.lean`, and " if use_idiomatic else "")
            + "`lean/Proof.lean` (use `lean_goal` / `lean_diagnostic_messages` / `lean_verify` if LSP MCP is available).",
            "4. Run the full zero-trust audit before finishing (must exit `0` with all checks PASS):",
            "   ```bash",
            f"   verleank audit {project_dir.resolve()}",
            "   ```",
            "",
        ]
    )
    return "\n".join(lines)


def write_agent_prompt(project_dir: Path, manifest: ProjectManifest) -> Path:
    prompt_path = project_dir / "prompts" / "agent_task.md"
    prompt_path.parent.mkdir(parents=True, exist_ok=True)
    prompt_path.write_text(render_agent_prompt(project_dir, manifest), encoding="utf-8")
    return prompt_path
