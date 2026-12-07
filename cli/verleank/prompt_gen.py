"""Manual agent prompt generator (`prompts/agent_task.md`) for verleank projects."""

from __future__ import annotations

from pathlib import Path

from verleank.manifest import ProjectManifest, TargetSpec, locks_path, manifest_path


def _target_summary_lines(manifest: ProjectManifest, t: TargetSpec) -> list[str]:
    spec_ns = "Spec" if (manifest.origin == "lean" or manifest.idiomatic_spec) else "GeneratedSpec"
    args = " ".join(p for p, _ in t.lean_params)
    binders = " ".join(f"({p} : {ty})" for p, ty in t.lean_params)
    if t.impl == "python":
        header = (
            f"- **`{t.name}`** (`impl = \"python\"` — verify locked "
            f"`GeneratedSpec.{t.name}_spec {binders} : {t.lean_ret_type}` directly)"
        )
        impl_call = f"GeneratedSpec.{t.name}_spec {args}".strip()
    else:
        header = f"- **`{t.name}`** (`def Impl.{t.name} {binders} : {t.lean_ret_type}`)"
        impl_call = f"Impl.{t.name} {args}".strip()
    if t.oracle is not None:
        ora_line = f"  - Oracle: `{t.oracle}` (Python-only PBT/benchmark; `pbt_relation = {t.pbt_relation}`)"
    elif t.body == "executable":
        ora_line = f"  - Oracle: self (`{t.name}` executable spec)"
    else:
        ora_line = "  - Oracle: none"
    lines = [
        header,
        f"  - Body shape: `{t.body}` | Impl: `{t.impl}` | Contract: `{t.contract}`"
        + (f" ({t.contract_reason})" if t.contract_reason else ""),
        *(
            [
                "  - Lean spec: `@lean_spec` — `lean/Spec.lean` is the extended ground-truth spec "
                "(one-way strengthening: `GeneratedSpec.pre → Spec.pre`, `Spec.post → GeneratedSpec.post`)"
            ]
            if t.lean_spec
            else []
        ),
        ora_line,
    ]
    pre_part = f"{spec_ns}.{t.name}_pre {args} → " if t.has_pre else ""
    if t.uses_spec_post:
        lines.append(
            f"  - Required theorem (`Challenge.lean`): `{t.name}_correct : ∀ ..., {pre_part}{spec_ns}.{t.name}_post {args} ({impl_call})`"
        )
    else:
        lines.append(
            f"  - Required theorem (`Challenge.lean`): `{t.name}_correct : ∀ ..., {pre_part}{impl_call} = {spec_ns}.{t.name}_spec {args}`"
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
            if not manifest.has_python_impl
            else "- `lean/GeneratedSpec.lean` — deterministic `py2lean` output including locked Python implementation(s) for `impl=\"python\"` targets (SHA-256 locked & re-transpile checked)"
        )
    else:
        lines.append("- `lean/Spec.lean` — user's ground-truth Lean specification (SHA-256 locked)")
    lines.append("- `lean/Challenge.lean` — exact required theorem signatures (SHA-256 locked & `lake comparator` checked)")
    lines.append(f"- `{locks_path(project_dir).relative_to(project_dir)}` and `lean/comparator.json`")
    lines.append("")

    lines.append("### Files YOU Own & Must Complete")
    step_num = 1
    if use_idiomatic:
        lines.extend(
            [
                f"{step_num}. **`lean/Spec.lean`** — Write a clean, human-auditable **idiomatic Lean 4 specification** (part of the audited TCB):",
                "   - Keep `Spec.lean` **pure functional / declarative** (`Array.any`, `Array.all`, structural recursion, `match`, clean `Prop`s) and do **not** import `GeneratedSpec` (import `GeneratedTypes` if custom ADTs exist).",
                "   - Avoid `Id.run do` + `let mut` + imperative loops in `Spec.lean` (straight-line monadic `do` with `←` on `Option`/`Except` is fine when clearer).",
                "   - Keep imports minimal (avoid pulling in unneeded helper libraries; `SpecCore` is fine when a predicate genuinely matches, e.g. `Sorted` / `Perm`).",
                "   - Use the exact same parameter/result signatures as `GeneratedSpec` for `Spec.<target>_pre`, `Spec.<target>_post`, and/or `Spec.<target>_spec`.",
                *(
                    [
                        "   - For `@lean_spec` targets, `Spec.<target>_post` is the extended ground-truth Lean `Prop` contract (it may add stronger `Prop` obligations beyond Python's executable contract)."
                    ]
                    if manifest.has_lean_spec
                    else []
                ),
            ]
        )
        step_num += 1
        if manifest.needs_spec_equiv:
            lines.append(
                f"{step_num}. **`lean/SpecEquiv.lean`** — Prove the required `Spec` ↔ / → `GeneratedSpec` theorems:"
                if manifest.has_lean_spec
                else f"{step_num}. **`lean/SpecEquiv.lean`** — Prove **biconditional (`↔`) equivalence** between `Spec` and `GeneratedSpec`:"
            )
            if any(not t.lean_spec for t in manifest.targets):
                lines.extend(
                    [
                        "   - For standard targets (without `@lean_spec`), biconditional (`↔`) is mandatory: `Spec.<t>_pre ... ↔ GeneratedSpec.<t>_pre ...`, `Spec.<t>_post ... ↔ GeneratedSpec.<t>_post ...`, or `Spec.<t>_spec ... = GeneratedSpec.<t>_spec ...`.",
                    ]
                )
            if manifest.has_lean_spec:
                lines.extend(
                    [
                        "   - For `@lean_spec` targets, prove one-way Hoare-consequence strengthening: `GeneratedSpec.<t>_pre ... → Spec.<t>_pre ...` (`_pre_refines`, contravariant) and `Spec.<t>_post ... → GeneratedSpec.<t>_post ...` (`_post_refines`, covariant; or `→ res = GeneratedSpec.<t>_spec ...`).",
                    ]
                )
            step_num += 1
    if manifest.needs_lean_impl:
        if use_idiomatic:
            impl_desc = "Import `Spec` (if custom spec types are needed; avoid importing `GeneratedSpec` directly) and implement fast, verified Lean 4.36.0 code (`namespace Impl`, remove `-- verleank:placeholder`):"
        elif py_origin:
            impl_desc = "Implement fast, verified Lean 4.36.0 code (`namespace Impl`, remove `-- verleank:placeholder`) directly targeting `GeneratedSpec.lean`:"
        else:
            impl_desc = "Implement fast, verified Lean 4.36.0 code (`namespace Impl`, remove `-- verleank:placeholder`) against `lean/Spec.lean`:"
        lines.extend(
            [
                f"{step_num}. **`lean/Impl.lean`** — {impl_desc}",
                "   - Imperative `do`-notation (`Id.run do`), Perceus single-owner in-place `Array` updates, `UInt64`/`USize` where safe, `while ... decreasing` (never `partial def`).",
            ]
        )
        step_num += 1
    proof_imports_list = ["`Spec`" if (not py_origin or use_idiomatic) else "`GeneratedSpec`"]
    if manifest.needs_spec_equiv:
        proof_imports_list.append("`SpecEquiv`")
    if py_origin and manifest.has_python_impl and "`GeneratedSpec`" not in proof_imports_list:
        proof_imports_list.append("`GeneratedSpec`")
    if manifest.needs_lean_impl:
        proof_imports_list.append("`Impl`")
    comparator_note = (
        " (`lake comparator` verifies both `SpecEquiv.*` and all `*_correct` theorems in `Proof`)"
        if manifest.needs_spec_equiv
        else ""
    )
    lines.append(
        f"{step_num}. **`lean/Proof.lean`** — Import {', '.join(proof_imports_list)}, and prove every `<target>_correct` theorem as required by `lean/Challenge.lean`{comparator_note}."
    )
    lines.append(
        "- **`lean/DomainPBT.lean`** *(recommended)* — Write domain-specific Lean `Plausible` PBT checks inside `def DomainPBT.checks : List (IO Bool) := [...]` (custom ADT generators, `checkPropIO`, and `expectFailsIO` mutant checks; keep `<= 4` quantified variables per property) and run `verleank pbt --lean` **before** investing in long proofs. Leave autogenerated `lean/PBT.lean` untouched—it imports and runs `DomainPBT.checks` automatically."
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
            (
                "2. Implement `lean/Impl.lean` first and fast-fail test it with Lean `Plausible` PBT:"
                if manifest.needs_lean_impl
                else "2. Fast-fail test the transpiled Python implementation with Lean `Plausible` PBT:"
            ),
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
