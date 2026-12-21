"""Manual agent prompt generator (`prompts/agent_task.md`) for verleank projects."""

from __future__ import annotations

from pathlib import Path

from verleank.manifest import ProjectManifest, TargetSpec, locks_path, manifest_path


def _target_summary_lines(manifest: ProjectManifest, t: TargetSpec) -> list[str]:
    spec_ns = "Spec" if manifest.uses_spec_lean else "GeneratedSpec"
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
    elif t.body == "executable" and not t.lean_only:
        ora_line = f"  - Oracle: self (`{t.name}` executable spec)"
    else:
        ora_line = "  - Oracle: none"
    spec_notes: list[str] = []
    if t.lean_only:
        spec_notes.append(
            "  - Spec source: Lean-only target in user-locked `lean/Spec.lean` (no `SpecEquiv` needed)"
        )
    elif manifest.is_extend:
        spec_notes.append(
            "  - Spec mode: `extend` — `lean/Spec.lean` is user-locked; prove one-way implication (`Spec → GeneratedSpec`) in `SpecEquiv.lean`"
        )
    lines = [
        header,
        f"  - Body shape: `{t.body}` | Impl: `{t.impl}` | Contract: `{t.contract}`"
        + (f" ({t.contract_reason})" if t.contract_reason else ""),
        *spec_notes,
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


def render_rust_agent_prompt(project_dir: Path, manifest: ProjectManifest) -> str:
    """Self-contained agent prompt for a Rust + Aeneas project."""
    # Lazy import: `rust_scaffold` depends on this module.
    from verleank.rust_scaffold import rust_locked_relpaths, rust_theorem_binders, rust_theorem_statement

    proj = project_dir.resolve()
    ns = manifest.rust_namespace
    spec_src = manifest.spec_lang
    spec_file = (
        "rust/src/spec.rs"
        if spec_src == "rust"
        else ("spec/spec.py" if spec_src == "python" else "lean/Spec.lean")
    )
    lines: list[str] = [
        f"# Verification Task Prompt — `{manifest.name}` (`verleank`, Rust + Aeneas)",
        "",
        f"You are working in the `verleank` project at `{proj}`.",
        f"- **Configuration:** {manifest.mode_summary}",
        f"- **Pipeline:** safe Rust (`rust/`) → Charon → Aeneas → Lean 4 model (`lean/{ns}/`) → proofs in `lean/Proof.lean`",
        "- **Lean Toolchain (pinned — do NOT change):** `leanprover/lean4:v4.36.0` with the prebuilt Aeneas Lean library (Mathlib available)",
        "",
        "---",
        "",
        "## 1. Targets & Verification Obligations",
        "",
    ]
    for t in manifest.targets:
        binders = rust_theorem_binders(manifest, t)
        rust_params = ", ".join(f"{n}: {ty}" for n, ty in t.params)
        lines.extend(
            [
                f"- **`{t.name}`** (`pub fn {t.name}({rust_params}) -> {t.ret_type}` in `rust/src/lib.rs`, "
                f"translated to `{ns}.{t.name}`)",
                f"  - Contract: `{t.contract}` | precondition: `{'yes' if t.has_pre else 'no'}` | "
                f"reference implementation: `{'yes' if t.body == 'executable' else 'no'}`"
                + (" | Lean-only in locked `lean/Spec.lean`" if t.lean_only else ""),
                f"  - Required theorem (`Challenge.lean`): `theorem {t.name}_correct {binders} : "
                f"{rust_theorem_statement(manifest, t)}`".replace("  :", " :"),
            ]
        )
    if manifest.props:
        lines.append("")
        lines.append("### Standalone Specification Properties (`Spec.*_prop`)")
        lines.append("")
        for p in manifest.props:
            p_binders = " ".join(f"({n} : {ty})" for n, ty in p.lean_params)
            p_args = " ".join(n for n, _ in p.lean_params)
            lines.append(
                f"- **`{p.name}`**: `theorem {p.name} {p_binders} : Spec.{p.name} {p_args}`".replace("  :", " :")
            )
    lines.extend(
        [
            "",
            "`f args ⦃ res => P res ⦄` is Aeneas's total-correctness triple: `f args` terminates without "
            "panic/overflow and its result satisfies `P`.",
            "",
            "---",
            "",
            "## 2. File Ownership Rules (Strictly Enforced by `verleank audit`)",
            "",
            "### LOCKED Read-Only Files (DO NOT MODIFY)",
        ]
    )
    for rel in rust_locked_relpaths(proj, manifest):
        lines.append(f"- `{rel}`")
    lines.extend(
        [
            f"- `lean/{ns}/Types.lean`, `lean/{ns}/Funs.lean` — generated by Charon + Aeneas; **never edit by hand** "
            "(`verleank audit` re-translates `rust/` and requires byte-for-byte equality)",
            "- `.verleank/locks.json`",
            "",
            "### Files YOU Own & Must Complete",
        ]
    )
    step = 1
    if manifest.is_idiomatic:
        bridge_note = (
            "via `RustBridge`" if spec_src == "python" else f"against `{ns}.spec.*`"
        )
        lines.extend(
            [
                f"{step}. **`lean/Spec.lean`** — Write a clean, human-auditable **idiomatic Lean 4 specification** "
                "in Aeneas types (`I64`, `Usize`, `Slice`, `alloc.vec.Vec`, `<Crate>.Types`), matching the `namespace Spec` signatures in `lean/Challenge.lean`.",
                f"   - Import `Aeneas` (and `{ns}.Types` if needed); do **not** import `GeneratedSpec`, `RustBridge`, `{ns}.Funs`, `TimedFuns`, `TimeM`, `SpecEquiv`, or `Proof`.",
            ]
        )
        step += 1
        if manifest.needs_spec_equiv:
            lines.extend(
                [
                    f"{step}. **`lean/SpecEquiv.lean`** — Prove **biconditional (`↔`) / equality (`=`) equivalences** between Aeneas `Spec.*` and the locked spec {bridge_note} "
                    "(remove `-- verleank:placeholder` when done; checked by `lake comparator`).",
                ]
            )
            step += 1
    elif manifest.is_extend and manifest.needs_spec_equiv:
        bridge_note = (
            "locked `GeneratedSpec.*` (via `RustBridge`)" if spec_src == "python" else f"locked `{ns}.spec.*`"
        )
        lines.extend(
            [
                f"{step}. **`lean/SpecEquiv.lean`** — Prove **one-way Hoare-consequence implications (`→` / `≤`)** between user-locked `Spec.*` and {bridge_note} "
                "(remove `-- verleank:placeholder` when done; checked by `lake comparator`).",
            ]
        )
        step += 1
    if not manifest.lock_impl:
        lines.extend(
            [
                f"{step}. **`rust/src/lib.rs`** — implement every target in safe Rust (replace each `todo!()`), keeping the "
                "exact signatures. You may add private helper functions and modules.",
                "   - Stay inside the Aeneas subset: no `unsafe`, raw pointers, `extern`, `#[cfg(...)]` (other than "
                "`#[cfg(test)]`), `include!`, `build.rs`, proc-macros, trait objects, or unsupported `std` APIs.",
                "   - Prefer simple `while` loops with explicit indices/accumulators; they translate to "
                "`<fn>_loop` functions that are easy to reason about.",
                f"   - Types used by the specification live in locked `rust/src/types.rs`"
                + (" / `rust/src/spec.rs`" if spec_src == "rust" else "")
                + "; do not redefine or shadow them.",
            ]
        )
        step += 1
    else:
        lines.append("- `rust/src/**` is locked (`--lock-impl`): verify the existing implementation as-is.")
    lines.extend(
        [
            f"{step}. **`lean/Proof.lean`** — prove every `<target>_correct` (and `<name>_prop` / `<target>_time_bound` if any) theorem exactly as stated in "
            "`lean/Challenge.lean` (remove the `-- verleank:placeholder` line when done).",
            "- **`rust/tests/domain_pbt.rs`** *(recommended)* — dependency-free property tests "
            "(`tests/common/mod.rs` provides `Rng` + `Arbitrary`); run them before investing in proofs.",
            "",
            "---",
            "",
            "## 3. Proof & Soundness Rules",
            "",
            "- **Allowed axioms ONLY:** `propext`, `Classical.choice`, `Quot.sound`.",
            "- **Strictly banned in Lean:** `sorry`, `admit`, custom `axiom`, `opaque`, `native_decide`, `unsafe`, "
            "`@[implemented_by]`, `@[extern]`, `@[csimp]`, `partial def`, `set_option debug.*`, `Lean.ofReduceBool`, "
            "`Lean.trustCompiler`.",
            "- Start every proof file with `open Aeneas Aeneas.Std Result`. Core tactics: `unfold`, `step` / `step*`, "
            "`step with <lemma> as ⟨x, hx⟩`, `scalar_tac`, `simp_all`, `split`.",
            "- Loops: `unfold <fn>_loop; apply loop.spec_decr_nat (measure) (invariant)` and prove the body inline "
            "(`intro ⟨..⟩ ⟨..⟩; simp only [<fn>_loop.body] at *; step*`).",
            f"- Guide with worked examples: `{Path(__file__).resolve().parent.parent.parent / 'docs' / 'rust_aeneas_guide.md'}`.",
            "",
            "---",
            "",
            "## 4. Verification Loop & Acceptance Commands",
            "",
            f"1. Read `verleank.toml`, `{spec_file}`"
            + (", `lean/Spec.lean`" if manifest.is_extend else "")
            + f", `lean/Challenge.lean`, and `lean/{ns}/Funs.lean`.",
            (
                "2. Fast-fail test the locked implementation:"
                if manifest.lock_impl
                else "2. Implement `rust/src/lib.rs`, then fast-fail test it:"
            ),
            "   ```bash",
            f"   verleank pbt {proj}",
            "   ```",
            "3. Refresh the Lean model after every Rust edit (also checks the locked spec is untouched):",
            "   ```bash",
            f"   verleank translate {proj}",
            "   ```",
            "4. Complete "
            + ("`lean/Spec.lean`, `lean/SpecEquiv.lean`, and " if manifest.is_idiomatic else ("`lean/SpecEquiv.lean` and " if (manifest.is_extend and manifest.needs_spec_equiv) else ""))
            + "`lean/Proof.lean` (use `lean_goal` / `lean_diagnostic_messages` / `lean_verify` if LSP MCP is available).",
            "5. Run the full zero-trust audit before finishing (must exit `0` with all checks PASS):",
            "   ```bash",
            f"   verleank audit {proj}",
            "   ```",
            "",
        ]
    )
    return "\n".join(lines)


def render_agent_prompt(project_dir: Path, manifest: ProjectManifest) -> str:
    """Build a self-contained prompt that the user can paste into any AI coding agent."""
    if manifest.is_rust_project:
        return render_rust_agent_prompt(project_dir, manifest)
    uses_py = manifest.uses_python_files
    use_idiomatic = manifest.is_idiomatic
    use_extend = manifest.is_extend

    lines: list[str] = [
        f"# Verification Task Prompt — `{manifest.name}` (`verleank`)",
        "",
        f"You are working in the `verleank` project at `{project_dir.resolve()}`.",
        f"- **Configuration:** {manifest.mode_summary}",
        "- **Lean Toolchain (pinned — do NOT change):** `leanprover/lean4:v4.36.0` (`Std.WP`, `vcgen`, `grind`, `Plausible`)",
        "",
        "---",
        "",
        "## 1. Targets & Verification Obligations",
        "",
    ]

    for t in manifest.targets:
        lines.extend(_target_summary_lines(manifest, t))
    if manifest.props:
        lines.append("")
        lines.append("### Standalone Specification Properties (`Spec.*_prop`)")
        lines.append("")
        for p in manifest.props:
            p_binders = " ".join(f"({n} : {ty})" for n, ty in p.lean_params)
            p_args = " ".join(n for n, _ in p.lean_params)
            lines.append(
                f"- **`{p.name}`**: `theorem {p.name} {p_binders} : Spec.{p.name} {p_args}`".replace("  :", " :")
            )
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
    if uses_py:
        lines.append("- `spec/spec.py` — user's Python specification/implementation (SHA-256 locked)")
        if manifest.has_types:
            lines.append(
                "- `lean/GeneratedTypes.lean` — shared ADT declarations from `spec/spec.py` (SHA-256 locked; import in `Spec.lean` instead of `GeneratedSpec.lean`)"
            )
        lines.append(
            "- `lean/GeneratedSpec.lean` — deterministic `py2lean` output (SHA-256 locked & re-transpile checked)"
            if not manifest.has_python_impl
            else "- `lean/GeneratedSpec.lean` — deterministic `py2lean` output including locked Python implementation(s) for `--impl python` (SHA-256 locked & re-transpile checked)"
        )
    if manifest.has_user_locked_spec_lean:
        lines.append("- `lean/Spec.lean` — user's ground-truth Lean specification (SHA-256 locked, directly imported by `Challenge.lean`)")
    if manifest.lock_impl and manifest.needs_lean_impl:
        lines.append("- `lean/Impl.lean` — user's locked Lean implementation (`--lock-impl`, SHA-256 locked)")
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
            ]
        )
        step_num += 1
        if manifest.needs_spec_equiv:
            lines.extend(
                [
                    f"{step_num}. **`lean/SpecEquiv.lean`** — Prove **biconditional (`↔`) equivalence** between `Spec` and `GeneratedSpec`:",
                    "   - Biconditional (`↔`) is mandatory: `Spec.<t>_pre ... ↔ GeneratedSpec.<t>_pre ...`, `Spec.<t>_post ... ↔ GeneratedSpec.<t>_post ...`, or `Spec.<t>_spec ... = GeneratedSpec.<t>_spec ...`.",
                ]
            )
            step_num += 1
    elif use_extend and manifest.needs_spec_equiv:
        lines.extend(
            [
                f"{step_num}. **`lean/SpecEquiv.lean`** — Prove **one-way Hoare-consequence implications (`→`)** between locked `Spec` and locked `GeneratedSpec`:",
                "   - Contravariant preconditions (`_pre_implies`): `GeneratedSpec.<t>_pre ... → Spec.<t>_pre ...`.",
                "   - Covariant postconditions (`_post_implies`): `Spec.<t>_post ... → GeneratedSpec.<t>_post ...` (or `→ res = GeneratedSpec.<t>_spec ...`).",
            ]
        )
        step_num += 1
    if manifest.needs_lean_impl and not manifest.lock_impl:
        if manifest.uses_spec_lean:
            impl_desc = "Import `Spec` (if custom spec types are needed; avoid importing `GeneratedSpec` directly) and implement fast, verified Lean 4.36.0 code (`namespace Impl`, remove `-- verleank:placeholder`):"
        else:
            impl_desc = "Implement fast, verified Lean 4.36.0 code (`namespace Impl`, remove `-- verleank:placeholder`) directly targeting `GeneratedSpec.lean`:"
        lines.extend(
            [
                f"{step_num}. **`lean/Impl.lean`** — {impl_desc}",
                "   - Imperative `do`-notation (`Id.run do`), Perceus single-owner in-place `Array` updates, `UInt64`/`USize` where safe, `while ... decreasing` (never `partial def`).",
            ]
        )
        step_num += 1
    proof_imports_list = ["`Spec`" if manifest.uses_spec_lean else "`GeneratedSpec`"]
    if manifest.needs_spec_equiv:
        proof_imports_list.append("`SpecEquiv`")
    if uses_py and manifest.has_python_impl and "`GeneratedSpec`" not in proof_imports_list:
        proof_imports_list.append("`GeneratedSpec`")
    if manifest.needs_lean_impl:
        proof_imports_list.append("`Impl`")
    comparator_note = (
        " (`lake comparator` verifies both `SpecEquiv.*` and all `*_correct` theorems in `Proof`)"
        if manifest.needs_spec_equiv
        else ""
    )
    lines.append(
        f"{step_num}. **`lean/Proof.lean`** — Import {', '.join(proof_imports_list)}, and prove every `<target>_correct` (and `<name>_prop` if any) theorem as required by `lean/Challenge.lean`{comparator_note}."
    )
    lines.append(
        "- **`lean/DomainPBT.lean`** *(recommended)* — Write domain-specific Lean `Plausible` PBT checks inside `def DomainPBT.checks : List (IO Bool) := [...]` (custom ADT generators, `checkPropIO`, and `expectFailsIO` mutant checks; keep `<= 4` quantified variables per property) and run `verleank pbt --lean` **before** investing in long proofs. Leave autogenerated `lean/PBT.lean` untouched—it imports and runs `DomainPBT.checks` automatically."
    )
    if uses_py:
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
            + ("`spec/spec.py`, `lean/GeneratedSpec.lean`, " if uses_py else "")
            + ("`lean/Spec.lean`, " if manifest.has_user_locked_spec_lean else "")
            + "and `lean/Challenge.lean`.",
            (
                "2. Implement `lean/Impl.lean` first and fast-fail test it with Lean `Plausible` PBT:"
                if (manifest.needs_lean_impl and not manifest.lock_impl)
                else "2. Fast-fail test the locked implementation with Lean `Plausible` PBT:"
            ),
            "   ```bash",
            f"   verleank pbt {project_dir.resolve()} --lean",
            "   ```",
            "3. Complete "
            + (
                "`lean/Spec.lean`, `lean/SpecEquiv.lean`, and "
                if use_idiomatic
                else ("`lean/SpecEquiv.lean` and " if (use_extend and manifest.needs_spec_equiv) else "")
            )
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


def render_optimize_prompt(project_dir: Path, manifest: ProjectManifest) -> str:
    """Generate a verified-optimization task prompt (`prompts/optimize_task.md`) driven by `verleank bench`."""
    proj = project_dir.resolve()
    impl_file = "rust/src/lib.rs" if manifest.is_rust_project else "lean/Impl.lean"
    lines: list[str] = [
        f"# Verified Optimization Task — `{manifest.name}` (`verleank`)",
        "",
        f"You are optimizing the verified implementation in `{proj}` while **preserving 100% of formal proofs**.",
        f"- **Editable implementation:** `{impl_file}`",
        "- **Editable proof:** `lean/Proof.lean`",
        "- **Locked specifications & benchmarks:** DO NOT weaken specs, `TimeM` bounds, or locked benchmark suites.",
        "",
        "## 1. Performance Goals",
        "",
    ]
    for t in manifest.targets:
        if not t.ffi:
            continue
        goal = manifest.bench_min_speedup.get(t.name)
        goal_str = f"geomean >= `{goal:.2f}x` vs SUT" if goal is not None else "match or beat SUT median (and baseline)"
        tb_note = " (must preserve `<target>_time_bound` & loop-free O(1) body!)" if t.has_time_bound else ""
        lines.append(f"- **`{t.name}`**: {goal_str}{tb_note}")

    lines.extend(
        [
            "",
            "## 2. Iterative Verified-Optimization Loop",
            "",
            "1. **Inspect current baseline & assembly:**",
            "   ```bash",
            f"   verleank bench {proj} --compare --json" + (" --asm" if manifest.is_rust_project else ""),
            "   ```",
            "   Check `verified (raw)` vs `verified (wrap)` vs `SUT` to see whether time is in the kernel or Python glue.",
        ]
    )
    if manifest.is_rust_project:
        lines.extend(
            [
                "2. **Fast hypothesis-testing cycle (safe Rust only, zero `unsafe`):**",
                "   - Look for avoidable 64-bit `DIV`/`REM` in `--asm` (add branch fast-paths for common ranges like `[-n, n)`).",
                "   - Look for `Vec::push` reallocation checks or branches inside hot loops (prefer pre-sized `vec![0; count]` + slice indexing so LLVM auto-vectorizes).",
                "   - Keep loop bodies loop-free if `<target>_time_bound` is active (`time_complexity_policy`).",
                "   - Test rapidly:",
                "     ```bash",
                f"     verleank pbt {proj}",
                f"     verleank ffi {proj} --allow-unverified --no-pbt"
                + (" --native-cpu" if manifest.bench_native_cpu else ""),
                f"     verleank bench {proj} --allow-unverified --compare --asm",
                "     ```",
                "3. **Lock in the winning implementation with full formal proofs:**",
                "   ```bash",
                f"   verleank translate {proj}",
                "   # Update lean/Proof.lean so all Challenge.lean theorems (and TimeM bounds) hold",
                f"   verleank ffi {proj}" + (" --native-cpu" if manifest.bench_native_cpu else ""),
                f"   verleank audit {proj}",
                f"   verleank bench {proj} --check --save-baseline",
                "   ```",
            ]
        )
    else:
        lines.extend(
            [
                "2. **Fast hypothesis-testing cycle (`lean/Impl.lean`):**",
                "   - Prefer Perceus single-owner `Array` updates, `UInt64`/`USize`, and tail recursion.",
                "   - Test rapidly:",
                "     ```bash",
                f"     verleank pbt {proj} --lean",
                f"     verleank ffi {proj} --allow-unverified --no-pbt",
                f"     verleank bench {proj} --allow-unverified --compare",
                "     ```",
                "3. **Lock in the winning implementation with full formal proofs:**",
                "   ```bash",
                "   # Update lean/Proof.lean so all Challenge.lean theorems hold",
                f"   verleank ffi {proj}",
                f"   verleank audit {proj}",
                f"   verleank bench {proj} --check --save-baseline",
                "   ```",
            ]
        )
    lines.extend(
        [
            "",
            "An optimization only counts when `verleank audit` exits `0` and `verleank bench --check` exits `0` with `[VERIFIED]`.",
            "",
        ]
    )
    return "\n".join(lines)


def write_optimize_prompt(project_dir: Path, manifest: ProjectManifest) -> Path:
    prompt_path = project_dir / "prompts" / "optimize_task.md"
    prompt_path.parent.mkdir(parents=True, exist_ok=True)
    prompt_path.write_text(render_optimize_prompt(project_dir, manifest), encoding="utf-8")
    return prompt_path
