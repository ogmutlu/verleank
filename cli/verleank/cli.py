"""Command-line interface for `verleank` verified Python/Lean/Rust projects.

Commands:
  verleank init <dir> [--spec python|lean|rust] [--impl lean|rust|python]
                      [--spec-mode idiomatic|extend|direct] [--name NAME]
                      [--lock-impl] [--aeneas-dir PATH] [--transpiler python|native] [--force]
  verleank sync [dir] [--spec-mode idiomatic|extend|direct] [--no-compile]
  verleank translate [dir]                                                  (Rust + Aeneas only)
  verleank pbt [dir] [--python] [--lean] [--ffi] [--rust]
  verleank prompt [dir] [--optimize] [--print | --copy]
  verleank ffi [dir] [--bench] [--native-cpu] [--allow-unverified] [--no-pbt]
  verleank bench [dir] [--target T] [--compare] [--save-baseline] [--check] [--asm] [--json]
  verleank hunt [dir] [--target T] [--save] [--repro] [--coverage] [--coverage-module M] [--offline]
  verleank audit [dir] [--json] [--skip-pbt] [--expect-fingerprint SHA256] [--allow-unsandboxed]
  verleank guide
"""

from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

from verleank.audit import audit_project, check_spec_fingerprint, format_audit_json
from verleank.bench import bench_project
from verleank.ffi_cmd import build_project_ffi
from verleank.hunt import hunt_project
from verleank.manifest import (
    ImplLang,
    ProjectManifest,
    SpecLang,
    SpecMode,
    TargetSpec,
    TranspilerMode,
    load_manifest,
)
from verleank.pbt_runner import run_pbt
from verleank.prompt_gen import write_agent_prompt, write_optimize_prompt
from verleank.scaffold import REPO_ROOT, init_project, sync_project

SPEC_GUIDE_PATH = REPO_ROOT / "docs" / "spec_guide.md"


def _pbt_plan_line(t: TargetSpec, manifest: ProjectManifest) -> str:
    ora = t.effective_oracle
    if manifest.is_rust_project:
        if t.lean_only:
            return "Lean-only target in locked `lean/Spec.lean` (write executable properties in `rust/tests/domain_pbt.rs`)"
        if manifest.spec_lang == "python":
            return (
                "`cargo test` (`rust/tests/domain_pbt.rs`) + Hypothesis FFI binary PBT & counterexample replay "
                "(`pbt/test_spec_pbt.py`)"
            )
        if t.contract == "bool":
            return f"`cargo test` fuzzes `{t.name}` against executable `spec::{t.name}_post` (`rust/tests/spec_pbt.rs`)"
        if t.body == "executable":
            return f"`cargo test` fuzzes `{t.name}` against reference `spec::{t.name}_spec` (`rust/tests/spec_pbt.rs`)"
        return "Lean `Prop` contract (write executable properties in `rust/tests/domain_pbt.rs`)"
    if manifest.spec_lang == "lean" and manifest.impl_lang == "lean":
        if ora is not None and t.body == "executable":
            return f"Lean Plausible refines `{t.name}_spec`"
        if t.contract == "bool":
            return f"Lean Plausible checks `{t.name}_post` directly"
        if ora is not None:
            return f"Lean Plausible compares against oracle `{ora}` ({t.pbt_relation})"
        return "Lean proof-only `Prop` (add custom bounded checks in `lean/DomainPBT.lean` if desired)"
    if t.lean_only:
        if t.contract == "bool":
            return f"Lean Plausible checks locked `Spec.{t.name}_post` directly"
        return "Lean-only proof `Prop` (add custom bounded checks in `lean/DomainPBT.lean` if desired)"

    if t.impl == "python":
        if t.oracle is not None:
            return (
                f"Step 0 fuzzes `{t.name}` vs oracle `{t.oracle}` ({t.pbt_relation}); "
                "Lean Plausible & FFI check transpiled Python body"
            )
        return (
            f"Step 0 fuzzes `{t.name}` directly; Lean Plausible & FFI check transpiled Python body"
            + (" (Prop clauses skipped)" if t.contract == "prop" else "")
        )
    if ora is not None and ora == t.name:
        return (
            f"Step 0 fuzzes `{t.name}` directly; Lean Plausible & FFI check exact refinement"
            + (" (Prop clauses skipped)" if t.contract == "prop" else "")
        )
    if ora is not None:
        return (
            f"Step 0 fuzzes oracle `{ora}` against `{t.name}` contract; "
            f"Lean Plausible & FFI check against `{ora}` ({t.pbt_relation})"
        )
    if t.contract == "bool":
        return "Step 0 skipped (no body/oracle); Lean Plausible & FFI check `@ensures` directly"
    return "Proof-only `Prop` (no executable body or `@oracle`; add `@oracle` for PBT)"


def _parse_cli_spec_mode(raw: str | None) -> SpecMode | None:
    if raw == "idiomatic":
        return "idiomatic"
    if raw == "extend":
        return "extend"
    if raw == "direct":
        return "direct"
    return None


def _cmd_init(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    spec_lang: SpecLang = (
        "lean" if args.spec == "lean" else ("rust" if args.spec == "rust" else "python")
    )
    impl_lang: ImplLang = (
        "rust" if args.impl == "rust" else ("python" if args.impl == "python" else "lean")
    )
    spec_mode = _parse_cli_spec_mode(args.spec_mode)
    transpiler_mode: TranspilerMode = "native" if args.transpiler == "native" else "python"
    manifest = init_project(
        proj_dir,
        spec_lang=spec_lang,
        impl_lang=impl_lang,
        spec_mode=spec_mode,
        name=args.name,
        transpiler=transpiler_mode,
        force=args.force,
        lock_impl=args.lock_impl,
        aeneas_dir=args.aeneas_dir,
    )
    print(
        f"Initialized verleank project `{manifest.name}` ({manifest.mode_summary}) "
        f"at {proj_dir.resolve()}"
    )
    if manifest.is_rust_project:
        spec_files: list[str] = []
        if spec_lang == "rust":
            spec_files.append(str(proj_dir / "rust" / "src" / "spec.rs"))
        elif spec_lang == "python":
            spec_files.append(str(proj_dir / "spec" / "spec.py"))
        if manifest.has_user_locked_spec_lean:
            spec_files.append(str(proj_dir / "lean" / "Spec.lean"))
        print(f"  1. Edit your specification: {', '.join(spec_files)}")
        print(
            f"     (shared types: {proj_dir / 'rust' / 'src' / 'types.rs'}; "
            f"signatures: {proj_dir / 'rust' / 'src' / 'lib.rs'})"
        )
        print(f"  2. Run: verleank sync {proj_dir}")
        print(f"  3. Hand prompt to your agent: verleank prompt {proj_dir} --copy")
        print(f"  4. After editing Rust: verleank translate {proj_dir} && verleank pbt {proj_dir}")
        print(f"  5. Verify everything: verleank audit {proj_dir}")
    else:
        spec_files = []
        if manifest.uses_python_files:
            spec_files.append(str(proj_dir / "spec" / "spec.py"))
        if manifest.has_user_locked_spec_lean:
            spec_files.append(str(proj_dir / "lean" / "Spec.lean"))
        if manifest.lock_impl and manifest.impl_lang == "lean":
            spec_files.append(str(proj_dir / "lean" / "Impl.lean"))
        print(f"  1. Edit your specification: {', '.join(spec_files)}")
        print(f"  2. Run: verleank sync {proj_dir}")
        print(f"  3. Run: verleank pbt {proj_dir}")
        print(f"  4. Hand prompt to your agent: verleank prompt {proj_dir} --copy")
        print(f"  5. Verify everything: verleank audit {proj_dir}")
    return 0


def _cmd_sync(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    transpiler_opt: TranspilerMode | None = (
        ("native" if args.transpiler == "native" else "python")
        if args.transpiler is not None
        else None
    )
    spec_mode_opt = _parse_cli_spec_mode(args.spec_mode)
    report = sync_project(
        proj_dir,
        run_stage1=not args.no_stage1,
        compile_lean=not args.no_compile,
        transpiler=transpiler_opt,
        spec_mode=spec_mode_opt,
        aeneas_dir=args.aeneas_dir,
    )
    m = report.manifest
    trans_suffix = f", transpiler: {m.transpiler}" if m.uses_python_files else ""
    print(f"Synced `{m.name}` ({m.mode_summary}{trans_suffix})")
    for t in m.targets:
        print(f"  Target: {t.name}")
        print(f"    body:     {t.body}")
        impl_note = (
            " (verify transpiled Python body directly)"
            if t.impl == "python"
            else (f" (safe Rust `{m.rust_crate_name}::{t.name}` via Charon + Aeneas)" if t.impl == "rust" else "")
        )
        print(f"    impl:     {t.impl}{impl_note}")
        body_is_spec = (
            m.spec_lang == "python" and t.impl != "python" and t.body == "executable" and t.contract == "none"
        )
        reason_suffix = f" ({t.contract_reason})" if t.contract_reason else ""
        if body_is_spec:
            print("    contract: the body (the implementation must return the same result)")
        else:
            print(f"    contract: {t.contract}{reason_suffix}")
        if t.lean_only:
            print("    spec:     Lean-only target in locked lean/Spec.lean")
        elif m.is_extend:
            print("    spec:     extended in locked lean/Spec.lean (Spec → primary spec)")
        if t.prop_tip:
            print(f"    hint:     {t.prop_tip}")
        if t.oracle is not None:
            ora_display = f"{t.oracle} (Python-only)"
        elif body_is_spec:
            ora_display = "the body"
        elif t.impl == "rust":
            ora_display = f"spec::{t.name}_spec" if t.body == "executable" else "none"
        else:
            ora_display = "self" if (t.body == "executable" and not t.lean_only) else "none"
        print(f"    oracle:   {ora_display}")
        if m.spec_lang == "python" and t.impl != "python" and t.body == "executable" and t.source_has_post:
            print(
                f"    warning:  `{t.name}` has a body and `@ensures`. Nothing is proved about the body; it only helps "
                f'with testing. Write `...` instead and move it to a function with `@oracle(for_="{t.name}")`.'
            )
        print(f"    PBT plan: {_pbt_plan_line(t, m)}")
    for p in m.props:
        sig = " ".join(f"({n} : {ty})" for n, ty in p.lean_params)
        print(f"  Prop:   Spec.{p.name} {sig}".rstrip())
    for note in report.notes:
        print(f"  Note: {note}")
    print(f"  Locked:   {', '.join(sorted(report.locked_files.keys()))}")
    if report.prompt_path is not None:
        print(f"  Prompt:   {report.prompt_path}")
    playground_path = proj_dir.resolve() / "playground.py"
    if playground_path.exists():
        print(f"  Playground: {playground_path}")
    if report.lean_compile_checked:
        print("  Lean:     ground-truth spec compiled cleanly (0 errors)")
    return 0


def _cmd_translate(args: argparse.Namespace) -> int:
    # Lazy import keeps the optional Rust + Aeneas frontend out of Python/Lean workflows.
    from verleank.rust_scaffold import translate_project

    proj_dir = Path(args.dir)
    outcome = translate_project(proj_dir, aeneas_dir=args.aeneas_dir, check_challenge=not args.no_compile)
    m = outcome.manifest
    print(
        f"Translated `{m.rust_crate_name}` -> lean/{m.rust_namespace}/ "
        f"(Charon {outcome.charon_version}, Aeneas {outcome.aeneas_version})"
    )
    print(f"  Functions: {', '.join(outcome.functions) if outcome.functions else '(none)'}")
    for note in outcome.notes:
        print(f"  Note: {note}")
    for err in outcome.errors:
        print(f"  ERROR: {err}")
    if outcome.passed:
        print("  Locked specification and target signatures unchanged.")
    return 0 if outcome.passed else 1


def _cmd_pbt(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    report = run_pbt(proj_dir, python=args.python, lean=args.lean, ffi=args.ffi, rust=args.rust)
    for o in report.outcomes:
        tag = "SKIP" if o.skipped else ("PASS" if o.passed else "FAIL")
        print(f"[{tag}] pbt ({o.kind}): {o.summary}")
        if not o.passed and not o.skipped and o.output:
            print(o.output)
    return 0 if report.passed else 1


def _copy_to_clipboard(text: str) -> bool:
    for cmd in (["wl-copy"], ["xclip", "-selection", "clipboard"], ["xsel", "--clipboard", "--input"], ["pbcopy"]):
        if shutil.which(cmd[0]) is not None:
            proc = subprocess.run(cmd, input=text, text=True, check=False)
            if proc.returncode == 0:
                return True
    return False


def _cmd_prompt(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir).resolve()
    manifest = load_manifest(proj_dir)
    prompt_path = (
        write_optimize_prompt(proj_dir, manifest)
        if args.optimize
        else write_agent_prompt(proj_dir, manifest)
    )
    content = prompt_path.read_text(encoding="utf-8")
    if args.copy:
        if _copy_to_clipboard(content):
            print(f"Copied agent prompt ({len(content)} chars) from {prompt_path} to clipboard.")
        else:
            print(f"No clipboard tool found; prompt saved at {prompt_path}:")
            print(content)
    elif args.print:
        print(content)
    else:
        print(f"Prompt written to {prompt_path} ({len(content)} chars). Pass `--print` or `--copy` to view/copy.")
    return 0


def _cmd_ffi(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    report = build_project_ffi(
        proj_dir,
        allow_unverified=args.allow_unverified,
        run_pbt=not args.no_pbt,
        bench=args.bench,
        native_cpu=args.native_cpu,
    )
    print(f"Built native FFI library: {report.built.so_path}")
    print(f"Generated Python drop-in: {report.built.wrapper_path}")
    playground_path = proj_dir.resolve() / "playground.py"
    if playground_path.exists():
        print(f"Interactive playground:   {playground_path}")
    if report.pbt_outcome is not None:
        o = report.pbt_outcome
        tag = "SKIP" if o.skipped else ("PASS" if o.passed else "FAIL")
        print(f"[{tag}] FFI binary PBT: {o.summary}")
        if not o.passed and not o.skipped:
            print(o.output)
            return 1
    for b in report.benchmarks:
        print(
            f"[BENCH] {b.target}: native={b.native_ms:.4f}ms vs python={b.python_ms:.4f}ms "
            f"({b.speedup:.2f}x speedup)"
        )
    return 0


def _cmd_audit(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    transpiler_opt: TranspilerMode | None = (
        ("native" if args.transpiler == "native" else "python")
        if args.transpiler is not None
        else None
    )
    report = audit_project(
        proj_dir,
        skip_pbt=args.skip_pbt,
        run_stage1=not args.no_stage1,
        transpiler=transpiler_opt,
        aeneas_dir=args.aeneas_dir,
        allow_unsandboxed=args.allow_unsandboxed,
    )
    check_spec_fingerprint(report, proj_dir, args.expect_fingerprint)
    if args.json:
        print(format_audit_json(report), end="")
    else:
        print(report.format_text())
    return 0 if report.passed else 1


def _cmd_hunt(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    report = hunt_project(
        proj_dir,
        targets=args.targets or None,
        max_examples=args.max_examples,
        timeout_s=args.timeout_s,
        seed=args.seed,
        python_bin=args.python_bin,
        packages=args.packages or (),
        save=args.save,
        repro=args.repro,
        isolate=not args.no_isolate,
        coverage=args.coverage,
        coverage_modules=args.coverage_modules or (),
        offline=args.offline,
    )
    if args.json:
        print(report.to_json(), end="")
    else:
        print(report.format_text())
    if args.repro:
        return 0 if report.all_reproduced else 1
    return 0


def _cmd_bench(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    report = bench_project(
        proj_dir,
        targets=args.targets or None,
        samples=args.samples,
        warmup_ms=args.warmup_ms,
        sample_ms=args.sample_ms,
        timeout_s=args.timeout_s,
        compare=args.compare,
        save_as_baseline=args.save_baseline,
        allow_unverified=args.allow_unverified,
        show_asm=args.asm,
        native_cpu=args.native_cpu,
    )
    if args.json:
        print(report.to_json(), end="")
    else:
        print(report.format_text())
    if args.check:
        return 0 if report.check_passed else 1
    return 0


def _cmd_guide(_args: argparse.Namespace) -> int:
    if SPEC_GUIDE_PATH.exists():
        print(SPEC_GUIDE_PATH.read_text(encoding="utf-8"))
        return 0
    print(f"Spec guide not found at {SPEC_GUIDE_PATH}", file=sys.stderr)
    return 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="verleank",
        description="Verified Python/Lean/Rust specification, PBT, FFI, and audit CLI.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_init = sub.add_parser("init", help="Create a new verleank project directory")
    p_init.add_argument("dir", help="Path to new project directory")
    p_init.add_argument(
        "--spec",
        choices=["python", "lean", "rust"],
        default="python",
        help="Specification language: `python` (default), `lean`, or `rust` (requires `--impl rust`)",
    )
    p_init.add_argument(
        "--impl",
        choices=["lean", "rust", "python"],
        default="lean",
        help="Implementation language: `lean` (default), `rust` (Charon + Aeneas), or `python`",
    )
    p_init.add_argument(
        "--spec-mode",
        choices=["idiomatic", "extend", "direct"],
        default=None,
        help=(
            "How `lean/Spec.lean` relates to a Python/Rust spec: "
            "`idiomatic` (agent writes Spec.lean + ↔ SpecEquiv; default for `--spec python`), "
            "`extend` (user owns & locks Spec.lean + one-way → SpecEquiv + extra targets/props), or "
            "`direct` (no Spec.lean; default for `--spec rust`). Not applicable to `--spec lean`."
        ),
    )
    p_init.add_argument("--name", default=None, help="Optional project name (defaults to folder name)")
    p_init.add_argument(
        "--transpiler",
        choices=["python", "native"],
        default="python",
        help="Transpiler lowering backend: `python` (default) or `native` (compiled Lean TranspilerCore .so)",
    )
    p_init.add_argument("--force", action="store_true", help="Overwrite an existing project manifest")
    p_init.add_argument(
        "--lock-impl",
        action="store_true",
        help="Verify an existing implementation as-is (locks `rust/src/` or `lean/Impl.lean`)",
    )
    p_init.add_argument(
        "--aeneas-dir",
        default=None,
        help="`--impl rust` only: path to a built Aeneas checkout (recorded in `verleank.toml`)",
    )
    p_init.set_defaults(func=_cmd_init)

    p_sync = sub.add_parser(
        "sync",
        help="Check spec, generate locked Lean spec/Challenge/PBT scaffolds and agent prompt",
    )
    p_sync.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_sync.add_argument(
        "--spec-mode",
        choices=["idiomatic", "extend", "direct"],
        default=None,
        help="Override `spec_mode` (`idiomatic`, `extend`, or `direct`; e.g. graduate `idiomatic` → `extend`)",
    )
    p_sync.add_argument("--no-stage1", action="store_true", help="Skip Stage 1 `ty` check")
    p_sync.add_argument("--no-compile", action="store_true", help="Skip `lake build` of ground-truth spec")
    p_sync.add_argument(
        "--transpiler",
        choices=["python", "native"],
        default=None,
        help="Override transpiler backend (`python` or `native` Lean-compiled `.so`)",
    )
    p_sync.add_argument("--aeneas-dir", default=None, help="Rust projects: path to a built Aeneas checkout")
    p_sync.set_defaults(func=_cmd_sync)

    p_translate = sub.add_parser(
        "translate",
        help="Rust projects: re-run Charon + Aeneas on `rust/` and refresh `lean/<Crate>/`",
    )
    p_translate.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_translate.add_argument("--aeneas-dir", default=None, help="Path to a built Aeneas checkout")
    p_translate.add_argument(
        "--no-compile", action="store_true", help="Skip re-checking `lean/Challenge.lean` with `lake build`"
    )
    p_translate.set_defaults(func=_cmd_translate)

    p_pbt = sub.add_parser("pbt", help="Run Hypothesis (Python), Plausible (Lean), FFI, and/or cargo (Rust) PBT")
    p_pbt.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_pbt.add_argument("--python", action="store_true", help="Run Python Hypothesis spec PBT")
    p_pbt.add_argument("--lean", action="store_true", help="Run Lean Plausible PBT (`lake test`)")
    p_pbt.add_argument("--ffi", action="store_true", help="Run Python Hypothesis FFI binary PBT")
    p_pbt.add_argument("--rust", action="store_true", help="Run Rust property tests (`cargo test`; Rust projects)")
    p_pbt.set_defaults(func=_cmd_pbt)

    p_prompt = sub.add_parser("prompt", help="Generate and print/copy the manual agent task prompt")
    p_prompt.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_prompt.add_argument(
        "--optimize",
        action="store_true",
        help="Generate a verified-optimization prompt (`prompts/optimize_task.md`) targeting `verleank bench`",
    )
    p_prompt.add_argument("--print", action="store_true", help="Print prompt to stdout")
    p_prompt.add_argument("--copy", action="store_true", help="Copy prompt to system clipboard")
    p_prompt.set_defaults(func=_cmd_prompt)

    p_ffi = sub.add_parser("ffi", help="Compile verified Lean Impl or safe Rust crate to native `.so` + Python drop-in")
    p_ffi.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_ffi.add_argument("--bench", action="store_true", help="Benchmark native `.so` vs Python oracle/SUT")
    p_ffi.add_argument(
        "--native-cpu",
        action="store_true",
        help="Rust PyO3 FFI: compile `dist/py_bridge` with `-C target-cpu=native` (enables host AVX2/NEON SIMD)",
    )
    p_ffi.add_argument(
        "--allow-unverified",
        action="store_true",
        help="Allow building FFI before Proof.lean is completed (for early testing only)",
    )
    p_ffi.add_argument("--no-pbt", action="store_true", help="Skip binary PBT after building")
    p_ffi.set_defaults(func=_cmd_ffi)

    p_bench = sub.add_parser(
        "bench",
        help="Benchmark compiled FFI drop-in against SUTs/oracles with median/p95 stats, baseline comparison & --asm",
    )
    p_bench.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_bench.add_argument(
        "--target",
        dest="targets",
        action="append",
        default=[],
        help="Limit benchmark to a specific target name (repeatable)",
    )
    p_bench.add_argument("--samples", type=int, default=None, help="Timed samples per scenario (default: 15)")
    p_bench.add_argument("--warmup-ms", type=float, default=None, help="Warmup duration in ms (default: 50)")
    p_bench.add_argument("--sample-ms", type=float, default=None, help="Target total sampling duration in ms (default: 80)")
    p_bench.add_argument("--timeout-s", type=float, default=None, help="Per-scenario SUT watchdog timeout in seconds")
    p_bench.add_argument("--compare", action="store_true", help="Show delta against saved `.verleank/bench_baseline.json`")
    p_bench.add_argument(
        "--save-baseline",
        action="store_true",
        help="Save current *verified* timings to `.verleank/bench_baseline.json`",
    )
    p_bench.add_argument(
        "--check",
        action="store_true",
        help="Exit non-zero unless verified, outputs match SUT, and `[bench].min_speedup` goals pass",
    )
    p_bench.add_argument(
        "--allow-unverified",
        action="store_true",
        help="Allow timing unverified/stale builds during fast iteration (tagged [UNVERIFIED]; fails `--check`)",
    )
    p_bench.add_argument("--asm", action="store_true", help="Rust projects: emit release assembly & DIV/SIMD summary")
    p_bench.add_argument(
        "--native-cpu",
        action="store_true",
        help="Rust `--asm`: inspect assembly compiled with `-C target-cpu=native`",
    )
    p_bench.add_argument("--json", action="store_true", help="Emit machine-readable JSON benchmark report")
    p_bench.set_defaults(func=_cmd_bench)

    p_audit = sub.add_parser("audit", help="Run full zero-trust audit and TCB footprint report")
    p_audit.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_audit.add_argument("--json", action="store_true", help="Emit machine-readable JSON report")
    p_audit.add_argument("--skip-pbt", action="store_true", help="Skip PBT suites during audit")
    p_audit.add_argument("--no-stage1", action="store_true", help="Skip Stage 1 `ty` during re-transpile")
    p_audit.add_argument(
        "--transpiler",
        choices=["python", "native"],
        default=None,
        help="Override transpiler backend for re-transpile determinism check (`python` or `native`)",
    )
    p_audit.add_argument("--aeneas-dir", default=None, help="Rust projects: path to a built Aeneas checkout")
    p_audit.add_argument(
        "--allow-unsandboxed",
        action="store_true",
        help="Run agent Lean code without the `bwrap` sandbox if it is unavailable (audit marked TAINTED)",
    )
    p_audit.add_argument(
        "--expect-fingerprint",
        default=None,
        metavar="SHA256",
        help="Fail unless the locked spec matches this human-recorded fingerprint (printed by every audit)",
    )
    p_audit.set_defaults(func=_cmd_audit)

    p_hunt = sub.add_parser(
        "hunt",
        help="Fuzz an untrusted external SUT (`pbt/sut.py`) against `spec/spec.py` to find & save bugs",
    )
    p_hunt.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_hunt.add_argument(
        "--target",
        dest="targets",
        action="append",
        default=[],
        help="Limit hunt to a specific `@target` name (repeatable)",
    )
    p_hunt.add_argument("--max-examples", type=int, default=None, help="Hypothesis example budget per target")
    p_hunt.add_argument(
        "--timeout-s",
        type=float,
        default=None,
        help="Per-call worker timeout in seconds (kills hanging C extensions via SIGKILL)",
    )
    p_hunt.add_argument("--seed", type=int, default=None, help="Optional deterministic Hypothesis seed")
    p_hunt.add_argument(
        "--python-bin",
        default=None,
        help="Path to Python interpreter for the SUT environment (e.g. a venv with numpy)",
    )
    p_hunt.add_argument(
        "--with",
        dest="packages",
        action="append",
        default=[],
        help="Extra PyPI packages passed via `uv run --with` (repeatable, e.g. `--with numpy`)",
    )
    p_hunt.add_argument(
        "--save",
        action="store_true",
        help="Persist shrunk counterexamples to `pbt/counterexamples.json`",
    )
    p_hunt.add_argument(
        "--repro",
        action="store_true",
        help="Replay saved `pbt/counterexamples.json` against `pbt/sut.py` (exits 0 iff all reproduce)",
    )
    p_hunt.add_argument(
        "--no-isolate",
        action="store_true",
        help="Run SUT calls in-process without the isolated worker subprocess",
    )
    p_hunt.add_argument(
        "--coverage",
        action="store_true",
        help="Report Python line & branch coverage (uncovered lines & partial branches) for SUT calls",
    )
    p_hunt.add_argument(
        "--coverage-module",
        dest="coverage_modules",
        action="append",
        default=[],
        help="Restrict `--coverage` output to files/modules matching substring (repeatable; implies `--coverage`)",
    )
    p_hunt.add_argument(
        "--offline",
        action="store_true",
        help="Force offline `uv` cache resolution without falling back to network",
    )
    p_hunt.add_argument("--json", action="store_true", help="Emit machine-readable JSON report")
    p_hunt.set_defaults(func=_cmd_hunt)

    p_guide = sub.add_parser("guide", help="Print the verleank Spec Writing Guide")
    p_guide.set_defaults(func=_cmd_guide)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except Exception as exc:  # noqa: BLE001
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
