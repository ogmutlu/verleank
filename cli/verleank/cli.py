"""Command-line interface for `verleank` verified Python/Lean projects.

Commands:
  verleank init <dir> [--from python|lean] [--name NAME] [--direct] [--force]
  verleank sync [dir] [--no-compile]
  verleank pbt [dir] [--python] [--lean] [--ffi]
  verleank prompt [dir] [--print | --copy]
  verleank ffi [dir] [--bench] [--allow-unverified] [--no-pbt]
  verleank audit [dir] [--json] [--skip-pbt]
  verleank guide
"""

from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

from verleank.audit import audit_project, format_audit_json
from verleank.ffi_cmd import build_project_ffi
from verleank.manifest import OriginKind, TargetSpec, TranspilerMode, load_manifest
from verleank.pbt_runner import run_pbt
from verleank.prompt_gen import write_agent_prompt
from verleank.scaffold import REPO_ROOT, init_project, sync_project

SPEC_GUIDE_PATH = REPO_ROOT / "docs" / "spec_guide.md"


def _pbt_plan_line(t: TargetSpec, origin: OriginKind) -> str:
    ora = t.effective_oracle
    if origin == "lean":
        if ora is not None and t.body == "executable":
            return f"Lean Plausible refines `{t.name}_spec`"
        if t.contract == "bool":
            return f"Lean Plausible checks `{t.name}_post` directly"
        if ora is not None:
            return f"Lean Plausible compares against oracle `{ora}` ({t.pbt_relation})"
        return "Lean proof-only `Prop` (add custom bounded checks in `lean/PBT.lean` if desired)"

    if t.impl == "python":
        if t.oracle is not None:
            return (
                f"Step 0 fuzzes `{t.name}` vs oracle `{t.oracle}` ({t.pbt_relation}); "
                f"Lean Plausible & FFI check transpiled Python body"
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


def _cmd_init(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    origin: OriginKind = "lean" if args.origin == "lean" else "python"
    transpiler_mode: TranspilerMode = "native" if args.transpiler == "native" else "python"
    idiomatic = False if args.direct else (origin == "python")
    manifest = init_project(
        proj_dir,
        origin=origin,
        name=args.name,
        idiomatic_spec=idiomatic,
        transpiler=transpiler_mode,
        force=args.force,
    )
    print(f"Initialized verleank project `{manifest.name}` ({origin}) at {proj_dir.resolve()}")
    if origin == "python":
        print(f"  1. Edit your specification: {proj_dir / 'spec' / 'spec.py'}")
    else:
        print(f"  1. Edit your specification: {proj_dir / 'lean' / 'Spec.lean'}")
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
    report = sync_project(
        proj_dir,
        run_stage1=not args.no_stage1,
        compile_lean=not args.no_compile,
        transpiler=transpiler_opt,
    )
    m = report.manifest
    trans_suffix = f", transpiler: {m.transpiler}" if m.origin == "python" else ""
    print(f"Synced `{m.name}` ({m.origin}, mode: {m.mode_summary}{trans_suffix})")
    for t in m.targets:
        print(f"  Target: {t.name}")
        print(f"    body:     {t.body}")
        impl_note = " (verify transpiled Python body directly)" if t.impl == "python" else ""
        print(f"    impl:     {t.impl}{impl_note}")
        reason_suffix = f" ({t.contract_reason})" if t.contract_reason else ""
        print(f"    contract: {t.contract}{reason_suffix}")
        if t.lean_spec:
            print("    spec:     extended in lean/Spec.lean (Spec → GeneratedSpec)")
        if t.prop_tip:
            print(f"    hint:     {t.prop_tip}")
        if t.oracle is not None:
            ora_display = f"{t.oracle} (Python-only)"
        else:
            ora_display = "self" if t.body == "executable" else "none"
        print(f"    oracle:   {ora_display}")
        print(f"    PBT plan: {_pbt_plan_line(t, m.origin)}")
    for note in report.notes:
        print(f"  Note: {note}")
    print(f"  Locked:   {', '.join(sorted(report.locked_files.keys()))}")
    if report.prompt_path is not None:
        print(f"  Prompt:   {report.prompt_path}")
    if report.lean_compile_checked:
        print("  Lean:     ground-truth spec compiled cleanly (0 errors)")
    return 0


def _cmd_pbt(args: argparse.Namespace) -> int:
    proj_dir = Path(args.dir)
    report = run_pbt(proj_dir, python=args.python, lean=args.lean, ffi=args.ffi)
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
    prompt_path = write_agent_prompt(proj_dir, manifest)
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
    )
    print(f"Built native FFI library: {report.built.so_path}")
    print(f"Generated Python drop-in: {report.built.wrapper_path}")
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
    )
    if args.json:
        print(format_audit_json(report), end="")
    else:
        print(report.format_text())
    return 0 if report.passed else 1


def _cmd_guide(_args: argparse.Namespace) -> int:
    if SPEC_GUIDE_PATH.exists():
        print(SPEC_GUIDE_PATH.read_text(encoding="utf-8"))
        return 0
    print(f"Spec guide not found at {SPEC_GUIDE_PATH}", file=sys.stderr)
    return 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="verleank",
        description="Verified Python/Lean specification, PBT, FFI, and audit CLI.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_init = sub.add_parser("init", help="Create a new verleank project directory")
    p_init.add_argument("dir", help="Path to new project directory")
    p_init.add_argument("--from", dest="origin", choices=["python", "lean"], default="python")
    p_init.add_argument("--name", default=None, help="Optional project name (defaults to folder name)")
    p_init.add_argument(
        "--direct",
        action="store_true",
        help="Skip idiomatic Spec.lean / SpecEquiv.lean and verify directly against GeneratedSpec.lean",
    )
    p_init.add_argument(
        "--transpiler",
        choices=["python", "native"],
        default="python",
        help="Transpiler lowering backend: `python` (default) or `native` (compiled Lean TranspilerCore .so)",
    )
    p_init.add_argument("--force", action="store_true", help="Overwrite an existing project manifest")
    p_init.set_defaults(func=_cmd_init)

    p_sync = sub.add_parser(
        "sync",
        help="Check spec, generate locked Lean spec/Challenge/PBT scaffolds and agent prompt",
    )
    p_sync.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_sync.add_argument("--no-stage1", action="store_true", help="Skip Stage 1 `ty` check")
    p_sync.add_argument("--no-compile", action="store_true", help="Skip `lake build` of ground-truth spec")
    p_sync.add_argument(
        "--transpiler",
        choices=["python", "native"],
        default=None,
        help="Override transpiler backend (`python` or `native` Lean-compiled `.so`)",
    )
    p_sync.set_defaults(func=_cmd_sync)

    p_pbt = sub.add_parser("pbt", help="Run Hypothesis (Python), Plausible (Lean), and/or FFI PBT")
    p_pbt.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_pbt.add_argument("--python", action="store_true", help="Run Python Hypothesis spec PBT")
    p_pbt.add_argument("--lean", action="store_true", help="Run Lean Plausible PBT (`lake test`)")
    p_pbt.add_argument("--ffi", action="store_true", help="Run Python Hypothesis FFI binary PBT")
    p_pbt.set_defaults(func=_cmd_pbt)

    p_prompt = sub.add_parser("prompt", help="Generate and print/copy the manual agent task prompt")
    p_prompt.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_prompt.add_argument("--print", action="store_true", help="Print prompt to stdout")
    p_prompt.add_argument("--copy", action="store_true", help="Copy prompt to system clipboard")
    p_prompt.set_defaults(func=_cmd_prompt)

    p_ffi = sub.add_parser("ffi", help="Compile verified Lean Impl to native `.so` + Python drop-in")
    p_ffi.add_argument("dir", nargs="?", default=".", help="Project directory (default: .)")
    p_ffi.add_argument("--bench", action="store_true", help="Benchmark native `.so` vs Python oracle")
    p_ffi.add_argument(
        "--allow-unverified",
        action="store_true",
        help="Allow building FFI before Proof.lean is completed (for early testing only)",
    )
    p_ffi.add_argument("--no-pbt", action="store_true", help="Skip binary PBT after building")
    p_ffi.set_defaults(func=_cmd_ffi)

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
    p_audit.set_defaults(func=_cmd_audit)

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
