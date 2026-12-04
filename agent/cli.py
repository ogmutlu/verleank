"""Command-line interface for the Antigravity Phase 3 verification & synthesis harness."""

from __future__ import annotations

import argparse
import json
import shlex
import sys
from collections.abc import Sequence
from pathlib import Path

from agent.backends import CommandBackend, OpenAICompatibleBackend, SynthesisBackend
from agent.loop import run_optimization_loop
from agent.task import ChallengeSpec, load_lean_task, load_python_task
from agent.verifier import VerifierConfig, VerifierGate
from agent.workspace import TaskWorkspace


def _cmd_prepare(args: argparse.Namespace) -> int:
    task = load_python_task(
        name=args.name,
        py_path=Path(args.py),
        namespace=args.namespace,
        required_theorems=(args.theorem,) if args.theorem else (f"{args.namespace}.correct",),
        run_stage1=not args.no_stage1,
        run_pbt=args.run_pbt,
    )
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(task.spec_lean, encoding="utf-8")
    summary = {
        "name": task.name,
        "out": str(out_path),
        "spec_sha256": task.spec_sha256,
        "uses_pycompat": task.uses_pycompat,
        "python_pbt_summary": task.python_pbt_summary,
    }
    print(json.dumps(summary, indent=2))
    return 0


def _cmd_verify(args: argparse.Namespace) -> int:
    challenge: ChallengeSpec | None = None
    if args.challenge:
        challenge = ChallengeSpec(
            challenge_lean=Path(args.challenge).read_text(encoding="utf-8"),
            theorem_names=tuple(args.theorem),
            definition_names=tuple(args.definition),
        )
    task = load_lean_task(
        name=args.name,
        spec_path=Path(args.spec),
        required_theorems=tuple(args.theorem),
        required_definitions=tuple(args.definition),
        challenge=challenge,
    )
    impl_text = Path(args.impl).read_text(encoding="utf-8")
    proof_text = Path(args.proof).read_text(encoding="utf-8")
    cfg = VerifierConfig(
        run_pbt=False,
        run_comparator=challenge is not None and not args.no_comparator,
        run_benchmark=False,
    )
    with TaskWorkspace.create(task) as ws:
        ws.write_candidate(impl_text, proof_text)
        res = VerifierGate(cfg).verify(ws)
    print(res.format_feedback())
    return 0 if res.accepted else 1


def _cmd_run(args: argparse.Namespace) -> int:
    challenge: ChallengeSpec | None = None
    if args.challenge:
        challenge = ChallengeSpec(
            challenge_lean=Path(args.challenge).read_text(encoding="utf-8"),
            theorem_names=tuple(args.theorem),
            definition_names=tuple(args.definition),
        )
    spec_path = Path(args.spec)
    if spec_path.suffix == ".py":
        task = load_python_task(
            name=args.name,
            py_path=spec_path,
            namespace=args.namespace,
            required_theorems=tuple(args.theorem),
            required_definitions=tuple(args.definition),
            challenge=challenge,
            description=args.description,
        )
    else:
        task = load_lean_task(
            name=args.name,
            spec_path=spec_path,
            required_theorems=tuple(args.theorem),
            required_definitions=tuple(args.definition),
            challenge=challenge,
            description=args.description,
        )

    backend: SynthesisBackend
    if args.backend == "openai":
        backend = OpenAICompatibleBackend(model=args.model, base_url=args.base_url)
    else:
        backend = CommandBackend(shlex.split(args.command))

    report = run_optimization_loop(
        task,
        backend,
        max_iterations=args.max_iters,
        keep_workspace=bool(args.out_dir),
        work_dir=Path(args.out_dir) if args.out_dir else None,
    )
    print(report.format_summary())
    return 0 if report.succeeded else 1


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m agent",
        description="Antigravity Lean 4.36.0 verified optimization & proof repair harness.",
    )
    sub = parser.add_subparsers(dest="subcommand", required=True)

    p_prep = sub.add_parser("prepare", help="Check & transpile a Python spec into read-only Spec.lean")
    p_prep.add_argument("--name", required=True)
    p_prep.add_argument("--py", required=True)
    p_prep.add_argument("--out", required=True)
    p_prep.add_argument("--namespace", default="TaskSpec")
    p_prep.add_argument("--theorem", default="")
    p_prep.add_argument("--no-stage1", action="store_true")
    p_prep.add_argument("--run-pbt", action="store_true")
    p_prep.set_defaults(func=_cmd_prepare)

    p_ver = sub.add_parser("verify", help="Run the anti-cheating VerifierGate on Spec/Impl/Proof")
    p_ver.add_argument("--name", default="cli_verify")
    p_ver.add_argument("--spec", required=True)
    p_ver.add_argument("--impl", required=True)
    p_ver.add_argument("--proof", required=True)
    p_ver.add_argument("--theorem", action="append", required=True)
    p_ver.add_argument("--def", dest="definition", action="append", default=[])
    p_ver.add_argument("--challenge", default="")
    p_ver.add_argument("--no-comparator", action="store_true")
    p_ver.set_defaults(func=_cmd_verify)

    p_run = sub.add_parser("run", help="Run iterative synthesis & proof repair loop")
    p_run.add_argument("--name", required=True)
    p_run.add_argument("--spec", required=True, help="Path to read-only Spec.lean or spec.py")
    p_run.add_argument("--theorem", action="append", required=True)
    p_run.add_argument("--def", dest="definition", action="append", default=[])
    p_run.add_argument("--challenge", default="")
    p_run.add_argument("--namespace", default="TaskSpec")
    p_run.add_argument("--description", default="")
    p_run.add_argument("--backend", choices=["openai", "cmd"], default="openai")
    p_run.add_argument("--model", default="gpt-4.1")
    p_run.add_argument("--base-url", default=None)
    p_run.add_argument("--command", default="")
    p_run.add_argument("--max-iters", type=int, default=5)
    p_run.add_argument("--out-dir", default="")
    p_run.set_defaults(func=_cmd_run)

    parsed = parser.parse_args(argv)
    return int(parsed.func(parsed))


if __name__ == "__main__":
    sys.exit(main())
