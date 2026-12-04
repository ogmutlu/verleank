"""Iterative AI optimization & proof repair loop backed by `VerifierGate`."""

from __future__ import annotations

import time
from dataclasses import dataclass
from pathlib import Path

from agent.backends import SynthesisBackend
from agent.prompts import CandidatePatch, build_synthesis_request
from agent.task import OptimizationTask
from agent.verifier import VerificationResult, VerifierConfig, VerifierGate
from agent.workspace import TaskWorkspace


@dataclass(frozen=True)
class AttemptRecord:
    """Record of a single synthesis-and-verification iteration."""

    iteration: int
    patch: CandidatePatch
    result: VerificationResult
    elapsed_s: float


@dataclass(frozen=True)
class LoopReport:
    """End-to-end outcome of `run_optimization_loop`."""

    task_name: str
    succeeded: bool
    attempts: tuple[AttemptRecord, ...]
    final_impl: str
    final_proof: str
    final_result: VerificationResult
    workspace_dir: Path | None = None

    def format_summary(self) -> str:
        status = "SUCCEEDED" if self.succeeded else "FAILED"
        lines = [
            f"Optimization loop {status} for `{self.task_name}` in {len(self.attempts)} attempt(s).",
        ]
        for rec in self.attempts:
            tag = "ACCEPT" if rec.result.accepted else f"REJECT({rec.result.failed_stage})"
            lines.append(f"  iter {rec.iteration} [{rec.elapsed_s:.2f}s] {tag}: {rec.result.summary}")
        if self.final_result.benchmark is not None and self.final_result.benchmark.ran:
            lines.append(f"  benchmark: {self.final_result.benchmark.format_summary()}")
        return "\n".join(lines)


def run_optimization_loop(
    task: OptimizationTask,
    backend: SynthesisBackend,
    *,
    max_iterations: int = 5,
    verifier_config: VerifierConfig | None = None,
    workspace: TaskWorkspace | None = None,
    work_dir: Path | None = None,
    keep_workspace: bool = False,
) -> LoopReport:
    """Run the synthesize -> verify -> repair loop until `VerifierGate` accepts or budget ends.

    If `workspace` is supplied, the loop stages `task` into that workspace (allowing fast reuse
    of prebuilt `SpecCore`/`PyCompat`/`Plausible` `.olean` artifacts) and leaves cleanup to the
    caller. Otherwise it creates a fresh isolated `TaskWorkspace` and cleans it up unless
    `keep_workspace=True`.
    """
    if max_iterations < 1:
        raise ValueError("`max_iterations` must be >= 1.")

    gate = VerifierGate(verifier_config)
    owns_ws = workspace is None
    ws = workspace if workspace is not None else TaskWorkspace.create(task, work_dir=work_dir)
    if workspace is not None:
        ws.stage_task(task)

    attempts: list[AttemptRecord] = []
    prev_impl: str | None = None
    prev_proof: str | None = None
    prev_result: VerificationResult | None = None

    try:
        for iteration in range(1, max_iterations + 1):
            t0 = time.monotonic()
            request = build_synthesis_request(
                task,
                iteration=iteration,
                max_iterations=max_iterations,
                previous_impl=prev_impl,
                previous_proof=prev_proof,
                previous_result=prev_result,
            )
            patch = backend.propose(request)
            ws.write_candidate(patch.impl_lean, patch.proof_lean)
            result = gate.verify(ws)
            elapsed = time.monotonic() - t0
            attempts.append(
                AttemptRecord(
                    iteration=iteration,
                    patch=patch,
                    result=result,
                    elapsed_s=elapsed,
                )
            )
            prev_impl = patch.impl_lean
            prev_proof = patch.proof_lean
            prev_result = result
            if result.accepted:
                break

        assert prev_impl is not None and prev_proof is not None and prev_result is not None
        return LoopReport(
            task_name=task.name,
            succeeded=prev_result.accepted,
            attempts=tuple(attempts),
            final_impl=prev_impl,
            final_proof=prev_proof,
            final_result=prev_result,
            workspace_dir=ws.root if (keep_workspace or not owns_ws) else None,
        )
    finally:
        if owns_ws and not keep_workspace:
            ws.cleanup()
