"""Antigravity Phase 3: AI Optimization, Anti-Cheating Verifier Gate, and Proof Repair Loop."""

from agent.backends import (
    CommandBackend,
    OpenAICompatibleBackend,
    ScriptedBackend,
    SynthesisBackend,
)
from agent.benchmark import BenchmarkResult, run_benchmark
from agent.diagnostics import (
    ALLOWED_STANDARD_AXIOMS,
    AxiomReport,
    LeanDiagnostic,
    PlausibleFailure,
    parse_lean_diagnostics,
    parse_plausible_output,
    parse_print_axioms,
)
from agent.loop import AttemptRecord, LoopReport, run_optimization_loop
from agent.prompts import (
    CandidatePatch,
    SynthesisRequest,
    build_synthesis_request,
    load_style_guide,
    parse_candidate_response,
)
from agent.task import (
    BenchmarkSpec,
    ChallengeSpec,
    OptimizationTask,
    PBTSpec,
    TaskPreparationError,
    load_lean_task,
    load_python_task,
    make_lean_benchmark_source,
)
from agent.verifier import (
    SourceViolation,
    VerificationResult,
    VerifierConfig,
    VerifierGate,
    scan_banned_constructs,
)
from agent.workspace import TaskWorkspace

__all__ = [
    "ALLOWED_STANDARD_AXIOMS",
    "AttemptRecord",
    "AxiomReport",
    "BenchmarkResult",
    "BenchmarkSpec",
    "CandidatePatch",
    "ChallengeSpec",
    "CommandBackend",
    "LeanDiagnostic",
    "LoopReport",
    "OpenAICompatibleBackend",
    "OptimizationTask",
    "PBTSpec",
    "PlausibleFailure",
    "ScriptedBackend",
    "SourceViolation",
    "SynthesisBackend",
    "SynthesisRequest",
    "TaskPreparationError",
    "TaskWorkspace",
    "VerificationResult",
    "VerifierConfig",
    "VerifierGate",
    "build_synthesis_request",
    "load_lean_task",
    "load_python_task",
    "load_style_guide",
    "make_lean_benchmark_source",
    "parse_candidate_response",
    "parse_lean_diagnostics",
    "parse_plausible_output",
    "parse_print_axioms",
    "run_benchmark",
    "run_optimization_loop",
    "scan_banned_constructs",
]
