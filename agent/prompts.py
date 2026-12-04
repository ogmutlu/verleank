"""Prompt and repair-feedback builder for the Lean 4.36.0 synthesis & verification loop."""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

from agent.task import OptimizationTask
from agent.verifier import VerificationResult

STYLE_GUIDE_PATH = Path(__file__).resolve().parent / "style_guide.md"

_SECTION_RE = re.compile(
    r"===\s*IMPL\.LEAN\s*===\s*(?P<impl>.*?)\s*===\s*PROOF\.LEAN\s*===\s*(?P<proof>.*)",
    re.DOTALL | re.IGNORECASE,
)
_FENCE_RE = re.compile(r"```(?:lean4?|lean)?\s*\n(.*?)\n```", re.DOTALL)


def load_style_guide() -> str:
    """Load the curated Lean 4.36.0 performance & verification style guide."""
    return STYLE_GUIDE_PATH.read_text(encoding="utf-8")


@dataclass(frozen=True)
class CandidatePatch:
    """Single synthesized candidate `(Impl.lean, Proof.lean)` proposed by a backend."""

    impl_lean: str
    proof_lean: str
    notes: str = ""


@dataclass(frozen=True)
class SynthesisRequest:
    """Structured prompt payload passed to a `SynthesisBackend` on each loop iteration."""

    task: OptimizationTask
    iteration: int
    max_iterations: int
    system_prompt: str
    user_prompt: str
    previous_impl: str | None = None
    previous_proof: str | None = None
    previous_result: VerificationResult | None = None


def build_synthesis_request(
    task: OptimizationTask,
    *,
    iteration: int,
    max_iterations: int,
    previous_impl: str | None = None,
    previous_proof: str | None = None,
    previous_result: VerificationResult | None = None,
) -> SynthesisRequest:
    """Assemble the system prompt (style guide + format rules) and iteration user prompt."""
    style_guide = load_style_guide()
    system_prompt = (
        "You are a Lean 4.36.0 formal verification and performance engineering agent.\n"
        "Your job is to synthesize a fast, total, idiomatic `TaskImpl.lean` and a complete,\n"
        "zero-`sorry`, standard-axiom proof `TaskProof.lean` against a strictly read-only\n"
        "`TaskSpec.lean`.\n\n"
        "Follow this style guide strictly:\n\n"
        f"{style_guide}\n\n"
        "Output format: respond with EXACTLY two delimited sections:\n"
        "=== IMPL.LEAN ===\n"
        "<full Lean 4.36.0 source of TaskImpl.lean>\n"
        "=== PROOF.LEAN ===\n"
        "<full Lean 4.36.0 source of TaskProof.lean>\n"
    )

    sections: list[str] = [
        f"# Task: {task.name} (source: {task.source_kind}, iteration {iteration}/{max_iterations})",
    ]
    if task.description:
        sections.append(f"## Goal\n{task.description}")

    sections.append(
        "## Required Declarations\n"
        f"- Spec module (read-only): `{task.spec_module}` (SHA-256: `{task.spec_sha256[:16]}...`)\n"
        f"- Implementation module to write: `{task.impl_module}`\n"
        f"- Proof module to write: `{task.proof_module}`\n"
        f"- PyCompat allowed: `{task.uses_pycompat}`\n"
        f"- Required definitions: `{list(task.required_definitions)}`\n"
        f"- Required theorems: `{list(task.required_theorems)}`"
    )

    sections.append(f"## Read-Only `{task.spec_module}.lean`\n```lean\n{task.spec_lean.rstrip()}\n```")

    if task.challenge is not None:
        sections.append(
            "## Exact Required Signatures (`TaskChallenge.lean` — verified by `lake comparator`)\n"
            f"```lean\n{task.challenge.challenge_lean.rstrip()}\n```"
        )

    if task.python_source is not None:
        sections.append(
            "## Original Python Specification (Domain Context Only)\n"
            f"```python\n{task.python_source.rstrip()}\n```"
        )

    if previous_result is not None:
        sections.append(
            "## Feedback From Previous Attempt (Fix ALL Reported Issues)\n"
            f"{previous_result.format_feedback()}"
        )
    if previous_impl is not None:
        sections.append(f"## Previous `{task.impl_module}.lean`\n```lean\n{previous_impl.rstrip()}\n```")
    if previous_proof is not None:
        sections.append(f"## Previous `{task.proof_module}.lean`\n```lean\n{previous_proof.rstrip()}\n```")

    return SynthesisRequest(
        task=task,
        iteration=iteration,
        max_iterations=max_iterations,
        system_prompt=system_prompt,
        user_prompt="\n\n".join(sections) + "\n",
        previous_impl=previous_impl,
        previous_proof=previous_proof,
        previous_result=previous_result,
    )


def _strip_single_fence(block: str) -> str:
    stripped = block.strip()
    m = _FENCE_RE.fullmatch(stripped)
    if m:
        return m.group(1).strip() + "\n"
    return stripped + "\n"


def parse_candidate_response(text: str) -> CandidatePatch:
    """Parse `(Impl.lean, Proof.lean)` from delimited sections or two fenced Lean blocks."""
    m = _SECTION_RE.search(text)
    if m:
        return CandidatePatch(
            impl_lean=_strip_single_fence(m.group("impl")),
            proof_lean=_strip_single_fence(m.group("proof")),
        )
    fences = _FENCE_RE.findall(text)
    if len(fences) >= 2:
        return CandidatePatch(
            impl_lean=fences[0].strip() + "\n",
            proof_lean=fences[1].strip() + "\n",
        )
    raise ValueError(
        "Could not parse candidate response: expected `=== IMPL.LEAN ===` / `=== PROOF.LEAN ===` "
        "sections or at least two fenced ```lean code blocks."
    )
