"""Pluggable synthesis backends for the Lean 4 optimization & proof repair loop."""

from __future__ import annotations

import json
import os
import subprocess
import urllib.request
from collections.abc import Callable, Sequence
from typing import Protocol

from agent.prompts import CandidatePatch, SynthesisRequest, parse_candidate_response


class SynthesisBackend(Protocol):
    """Protocol implemented by LLM, CLI, or deterministic test backends."""

    def propose(self, request: SynthesisRequest) -> CandidatePatch:
        """Propose a candidate `(Impl.lean, Proof.lean)` for the current iteration."""
        ...


class ScriptedBackend:
    """Deterministic backend replaying scripted patches or calling a repair callback.

    Records every received `SynthesisRequest` so automated tests can inspect the exact
    structured feedback (PBT counterexamples, `vcgen` goals, security rejections) fed back
    at each turn.
    """

    def __init__(
        self,
        patches: Sequence[CandidatePatch] | None = None,
        *,
        callback: Callable[[SynthesisRequest], CandidatePatch] | None = None,
    ) -> None:
        if (patches is None) == (callback is None):
            raise ValueError("Provide exactly one of `patches` or `callback`.")
        self._patches = list(patches) if patches is not None else None
        self._callback = callback
        self.requests: list[SynthesisRequest] = []

    def propose(self, request: SynthesisRequest) -> CandidatePatch:
        self.requests.append(request)
        if self._callback is not None:
            return self._callback(request)
        assert self._patches is not None
        idx = min(len(self.requests) - 1, len(self._patches) - 1)
        return self._patches[idx]


class OpenAICompatibleBackend:
    """Stdlib-only client for any OpenAI-compatible `/chat/completions` API endpoint."""

    def __init__(
        self,
        *,
        model: str,
        api_key: str | None = None,
        base_url: str | None = None,
        temperature: float = 0.0,
        timeout_s: float = 120.0,
    ) -> None:
        self.model = model
        self.api_key = api_key or os.environ.get("OPENAI_API_KEY", "")
        self.base_url = (
            base_url or os.environ.get("OPENAI_BASE_URL", "https://api.openai.com/v1")
        ).rstrip("/")
        self.temperature = temperature
        self.timeout_s = timeout_s

    def propose(self, request: SynthesisRequest) -> CandidatePatch:
        url = f"{self.base_url}/chat/completions"
        payload = {
            "model": self.model,
            "temperature": self.temperature,
            "messages": [
                {"role": "system", "content": request.system_prompt},
                {"role": "user", "content": request.user_prompt},
            ],
        }
        body = json.dumps(payload).encode("utf-8")
        headers = {"Content-Type": "application/json"}
        if self.api_key:
            headers["Authorization"] = f"Bearer {self.api_key}"
        req = urllib.request.Request(url, data=body, headers=headers, method="POST")
        with urllib.request.urlopen(req, timeout=self.timeout_s) as resp:  # noqa: S310
            raw = json.loads(resp.read().decode("utf-8"))
        content = str(raw["choices"][0]["message"]["content"])
        return parse_candidate_response(content)


class CommandBackend:
    """Pluggable external CLI backend receiving JSON on stdin and printing JSON or Lean sections."""

    def __init__(self, command: Sequence[str], *, timeout_s: float = 180.0) -> None:
        self.command = list(command)
        self.timeout_s = timeout_s

    def propose(self, request: SynthesisRequest) -> CandidatePatch:
        payload = {
            "task_name": request.task.name,
            "iteration": request.iteration,
            "max_iterations": request.max_iterations,
            "system_prompt": request.system_prompt,
            "user_prompt": request.user_prompt,
            "feedback": (
                request.previous_result.format_feedback()
                if request.previous_result is not None
                else None
            ),
        }
        proc = subprocess.run(
            self.command,
            input=json.dumps(payload),
            capture_output=True,
            text=True,
            timeout=self.timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"CommandBackend `{self.command}` failed (exit {proc.returncode}): {proc.stderr}"
            )
        stdout = proc.stdout.strip()
        if stdout.startswith("{"):
            data = json.loads(stdout)
            return CandidatePatch(
                impl_lean=str(data["impl_lean"]),
                proof_lean=str(data["proof_lean"]),
                notes=str(data.get("notes", "")),
            )
        return parse_candidate_response(stdout)
