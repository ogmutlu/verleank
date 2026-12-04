"""Structured parser for Lean 4.36.0 compiler diagnostics, `vcgen` goals, `Plausible` PBT, and axioms."""

from __future__ import annotations

import re
from dataclasses import dataclass, field

ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_DIAG_HEADER_RE = re.compile(
    r"^(?:(?P<sev_pre>error|warning|info):\s+)?"
    r"(?P<file>[^\s:]+\.lean):(?P<line>\d+):(?P<col>\d+):\s*"
    r"(?:(?P<sev_post>error|warning|info):\s*)?(?P<msg>.*)$"
)
_LAKE_ERROR_RE = re.compile(r"^error:\s*(?P<msg>.+)$")
_AXIOM_LINE_RE = re.compile(
    r"^'(?P<name>[^']+)' depends on axioms:\s*\[(?P<axioms>[^\]]*)\]\s*$"
)
_NO_AXIOM_LINE_RE = re.compile(
    r"^'(?P<name>[^']+)' does not depend on any axioms\s*$"
)
_VC_CASE_RE = re.compile(r"^case\s+(?P<case>vc\d+[^\s]*)", re.MULTILINE)


@dataclass(frozen=True)
class LeanDiagnostic:
    """Single structured Lean compiler diagnostic."""

    file: str
    line: int
    col: int
    severity: str
    category: str
    message: str
    unsolved_goals: tuple[str, ...] = ()

    def format_compact(self) -> str:
        loc = f"{self.file}:{self.line}:{self.col}" if self.line > 0 else self.file
        head = f"[{self.severity}/{self.category}] {loc}: {self.message}"
        if self.unsolved_goals:
            goals = "\n".join(self.unsolved_goals[:3])
            return f"{head}\nUnsolved goals:\n{goals}"
        return head


@dataclass(frozen=True)
class PlausibleFailure:
    """Single counterexample or failure parsed from `SpecCore.PBT` output."""

    property_name: str
    details: str


@dataclass(frozen=True)
class AxiomReport:
    """Parsed `#print axioms` output for a theorem or definition."""

    declaration: str
    axioms: tuple[str, ...]
    non_standard: tuple[str, ...] = field(default_factory=tuple)

    @property
    def ok(self) -> bool:
        return len(self.non_standard) == 0


def classify_diagnostic(message: str) -> str:
    """Classify a Lean 4.36.0 error/warning into a repair-actionable category."""
    low = message.lower()
    if "declaration uses `sorry`" in low or "declaration uses 'sorry'" in low:
        return "sorry_detected"
    if "unsolved goals" in low:
        if _VC_CASE_RE.search(message) or "vcgen" in low or "postcond" in low:
            return "vcgen_unsolved_goal"
        return "unsolved_goals"
    if "failed to show termination" in low or "decreasing" in low or "well-founded" in low:
        return "termination_error"
    if "type mismatch" in low or "application type mismatch" in low:
        return "type_mismatch"
    if "unknown identifier" in low or "unknown constant" in low or "unknown module" in low:
        return "unknown_identifier"
    if "failed to synthesize" in low:
        return "instance_synthesis"
    if "unexpected token" in low or "expected" in low and "syntax" in low:
        return "syntax_error"
    if "tactic `" in low or "grind" in low or "omega could not prove" in low or "simp" in low:
        return "tactic_failure"
    return "lean_error"


def _extract_unsolved_goals(body: str) -> tuple[str, ...]:
    """Extract individual goal blocks (especially `case vcN` blocks) from a Lean message."""
    if "⊢" not in body:
        return ()
    blocks: list[str] = []
    current: list[str] = []
    in_goal = False
    for line in body.splitlines():
        if line.startswith("case ") or line.startswith("⊢ ") or (in_goal and line.strip() != ""):
            if line.startswith("case ") and current:
                blocks.append("\n".join(current).strip())
                current = [line]
                in_goal = True
            else:
                current.append(line)
                in_goal = True
        elif in_goal and line.strip() == "":
            if current:
                blocks.append("\n".join(current).strip())
                current = []
            in_goal = False
    if current:
        blocks.append("\n".join(current).strip())
    return tuple(b for b in blocks if "⊢" in b)


def parse_lean_diagnostics(output: str) -> list[LeanDiagnostic]:
    """Parse multi-line `lake build` / `lean` compiler diagnostics into structured records."""
    diags: list[LeanDiagnostic] = []
    lines = output.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        m = _DIAG_HEADER_RE.match(line)
        if m and (m.group("sev_pre") or m.group("sev_post")):
            file_path = m.group("file")
            line_no = int(m.group("line"))
            col_no = int(m.group("col"))
            severity = m.group("sev_pre") or m.group("sev_post") or "error"
            msg_lines = [m.group("msg")]
            i += 1
            while i < len(lines):
                nxt = lines[i]
                if (
                    _DIAG_HEADER_RE.match(nxt)
                    or nxt.startswith("error: Lean exited")
                    or nxt.startswith("✖ ")
                    or nxt.startswith("✔ ")
                    or nxt.startswith("⚠ ")
                    or nxt.startswith("Build completed")
                    or nxt.startswith("Some required builds logged failures")
                ):
                    break
                msg_lines.append(nxt)
                i += 1
            full_msg = "\n".join(msg_lines).strip()
            cat = classify_diagnostic(full_msg)
            goals = _extract_unsolved_goals(full_msg)
            diags.append(
                LeanDiagnostic(
                    file=file_path,
                    line=line_no,
                    col=col_no,
                    severity=severity,
                    category=cat,
                    message=full_msg,
                    unsolved_goals=goals,
                )
            )
            continue

        m_lake = _LAKE_ERROR_RE.match(line)
        if m_lake and not line.startswith("error: Lean exited") and not line.startswith("error: build failed"):
            msg = m_lake.group("msg").strip()
            diags.append(
                LeanDiagnostic(
                    file="<lake>",
                    line=0,
                    col=0,
                    severity="error",
                    category=classify_diagnostic(msg),
                    message=msg,
                )
            )
        i += 1
    return diags


def parse_plausible_output(output: str) -> tuple[int, int, list[PlausibleFailure]]:
    """Parse `SpecCore.PBT.runSuite` output into `(passed, failed, failures)`."""
    passed = 0
    failed = 0
    failures: list[PlausibleFailure] = []
    lines = output.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        if line.startswith("[PASS]"):
            passed += 1
            i += 1
        elif line.startswith("[FAIL]"):
            failed += 1
            prop_name = line[len("[FAIL]") :].strip()
            detail_lines: list[str] = []
            i += 1
            while i < len(lines):
                nxt = lines[i].strip()
                if (
                    nxt.startswith("[PASS]")
                    or nxt.startswith("[FAIL]")
                    or nxt.startswith("PBT Summary:")
                ):
                    break
                if nxt:
                    detail_lines.append(nxt)
                i += 1
            failures.append(
                PlausibleFailure(
                    property_name=prop_name,
                    details="\n".join(detail_lines) if detail_lines else prop_name,
                )
            )
        else:
            i += 1
    return passed, failed, failures


def parse_print_axioms(
    output: str,
    allowed_axioms: frozenset[str] = ALLOWED_STANDARD_AXIOMS,
) -> list[AxiomReport]:
    """Parse `#print axioms <decl>` stdout lines into structured `AxiomReport` records."""
    reports: list[AxiomReport] = []
    for raw in output.splitlines():
        line = raw.strip()
        m_none = _NO_AXIOM_LINE_RE.match(line)
        if m_none:
            reports.append(AxiomReport(declaration=m_none.group("name"), axioms=(), non_standard=()))
            continue
        m = _AXIOM_LINE_RE.match(line)
        if m:
            decl = m.group("name")
            raw_ax = m.group("axioms").strip()
            axioms = tuple(a.strip() for a in raw_ax.split(",") if a.strip())
            bad = tuple(a for a in axioms if a not in allowed_axioms)
            reports.append(AxiomReport(declaration=decl, axioms=axioms, non_standard=bad))
    return reports
