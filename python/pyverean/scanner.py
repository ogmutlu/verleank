"""Self-contained Lean 4.36.0 source-escape scanner and `#print axioms` parser for pyverean."""

from __future__ import annotations

import re
from dataclasses import dataclass

ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_BANNED_TOKEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("custom_axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("opaque_def", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("extern_attr", re.compile(r"@\[[^\]]*\bextern\b")),
    ("csimp_attr", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("debug_option", re.compile(r"\bset_option\s+debug\.")),
    ("ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b|\bofReduceBool\b")),
    ("trustCompiler", re.compile(r"\bLean\.trustCompiler\b|\btrustCompiler\b")),
)
_PARTIAL_DEF_RE = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?partial\s+def\b")
_IMPORT_PYCOMPAT_RE = re.compile(r"(?m)^\s*import\s+PyCompat\b")

_AXIOM_DEPENDS_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
_AXIOM_NONE_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean `--` comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


@dataclass(frozen=True)
class SourceViolation:
    """Single static soundness-escape finding in candidate Lean source."""

    file: str
    rule: str
    line: int
    snippet: str


def scan_banned_constructs(
    source: str,
    filename: str,
    *,
    allow_pycompat: bool,
    allow_partial: bool = False,
) -> list[SourceViolation]:
    """Scan Lean source (outside comments and string literals) for forbidden escapes."""
    cleaned = strip_lean_comments_and_strings(source)
    raw_lines = source.splitlines()
    violations: list[SourceViolation] = []

    def _record(rule: str, match_start: int) -> None:
        line_no = cleaned[:match_start].count("\n") + 1
        snippet = raw_lines[line_no - 1].strip() if 0 <= line_no - 1 < len(raw_lines) else ""
        violations.append(SourceViolation(file=filename, rule=rule, line=line_no, snippet=snippet))

    for rule_name, pattern in _BANNED_TOKEN_PATTERNS:
        for m in pattern.finditer(cleaned):
            _record(rule_name, m.start())

    if not allow_partial:
        for m in _PARTIAL_DEF_RE.finditer(cleaned):
            _record("partial_def", m.start())

    if not allow_pycompat:
        for m in _IMPORT_PYCOMPAT_RE.finditer(cleaned):
            _record("unauthorized_pycompat_import", m.start())

    return violations


@dataclass(frozen=True)
class AxiomReport:
    """Parsed `#print axioms <decl>` report for a single Lean declaration."""

    declaration: str
    axioms: tuple[str, ...]
    non_standard: tuple[str, ...]

    @property
    def ok(self) -> bool:
        return len(self.non_standard) == 0


def parse_print_axioms(
    output: str,
    *,
    allowed_axioms: frozenset[str] = ALLOWED_STANDARD_AXIOMS,
) -> list[AxiomReport]:
    """Parse Lean 4 `#print axioms` output into structured `AxiomReport` records."""
    reports: list[AxiomReport] = []
    for raw in output.splitlines():
        line = raw.strip()
        m_dep = _AXIOM_DEPENDS_RE.match(line)
        if m_dep:
            decl = m_dep.group(1)
            ax_list = tuple(a.strip() for a in m_dep.group(2).split(",") if a.strip())
            bad = tuple(a for a in ax_list if a not in allowed_axioms)
            reports.append(AxiomReport(declaration=decl, axioms=ax_list, non_standard=bad))
            continue
        m_none = _AXIOM_NONE_RE.match(line)
        if m_none:
            reports.append(AxiomReport(declaration=m_none.group(1), axioms=(), non_standard=()))
    return reports
