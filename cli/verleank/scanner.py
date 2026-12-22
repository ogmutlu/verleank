"""Self-contained Lean 4.36.0 / safe-Rust source-escape scanners and `#print axioms` parser."""

from __future__ import annotations

import re
import tomllib
from dataclasses import dataclass
from pathlib import Path

ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_BANNED_TOKEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("custom_axiom", re.compile(r"\baxiom\b")),
    ("opaque_def", re.compile(r"\bopaque\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"(?s)(?:@|\battribute\s+)\[[^\]]*\bimplemented_by\b")),
    ("extern_attr", re.compile(r"(?s)(?:@|\battribute\s+)\[[^\]]*\bextern\b")),
    ("csimp_attr", re.compile(r"(?s)(?:@|\battribute\s+)\[[^\]]*\bcsimp\b")),
    ("debug_option", re.compile(r"\bset_option\s+debug\.")),
    ("ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b|\bofReduceBool\b")),
    ("trustCompiler", re.compile(r"\bLean\.trustCompiler\b|\btrustCompiler\b")),
    (
        "metaprogramming",
        re.compile(
            r"\b(?:macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat"
            r"|initialize|builtin_initialize|run_cmd|run_meta)\b"
        ),
    ),
)
_PARTIAL_DEF_RE = re.compile(r"\bpartial\s+def\b")

_CHAR_LITERAL_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
_RAW_STR_START_RE = re.compile(r'r(#*)"')

_AXIOM_DEPENDS_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
_AXIOM_NONE_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in {"_", "'"}


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean `--` comments, nested `/- ... -/` block comments, char literals, and string literals.

    Preserves line numbers 1-to-1 and keeps executable expressions inside `s!"...{expr}..."`
    interpolations intact so embedded soundness escapes cannot hide inside interpolated strings.
    """
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False
    in_interp_str = False
    interp_brace_stack: list[int] = []
    raw_hashes: int | None = None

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

        if raw_hashes is not None:
            end_delim = '"' + ("#" * raw_hashes)
            if source.startswith(end_delim, i):
                out.append(" " * len(end_delim))
                i += len(end_delim)
                raw_hashes = None
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if nxt == "\n" else "  ")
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

        if in_interp_str:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_interp_str = False
                out.append(" ")
                i += 1
            elif ch == "{":
                in_interp_str = False
                interp_brace_stack.append(1)
                out.append("{")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Code mode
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

        # Track brace nesting inside an active `s!"...{...}..."` interpolation
        if interp_brace_stack:
            if ch == "{":
                interp_brace_stack[-1] += 1
                out.append("{")
                i += 1
                continue
            if ch == "}":
                interp_brace_stack[-1] -= 1
                out.append("}")
                i += 1
                if interp_brace_stack[-1] == 0:
                    interp_brace_stack.pop()
                    in_interp_str = True
                continue

        prev_is_ident = i > 0 and _is_ident_char(source[i - 1])

        # Interpolated string literal `s!"..."` or `m!"..."`
        if not prev_is_ident and ch in {"s", "m"} and source.startswith('!"', i + 1):
            out.append("   ")
            i += 3
            in_interp_str = True
            continue

        # Raw string literal `r"..."`, `r#"..."#`, etc.
        if not prev_is_ident and ch == "r":
            rm = _RAW_STR_START_RE.match(source, i)
            if rm is not None:
                raw_hashes = len(rm.group(1))
                out.append(" " * (rm.end() - i))
                i = rm.end()
                continue

        # Char literal `'x'`, `'"'`, `'\''`, `'\u0022'` (avoiding primed identifiers like `x'`)
        if not prev_is_ident and ch == "'":
            cm = _CHAR_LITERAL_RE.match(source, i)
            if cm is not None:
                out.append(" " * (cm.end() - i))
                i = cm.end()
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


# ---------------------------------------------------------------------------
# Safe-Rust escape scanner (Rust + Aeneas projects)
# ---------------------------------------------------------------------------

_RUST_CHAR_LITERAL_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]{1,8}\}|.)|[^'\\\n])'"
)
_RUST_RAW_STR_START_RE = re.compile(r'(?:br|cr|r)(#*)"')
_RUST_ATTR_OPEN = r"#\s*!?\s*\[\s*"

_RUST_BANNED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("inline_asm", re.compile(r"\b(?:global_asm|naked_asm|asm)\s*!")),
    ("no_mangle", re.compile(_RUST_ATTR_OPEN + r"no_mangle\b")),
    ("export_name", re.compile(_RUST_ATTR_OPEN + r"export_name\b")),
    ("link_attr", re.compile(_RUST_ATTR_OPEN + r"link(?:_\w+|age)?\b")),
    ("naked", re.compile(_RUST_ATTR_OPEN + r"naked\b")),
    ("path_attr", re.compile(_RUST_ATTR_OPEN + r"path\b")),
    ("include_macro", re.compile(r"\binclude(?:_str|_bytes)?\s*!")),
    ("env_macro", re.compile(r"\b(?:option_env|env)\s*!")),
    ("transmute", re.compile(r"\btransmute\w*\b")),
    ("raw_pointer", re.compile(r"\*\s*(?:const|mut)\b|\b(?:from_raw\w*|as_ptr|as_mut_ptr)\b")),
    ("allow_unsafe_code", re.compile(_RUST_ATTR_OPEN + r"(?:allow|warn|expect)\s*\([^\]]*\bunsafe_code\b")),
    ("cfg_attr", re.compile(_RUST_ATTR_OPEN + r"cfg_attr\b")),
    ("cfg_macro", re.compile(r"\bcfg\s*!")),
)
_RUST_CFG_ATTR_RE = re.compile(_RUST_ATTR_OPEN + r"cfg\s*\(([^\]]*)\)\s*\]")
_RUST_TODO_RE = re.compile(r"\b(?:todo|unimplemented)\s*!")


def _is_rust_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch == "_"


def strip_rust_comments_and_strings(source: str) -> str:
    """Strip Rust comments, string/byte/C/raw-string literals, and char literals.

    Handles `//` comments, nested `/* ... */`, `"..."`, `b"..."`, `c"..."`, `r#"..."#`,
    `br#"..."#`, `cr#"..."#`, `'x'`, `'\\n'`, `'\\u{..}'`, and `b'x'` while keeping lifetimes
    (`'a`, `'static`) intact. Line numbers are preserved 1-to-1.
    """
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False
    raw_hashes: int | None = None

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "*" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if raw_hashes is not None:
            end_delim = '"' + ("#" * raw_hashes)
            if source.startswith(end_delim, i):
                out.append(" " * len(end_delim))
                i += len(end_delim)
                raw_hashes = None
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        # Code mode
        if ch == "/" and nxt == "/":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "*":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        prev_is_ident = i > 0 and _is_rust_ident_char(source[i - 1])

        if not prev_is_ident and ch in {"r", "b", "c"}:
            rm = _RUST_RAW_STR_START_RE.match(source, i)
            if rm is not None:
                raw_hashes = len(rm.group(1))
                out.append(" " * (rm.end() - i))
                i = rm.end()
                continue

        if ch == "'":
            cm = _RUST_CHAR_LITERAL_RE.match(source, i)
            if cm is not None:
                out.append(" " * (cm.end() - i))
                i = cm.end()
                continue

        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1
    return "".join(out)


def scan_rust_banned_constructs(
    source: str,
    filename: str,
    *,
    allow_todo: bool = False,
) -> list[SourceViolation]:
    """Scan Rust source (outside comments and literals) for constructs outside verified safe Rust.

    Bans `unsafe`, FFI/linkage (`extern`, `#[no_mangle]`, `#[export_name]`, `#[link*]`), inline
    assembly, raw-pointer helpers, `#[path]` / `include!*` / `env!` source indirection, and every
    conditional-compilation form except exactly `#[cfg(test)]`, so `cargo build` can never compile
    code that Charon did not see. `todo!()` / `unimplemented!()` are rejected unless `allow_todo`.
    """
    cleaned = strip_rust_comments_and_strings(source)
    raw_lines = source.splitlines()
    violations: list[SourceViolation] = []

    def _record(rule: str, match_start: int) -> None:
        line_no = cleaned[:match_start].count("\n") + 1
        snippet = raw_lines[line_no - 1].strip() if 0 <= line_no - 1 < len(raw_lines) else ""
        violations.append(SourceViolation(file=filename, rule=rule, line=line_no, snippet=snippet))

    for rule_name, pattern in _RUST_BANNED_PATTERNS:
        for m in pattern.finditer(cleaned):
            _record(rule_name, m.start())

    for m in _RUST_CFG_ATTR_RE.finditer(cleaned):
        if m.group(1).strip() != "test":
            _record("cfg_attribute", m.start())

    if not allow_todo:
        for m in _RUST_TODO_RE.finditer(cleaned):
            _record("todo", m.start())

    violations.sort(key=lambda v: (v.line, v.rule))
    return violations


# `Cargo.toml` tables that only describe the crate itself. Anything else can pull in code to run at
# build time (`dependencies`, `patch`, `target`, `workspace` members, nightly `cargo-features`, ...).
_CARGO_ALLOWED_TABLES = frozenset(
    {"package", "lib", "bin", "example", "test", "bench", "features", "lints", "badges", "profile"}
)
_CARGO_EMPTY_ONLY_TABLES = frozenset({"dependencies", "dev-dependencies", "build-dependencies", "workspace"})

# Violations that let a crate run its own code (or tools) while cargo merely builds it.
RUST_BUILD_POLICY_RULES = frozenset(
    {
        "build_script",
        "proc_macro",
        "cargo_config",
        "cargo_table",
        "cargo_workspace",
        "rust_toolchain",
        "invalid_cargo_toml",
        "lib_path",
    }
)


def validate_rust_crate_policy(rust_dir: Path, *, allow_todo: bool = False) -> list[SourceViolation]:
    """Validate the whole `rust/` crate against the verified safe-Rust build policy.

    Rejects build scripts, proc-macro crates, relocated library roots, dependencies and every other
    `Cargo.toml` table that can run code at build time, project-local Cargo configuration
    (`.cargo/config*`, which can inject `rustflags` / `rustc-wrapper`), workspaces and toolchain files
    (`rust-toolchain*`, which can name a project-supplied `rustc`) in `rust/` or the project root,
    and any banned construct in `rust/src/**/*.rs`.
    """
    violations: list[SourceViolation] = []

    def _policy(file: str, rule: str, snippet: str) -> None:
        violations.append(SourceViolation(file=file, rule=rule, line=1, snippet=snippet))

    if (rust_dir / "build.rs").exists():
        _policy("rust/build.rs", "build_script", "build scripts are not allowed")
    # Cargo also honours `.cargo/config*` in parent directories: check the project root as well.
    for label, cargo_cfg_dir in (("rust/.cargo", rust_dir / ".cargo"), (".cargo", rust_dir.parent / ".cargo")):
        if cargo_cfg_dir.is_dir():
            for cfg_file in sorted(cargo_cfg_dir.glob("config*")):
                _policy(f"{label}/{cfg_file.name}", "cargo_config", "project-local Cargo config is not allowed")

    for label, tc_dir in (("rust/", rust_dir), ("", rust_dir.parent)):
        for name in ("rust-toolchain", "rust-toolchain.toml"):
            if (tc_dir / name).exists():
                _policy(f"{label}{name}", "rust_toolchain", "project-local Rust toolchain files are not allowed")
    if (rust_dir.parent / "Cargo.toml").exists():
        _policy("Cargo.toml", "cargo_workspace", "an enclosing Cargo workspace is not allowed")

    cargo_toml = rust_dir / "Cargo.toml"
    if not cargo_toml.exists():
        _policy("rust/Cargo.toml", "missing_cargo_toml", "missing rust/Cargo.toml")
    else:
        try:
            cfg = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
        except ValueError as exc:
            cfg = {}
            _policy("rust/Cargo.toml", "invalid_cargo_toml", str(exc))
        for table, value in cfg.items():
            if table in _CARGO_ALLOWED_TABLES or (table in _CARGO_EMPTY_ONLY_TABLES and value == {}):
                continue
            _policy("rust/Cargo.toml", "cargo_table", f"[{table}] is not allowed: the crate must be self-contained")
        package = cfg.get("package", {})
        lib = cfg.get("lib", {})
        if isinstance(package, dict) and "workspace" in package:
            _policy("rust/Cargo.toml", "cargo_workspace", f"workspace = {package['workspace']!r}")
        if isinstance(package, dict) and package.get("build", False) not in (False, None):
            _policy("rust/Cargo.toml", "build_script", f"build = {package.get('build')!r}")
        if isinstance(lib, dict):
            if lib.get("proc-macro") or lib.get("proc_macro"):
                _policy("rust/Cargo.toml", "proc_macro", "proc-macro = true")
            if lib.get("path", "src/lib.rs") != "src/lib.rs":
                _policy("rust/Cargo.toml", "lib_path", f"[lib] path = {lib.get('path')!r}")

    src_dir = rust_dir / "src"
    if not (src_dir / "lib.rs").exists():
        _policy("rust/src/lib.rs", "missing_lib_rs", "missing rust/src/lib.rs")
    if src_dir.is_dir():
        for rs_file in sorted(src_dir.rglob("*.rs")):
            rel = f"rust/{rs_file.relative_to(rust_dir).as_posix()}"
            violations.extend(
                scan_rust_banned_constructs(
                    rs_file.read_text(encoding="utf-8"), rel, allow_todo=allow_todo
                )
            )
    return violations
