"""Task definitions and dual entry-point loaders (native Lean `Spec.lean` & Python `spec.py`)."""

from __future__ import annotations

import hashlib
import importlib.util
import sys
import tempfile
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

REPO_ROOT = Path(__file__).resolve().parent.parent
PYTHON_DIR = REPO_ROOT / "python"
LEAN_DIR = REPO_ROOT / "lean"

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

from pyspec.checker import check_source  # noqa: E402
from pyspec.decorators import get_metadata  # noqa: E402
from pyspec.pbt import check_function  # noqa: E402
from pyspec.transpiler import transpile_source  # noqa: E402


class TaskPreparationError(Exception):
    """Raised when preparing a Lean or Python specification task fails."""


def sha256_text(text: str) -> str:
    """Compute hex SHA-256 digest of UTF-8 text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def detect_pycompat_import(lean_source: str) -> bool:
    """Return True if any non-comment line imports `PyCompat`."""
    return any(line.strip().startswith("import PyCompat") for line in lean_source.splitlines())


@dataclass(frozen=True)
class ChallengeSpec:
    """Independent `lake comparator` challenge specification.

    `challenge_lean` imports `TaskSpec`, declares definition holes listed in
    `definition_names` (e.g. `:= sorry`), and declares target theorem statements
    listed in `theorem_names` (e.g. `:= sorry`). `lake comparator` verifies in a
    `bwrap` sandbox that the solver's `TaskProof` proves the exact same statements
    using only standard Lean axioms.
    """

    challenge_lean: str
    theorem_names: tuple[str, ...]
    definition_names: tuple[str, ...] = ()
    permitted_axioms: tuple[str, ...] = ("propext", "Quot.sound", "Classical.choice")


@dataclass(frozen=True)
class PBTSpec:
    """`Plausible` property-based test specification executed in Lean."""

    checks: tuple[tuple[str, str], ...] = ()
    extra_imports: tuple[str, ...] = ()
    opens: tuple[str, ...] = ("SpecCore", "SpecCore.PBT")
    custom_lean_source: str | None = None

    def render_lean(self, spec_module: str = "TaskSpec", impl_module: str = "TaskImpl") -> str:
        """Render a complete `TaskPBT.lean` executable module."""
        if self.custom_lean_source is not None:
            return self.custom_lean_source
        imports = ["import SpecCore", "import SpecCore.PBT", f"import {spec_module}", f"import {impl_module}"]
        for imp in self.extra_imports:
            line = imp if imp.startswith("import ") else f"import {imp}"
            if line not in imports:
                imports.append(line)
        open_line = f"open {' '.join(self.opens)}" if self.opens else ""
        entries = [f'    checkPropIO "{label}"\n      ({prop_expr})' for label, prop_expr in self.checks]
        body = ",\n".join(entries)
        parts = [*imports, ""]
        if open_line:
            parts.extend([open_line, ""])
        parts.extend(
            [
                "def main : IO Unit := do",
                "  runSuite [",
                body,
                "  ]",
                "",
            ]
        )
        return "\n".join(parts)


@dataclass(frozen=True)
class BenchmarkSpec:
    """Native Lean microbenchmark specification comparing `Impl` against naive `Spec`."""

    lean_source: str
    min_speedup: float = 0.0
    python_baseline: Callable[[], object] | None = None
    python_iters: int = 1


def make_lean_benchmark_source(
    *,
    setup_lean: str,
    baseline_call: str,
    impl_call: str,
    iters: int = 200,
    spec_module: str = "TaskSpec",
    impl_module: str = "TaskImpl",
    extra_imports: tuple[str, ...] = (),
    opens: tuple[str, ...] = (),
) -> str:
    """Build a self-contained native `TaskBench.lean` harness using `IO.monoNanosNow`.

    Both `baseline_call` and `impl_call` must evaluate to `Int` or `Nat` (or a value with
    `ToString`/`Nat` checksum contribution) so the compiler cannot optimize away dead loops.
    """
    imports = [f"import {spec_module}", f"import {impl_module}"]
    for imp in extra_imports:
        line = imp if imp.startswith("import ") else f"import {imp}"
        if line not in imports:
            imports.append(line)
    open_block = [f"open {' '.join(opens)}", ""] if opens else []
    indented_setup = "\n".join(f"  {ln}" if ln.strip() else "" for ln in setup_lean.splitlines())
    lines = [
        *imports,
        "",
        *open_block,
        "def main : IO Unit := do",
        indented_setup,
        f"  let iters : Nat := {iters}",
        "  -- Warmup (iterIdx = 0)",
        "  let iterIdx : Nat := 0",
        f"  let warm0 := {baseline_call}",
        f"  let warm1 := {impl_call}",
        "  let t0 ← IO.monoNanosNow",
        "  let mut accBase : Nat := 0",
        "  for iterIdx in [0:iters] do",
        f"    accBase := accBase + ({baseline_call})",
        "  let t1 ← IO.monoNanosNow",
        "  let t2 ← IO.monoNanosNow",
        "  let mut accImpl : Nat := 0",
        "  for iterIdx in [0:iters] do",
        f"    accImpl := accImpl + ({impl_call})",
        "  let t3 ← IO.monoNanosNow",
        '  IO.println s!"BASELINE_NS:{t1 - t0}"',
        '  IO.println s!"IMPL_NS:{t3 - t2}"',
        '  IO.println s!"CHECKSUM:{accBase}:{accImpl}:{warm0}:{warm1}"',
        "",
    ]
    return "\n".join(lines)


@dataclass(frozen=True)
class OptimizationTask:
    """Immutable specification of a Lean 4 verified optimization task."""

    name: str
    source_kind: Literal["lean", "python"]
    spec_lean: str
    spec_sha256: str
    required_theorems: tuple[str, ...]
    required_definitions: tuple[str, ...] = ()
    spec_module: str = "TaskSpec"
    impl_module: str = "TaskImpl"
    proof_module: str = "TaskProof"
    namespace: str = ""
    uses_pycompat: bool = False
    challenge: ChallengeSpec | None = None
    pbt: PBTSpec | None = None
    benchmark: BenchmarkSpec | None = None
    description: str = ""
    python_source: str | None = None
    python_pbt_summary: str | None = None


def load_lean_task(
    *,
    name: str,
    required_theorems: tuple[str, ...],
    spec_path: Path | None = None,
    spec_source: str | None = None,
    required_definitions: tuple[str, ...] = (),
    namespace: str = "",
    challenge: ChallengeSpec | None = None,
    pbt: PBTSpec | None = None,
    benchmark: BenchmarkSpec | None = None,
    description: str = "",
) -> OptimizationTask:
    """Path A loader: construct an `OptimizationTask` directly from a native Lean `Spec.lean`."""
    if (spec_path is None) == (spec_source is None):
        raise TaskPreparationError("Specify exactly one of `spec_path` or `spec_source`.")
    if spec_path is not None:
        if not spec_path.exists():
            raise TaskPreparationError(f"Spec file not found: {spec_path}")
        lean_text = spec_path.read_text(encoding="utf-8")
    else:
        assert spec_source is not None
        lean_text = spec_source

    if not required_theorems:
        raise TaskPreparationError("At least one required theorem name must be specified.")

    return OptimizationTask(
        name=name,
        source_kind="lean",
        spec_lean=lean_text,
        spec_sha256=sha256_text(lean_text),
        required_theorems=required_theorems,
        required_definitions=required_definitions,
        namespace=namespace,
        uses_pycompat=detect_pycompat_import(lean_text),
        challenge=challenge,
        pbt=pbt,
        benchmark=benchmark,
        description=description,
    )


def _run_python_pbt_on_source(py_source: str, max_examples: int) -> str:
    """Load `py_source` in a temporary module and run `pyspec.pbt.check_spec` on decorated specs."""
    summaries: list[str] = []
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".py", encoding="utf-8", delete=False
    ) as tmp:
        tmp.write(py_source)
        tmp_path = Path(tmp.name)
    try:
        mod_name = f"_agent_py_spec_{sha256_text(py_source)[:12]}"
        spec = importlib.util.spec_from_file_location(mod_name, tmp_path)
        if spec is None or spec.loader is None:
            raise TaskPreparationError(f"Could not import temporary Python spec module: {tmp_path}")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        try:
            spec.loader.exec_module(mod)
            for attr_name in dir(mod):
                obj = getattr(mod, attr_name)
                if not callable(obj):
                    continue
                meta = get_metadata(obj)
                if meta.is_inductive or (not meta.requires and not meta.ensures):
                    continue
                pbt_res = check_function(obj, max_examples=max_examples)
                if not pbt_res.passed:
                    raise TaskPreparationError(
                        f"Python PBT failed for `{attr_name}` before Lean synthesis: "
                        f"{pbt_res.failure_message}"
                    )
                skipped_total = len(pbt_res.skipped_prop_requires) + len(
                    pbt_res.skipped_prop_ensures
                )
                summaries.append(
                    f"{attr_name}: passed ({pbt_res.examples_tested} examples, "
                    f"skipped_props={skipped_total})"
                )
        finally:
            sys.modules.pop(mod_name, None)
    finally:
        tmp_path.unlink(missing_ok=True)
    return "; ".join(summaries) if summaries else "no executable @requires/@ensures functions"


def load_python_task(
    *,
    name: str,
    required_theorems: tuple[str, ...],
    py_path: Path | None = None,
    py_source: str | None = None,
    namespace: str = "TaskSpec",
    required_definitions: tuple[str, ...] = (),
    run_stage1: bool = True,
    run_pbt: bool = False,
    pbt_examples: int = 50,
    challenge: ChallengeSpec | None = None,
    pbt: PBTSpec | None = None,
    benchmark: BenchmarkSpec | None = None,
    description: str = "",
) -> OptimizationTask:
    """Path B loader: check & transpile a strict Python spec (`spec.py`) into read-only `Spec.lean`."""
    if (py_path is None) == (py_source is None):
        raise TaskPreparationError("Specify exactly one of `py_path` or `py_source`.")
    if py_path is not None:
        if not py_path.exists():
            raise TaskPreparationError(f"Python spec file not found: {py_path}")
        source_text = py_path.read_text(encoding="utf-8")
    else:
        assert py_source is not None
        source_text = py_source

    if not required_theorems:
        raise TaskPreparationError("At least one required theorem name must be specified.")

    check_res = check_source(source_text, run_stage1=run_stage1)
    if not check_res.ok:
        formatted = "\n".join(str(e) for e in check_res.all_errors)
        raise TaskPreparationError(f"Python spec failed `pyspec.checker`:\n{formatted}")

    pbt_summary: str | None = None
    if run_pbt:
        pbt_summary = _run_python_pbt_on_source(source_text, max_examples=pbt_examples)

    lean_text = transpile_source(source_text, namespace=namespace, run_stage1=False)
    return OptimizationTask(
        name=name,
        source_kind="python",
        spec_lean=lean_text,
        spec_sha256=sha256_text(lean_text),
        required_theorems=required_theorems,
        required_definitions=required_definitions,
        namespace=namespace,
        uses_pycompat=detect_pycompat_import(lean_text),
        challenge=challenge,
        pbt=pbt,
        benchmark=benchmark,
        description=description,
        python_source=source_text,
        python_pbt_summary=pbt_summary,
    )
