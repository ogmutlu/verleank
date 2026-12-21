"""Tests for `verleank hunt`: boundary strategies, composite strategies, hang/crash isolation, and repro."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

import verleank.hunt as hunt_mod
from verleank.cli import main as cli_main
from verleank.hunt import HuntReport, hunt_project
from verleank.manifest import ProjectManifest, dump_manifest, load_manifest, save_manifest
from verleank.pbt import Counterexample, load_counterexamples, save_counterexamples


def _init_mini_project(tmp_path: Path, spec_src: str, sut_src: str) -> Path:
    proj = tmp_path / "demo_hunt"
    (proj / "spec").mkdir(parents=True)
    (proj / "pbt").mkdir(parents=True)
    (proj / ".verleank").mkdir(parents=True)
    (proj / "spec" / "spec.py").write_text(spec_src, encoding="utf-8")
    (proj / "pbt" / "sut.py").write_text(sut_src, encoding="utf-8")
    save_manifest(proj, ProjectManifest(name="demo_hunt", spec_lang="python", impl_lang="lean"))
    return proj


def test_hunt_finds_boundary_postcondition_bug_and_saves_repro(tmp_path: Path) -> None:
    spec_src = """
from pyspec.decorators import ensures, requires, target

@target
@requires(lambda x: x >= 0)
@ensures(lambda x, res: res == x + 1, label="exact_succ")
def succ_i64(x: int) -> int: ...
"""
    # Simulates NumPy's float64 precision loss past 2^53 (works on small ints, fails at 2^53)
    sut_src = """
SUT_LIBRARY = "demo_sim"

def sut_succ_i64(x: int) -> int:
    return int(float(x) + 1.0)
"""
    proj = _init_mini_project(tmp_path, spec_src, sut_src)

    rep = hunt_project(proj, max_examples=120, seed=42, save=True, isolate=True)
    assert len(rep.results) == 1
    r = rep.results[0]
    assert r.found_bugs
    assert r.counterexamples[0].kind == "postcondition"
    assert r.counterexamples[0].violated == "exact_succ"
    assert r.counterexamples[0].args[0] >= (1 << 53)
    assert rep.saved_path == "pbt/counterexamples.json"

    saved = load_counterexamples(proj, target="succ_i64")
    assert len(saved) == 1

    # `--repro` confirms the saved bug reproduces on the buggy SUT.
    repro_rep = hunt_project(proj, repro=True, isolate=True)
    assert repro_rep.all_reproduced

    # Fix the SUT and verify `--repro` now reports not reproduced.
    (proj / "pbt" / "sut.py").write_text("def sut_succ_i64(x: int) -> int:\n    return x + 1\n", encoding="utf-8")
    repro_fixed = hunt_project(proj, repro=True, isolate=True)
    assert not repro_fixed.all_reproduced
    assert repro_fixed.results[0].reproduced_count == 0


def test_hunt_catches_infinite_loop_hang_via_sigkill(tmp_path: Path) -> None:
    spec_src = """
from pyspec.decorators import ensures, requires, target
from pyspec.predicates import fmod, get_or

@target
@requires(lambda a, indices: len(a) > 0)
@ensures(lambda a, indices, res: len(res) == len(indices))
@ensures(lambda a, indices, res: all(res[k] == get_or(a, fmod(indices[k], len(a)), 0) for k in range(len(indices))))
def take_wrap(a: list[int], indices: list[int]) -> list[int]: ...
"""
    # Simulates NumPy's `while (idx >= n) idx -= n` hang on huge indices!
    sut_src = """
from hypothesis import strategies as st
from verleank.pbt import BOUNDARY_I64

def strategy_take_wrap():
    elem = st.integers(-10, 10)
    idx = st.one_of(st.integers(-5, 5), st.sampled_from(BOUNDARY_I64))
    return st.tuples(st.lists(elem, min_size=1, max_size=5), st.lists(idx, min_size=1, max_size=5))

def sut_take_wrap(a: list[int], indices: list[int]) -> list[int]:
    n = len(a)
    out = []
    for idx in indices:
        if abs(idx) > 10**12:
            while True:
                pass
        out.append(a[idx % n])
    return out
"""
    proj = _init_mini_project(tmp_path, spec_src, sut_src)
    rep = hunt_project(proj, max_examples=60, timeout_s=0.3, seed=7, save=True, isolate=True)
    assert len(rep.results) == 1
    r = rep.results[0]
    assert r.found_bugs
    ce = r.counterexamples[0]
    assert ce.kind == "timeout"
    assert ce.violated == "termination"
    assert any(abs(i) > 10**12 for i in ce.args[1])

    repro = hunt_project(proj, timeout_s=0.25, repro=True, isolate=True)
    assert repro.all_reproduced


def test_hunt_catches_worker_crash_and_unexpected_exception(tmp_path: Path) -> None:
    spec_src = """
from pyspec.decorators import ensures, target

@target
@ensures(lambda x, res: res == x)
def id_crash(x: int) -> int: ...

@target
@ensures(lambda x, res: res == x)
def id_exc(x: int) -> int: ...
"""
    sut_src = """
import os

def sut_id_crash(x: int) -> int:
    if x < 0:
        os._exit(139)
    return x

def sut_id_exc(x: int) -> int:
    if x > 1000:
        raise ValueError("simulated crash")
    return x
"""
    proj = _init_mini_project(tmp_path, spec_src, sut_src)
    rep = hunt_project(proj, max_examples=80, timeout_s=1.0, seed=11, save=True, isolate=True)
    by_name = {r.target: r for r in rep.results}
    assert by_name["id_crash"].found_bugs
    assert by_name["id_crash"].counterexamples[0].kind == "crash"
    assert by_name["id_exc"].found_bugs
    assert by_name["id_exc"].counterexamples[0].kind == "exception"
    assert "ValueError" in by_name["id_exc"].counterexamples[0].sut_outcome


def test_hunt_cli_and_external_python_bin(tmp_path: Path, capsys: object) -> None:
    _ = capsys
    spec_src = """
from pyspec.decorators import ensures, target

@target
@ensures(lambda x, res: res == x * 2)
def dbl(x: int) -> int: ...
"""
    sut_src = """
def sut_dbl(x: int) -> int:
    return x * 2 if x != 0 else 1
"""
    proj = _init_mini_project(tmp_path, spec_src, sut_src)

    # Run via `--python-bin sys.executable` (exercises external driver subprocess path offline!)
    rc = cli_main(["hunt", str(proj), "--python-bin", sys.executable, "--max-examples", "40", "--seed", "1", "--save", "--json"])
    assert rc == 0

    ces = load_counterexamples(proj, target="dbl")
    assert len(ces) == 1
    assert ces[0].args == [0]

    # Repro exits 0 while bug reproduces
    assert cli_main(["hunt", str(proj), "--repro"]) == 0

    # Save deduplicates identical (target, args)
    save_counterexamples(
        proj,
        [Counterexample(target="dbl", kind="postcondition", args=[0], sut_outcome="returned 1")],
        merge=True,
    )
    assert len(load_counterexamples(proj, target="dbl")) == 1


def test_manifest_hunt_section_roundtrip_and_default_omission(tmp_path: Path) -> None:
    plain = ProjectManifest(name="plain", spec_lang="python", impl_lang="lean")
    assert "[hunt]" not in dump_manifest(plain)

    configured = ProjectManifest(
        name="hunter",
        spec_lang="python",
        impl_lang="rust",
        hunt_python="/usr/bin/python3",
        hunt_packages=["numpy"],
        hunt_timeout_s=0.5,
        hunt_max_examples=500,
    )
    save_manifest(tmp_path, configured)
    loaded = load_manifest(tmp_path)
    assert loaded.effective_spec_source == "python"
    assert loaded.hunt_python == "/usr/bin/python3"
    assert loaded.hunt_packages == ["numpy"]
    assert loaded.hunt_timeout_s == 0.5
    assert loaded.hunt_max_examples == 500
    assert json.loads(json.dumps(loaded.hunt_packages)) == ["numpy"]


@pytest.mark.parametrize("isolate", [True, False])
def test_hunt_coverage_detects_missed_lines_partial_branches_and_strategy_refinement(
    tmp_path: Path, isolate: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delitem(sys.modules, "pbt.helper_lib", raising=False)
    monkeypatch.delitem(sys.modules, "pbt", raising=False)
    spec_src = """
from pyspec.decorators import ensures, target

@target
@ensures(lambda x, res: res >= 0)
def classify(x: int) -> int: ...
"""
    helper_src = """
def classify_impl(x: int) -> int:
    if not (x >= -50):
        return 7
    bonus = 1 if x < -10 else 0
    if x > 1000:
        # Hidden bug only reachable when strategy explores x > 1000!
        return -1
    return bonus
"""
    narrow_sut_src = """
from hypothesis import strategies as st
from pbt.helper_lib import classify_impl

def strategy_classify():
    return st.integers(min_value=-5, max_value=5)

def sut_classify(x: int) -> int:
    return classify_impl(x)
"""
    proj = _init_mini_project(tmp_path, spec_src, narrow_sut_src)
    (proj / "pbt" / "helper_lib.py").write_text(helper_src, encoding="utf-8")

    rep = hunt_project(
        proj,
        max_examples=40,
        seed=5,
        isolate=isolate,
        coverage=True,
        coverage_modules=["helper_lib"],
    )
    assert len(rep.results) == 1
    r = rep.results[0]
    assert not r.found_bugs
    assert r.coverage is not None
    cov = r.coverage
    # `--coverage-module helper_lib` excludes `pbt/sut.py` and keeps `pbt/helper_lib.py`.
    assert len(cov.functions) == 1
    fn = cov.functions[0]
    assert fn.filename == "pbt/helper_lib.py"
    assert fn.qualname == "classify_impl"
    assert fn.covered_lines < fn.total_lines
    assert fn.covered_branches < fn.total_branches
    # Uncovered lines include the `x < -50` return and `x > 1000` return.
    assert 4 in fn.missed_lines
    assert 8 in fn.missed_lines
    # Partial branches catch `if not (x >= -50):`, single-line ternary `1 if x < -10 else 0`, and `if x > 1000:`.
    gap_map = {(g.lineno, g.missing) for g in fn.partial_branches}
    assert (3, "true") in gap_map
    assert (5, "true") in gap_map
    assert (6, "true") in gap_map
    assert fn.missed_snippets

    # JSON round-trip and human-readable text rendering preserve coverage details.
    roundtripped = HuntReport.from_dict(json.loads(rep.to_json()))
    assert roundtripped.results[0].coverage is not None
    assert roundtripped.results[0].coverage.covered_lines == cov.covered_lines
    assert roundtripped.results[0].coverage.covered_branches == cov.covered_branches
    txt = rep.format_text()
    assert "Coverage:" in txt
    assert "missed lines:" in txt
    assert "partial branches:" in txt
    assert "missed snippets:" in txt

    # Inductive step (Ephyra-style): widen `strategy_classify` using the coverage gaps ->
    # hits all branches AND exposes the hidden bug at x > 1000!
    wide_sut_src = """
from hypothesis import strategies as st
from pbt.helper_lib import classify_impl

def strategy_classify():
    return st.one_of(
        st.integers(min_value=-5, max_value=5),
        st.sampled_from([-100, -20, 2000]),
    )

def sut_classify(x: int) -> int:
    return classify_impl(x)
"""
    (proj / "pbt" / "sut.py").write_text(wide_sut_src, encoding="utf-8")
    rep2 = hunt_project(
        proj,
        max_examples=80,
        seed=5,
        isolate=isolate,
        coverage=True,
        coverage_modules=["helper_lib"],
    )
    r2 = rep2.results[0]
    assert r2.found_bugs
    assert r2.counterexamples[0].args[0] > 1000
    assert r2.coverage is not None
    fn2 = r2.coverage.functions[0]
    assert fn2.covered_lines > fn.covered_lines
    assert fn2.covered_branches > fn.covered_branches


def test_hunt_coverage_survives_sigkill_timeout(tmp_path: Path) -> None:
    spec_src = """
from pyspec.decorators import ensures, target

@target
@ensures(lambda x, res: res == x)
def maybe_hang(x: int) -> int: ...
"""
    sut_src = """
from hypothesis import strategies as st

def strategy_maybe_hang():
    return st.one_of(st.integers(min_value=0, max_value=10), st.just(-999))

def sut_maybe_hang(x: int) -> int:
    if x < 0:
        while True:
            pass
    return x
"""
    proj = _init_mini_project(tmp_path, spec_src, sut_src)
    rep = hunt_project(
        proj,
        max_examples=40,
        timeout_s=0.25,
        seed=9,
        isolate=True,
        coverage=True,
    )
    r = rep.results[0]
    assert r.found_bugs
    assert r.counterexamples[0].kind == "timeout"
    assert r.coverage is not None
    # Non-hanging calls before SIGKILL preserved their coverage!
    assert r.coverage.covered_lines > 0
    assert any(f.qualname == "sut_maybe_hang" for f in r.coverage.functions)


def test_hunt_offline_first_and_online_fallback(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    spec_src = """
from pyspec.decorators import ensures, target

@target
@ensures(lambda x, res: res == x)
def id_fn(x: int) -> int: ...
"""
    sut_src = "def sut_id_fn(x: int) -> int:\n    return x\n"
    proj = _init_mini_project(tmp_path, spec_src, sut_src)
    save_manifest(
        proj, ProjectManifest(name="demo_hunt", spec_lang="python", impl_lang="lean", hunt_packages=["fake_pkg"])
    )

    monkeypatch.setattr(hunt_mod.shutil, "which", lambda name: "/usr/bin/uv" if name == "uv" else None)
    monkeypatch.delenv("UV_OFFLINE", raising=False)

    fake_report = HuntReport(project_name="demo_hunt", mode="hunt").to_json()

    def _extract_paths(cmd: list[str]) -> tuple[Path, Path]:
        cfg_idx = cmd.index("--_driver") + 1
        out_idx = cmd.index("--_out") + 1
        cfg = json.loads(Path(cmd[cfg_idx]).read_text(encoding="utf-8"))
        return Path(cfg["started_path"]), Path(cmd[out_idx])

    # Case 1: Offline cache hit -> runs ONLY once with `--offline`.
    calls_1: list[list[str]] = []

    def _run_cache_hit(cmd: list[str], **_kwargs: Any) -> subprocess.CompletedProcess[str]:
        calls_1.append(list(cmd))
        started, out = _extract_paths(cmd)
        started.write_text("1", encoding="utf-8")
        out.write_text(fake_report, encoding="utf-8")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(hunt_mod.subprocess, "run", _run_cache_hit)
    hunt_project(proj)
    assert len(calls_1) == 1
    assert "--offline" in calls_1[0]

    # Case 2: Offline cache miss (uv fails before started.flag) -> automatically retries online!
    calls_2: list[list[str]] = []

    def _run_cache_miss(cmd: list[str], **_kwargs: Any) -> subprocess.CompletedProcess[str]:
        calls_2.append(list(cmd))
        started, out = _extract_paths(cmd)
        if "--offline" in cmd:
            return subprocess.CompletedProcess(cmd, 2, "", "No solution found in offline cache")
        started.write_text("1", encoding="utf-8")
        out.write_text(fake_report, encoding="utf-8")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(hunt_mod.subprocess, "run", _run_cache_miss)
    hunt_project(proj)
    assert len(calls_2) == 2
    assert "--offline" in calls_2[0]
    assert "--offline" not in calls_2[1]

    # Case 3: Python driver fails AFTER started.flag exists -> NO online retry!
    calls_3: list[list[str]] = []

    def _run_driver_crash(cmd: list[str], **_kwargs: Any) -> subprocess.CompletedProcess[str]:
        calls_3.append(list(cmd))
        started, _ = _extract_paths(cmd)
        started.write_text("1", encoding="utf-8")
        return subprocess.CompletedProcess(cmd, 1, "", "Traceback: broken sut.py")

    monkeypatch.setattr(hunt_mod.subprocess, "run", _run_driver_crash)
    with pytest.raises(RuntimeError, match="broken sut.py"):
        hunt_project(proj)
    assert len(calls_3) == 1
    assert "--offline" in calls_3[0]

    # Case 4: Explicit `offline=True` prevents online retry even on cache miss.
    calls_4: list[list[str]] = []

    def _run_offline_strict(cmd: list[str], **_kwargs: Any) -> subprocess.CompletedProcess[str]:
        calls_4.append(list(cmd))
        return subprocess.CompletedProcess(cmd, 2, "", "cache miss")

    monkeypatch.setattr(hunt_mod.subprocess, "run", _run_offline_strict)
    with pytest.raises(RuntimeError, match="cache miss"):
        hunt_project(proj, offline=True)
    assert len(calls_4) == 1
    assert "--offline" in calls_4[0]


def test_hunt_cli_coverage_and_offline_flags(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    spec_src = """
from pyspec.decorators import ensures, target

@target
@ensures(lambda x, res: res >= 0)
def abs_fn(x: int) -> int: ...
"""
    sut_src = """
from hypothesis import strategies as st

def strategy_abs_fn():
    return st.integers(min_value=0, max_value=10)

def sut_abs_fn(x: int) -> int:
    if x < 0:
        return -x
    return x
"""
    proj = _init_mini_project(tmp_path, spec_src, sut_src)
    rc = cli_main(
        [
            "hunt",
            str(proj),
            "--python-bin",
            sys.executable,
            "--max-examples",
            "25",
            "--seed",
            "3",
            "--coverage",
            "--offline",
            "--json",
        ]
    )
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    res0 = payload["results"][0]
    assert "coverage" in res0
    cov = res0["coverage"]
    assert cov["total_lines"] >= 3
    assert cov["covered_lines"] < cov["total_lines"]
    assert cov["functions"][0]["qualname"] == "sut_abs_fn"
