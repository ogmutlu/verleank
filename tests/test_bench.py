"""Tests for `verleank bench` (multi-scenario timing, SIGKILL SUT timeouts, gating, baseline, --asm)."""

from __future__ import annotations

import json
import math
import shutil
from pathlib import Path

import pytest

from verleank.bench import (
    BenchError,
    bench_project,
    inspect_rust_asm,
    load_baseline,
)
from verleank.cli import main as cli_main
from verleank.manifest import (
    LockState,
    ProjectManifest,
    TargetSpec,
    dump_manifest,
    ffi_source_hash,
    load_manifest,
    save_locks,
    save_manifest,
    sha256_file,
)
from verleank.prompt_gen import write_optimize_prompt


def _make_fake_verified_python_project(
    proj: Path,
    *,
    wrapper_body: str,
    bench_body: str,
    min_speedup: dict[str, float] | None = None,
    lock_bench: bool = False,
) -> ProjectManifest:
    """Create a minimal self-contained project with a mock FFI wrapper and locked Proof/Impl."""
    (proj / "spec").mkdir(parents=True, exist_ok=True)
    (proj / "lean").mkdir(parents=True, exist_ok=True)
    (proj / "dist").mkdir(parents=True, exist_ok=True)
    (proj / "pbt").mkdir(parents=True, exist_ok=True)

    (proj / "spec" / "spec.py").write_text(
        "from pyspec import target\n@target\ndef work(n: int) -> int: ...\n",
        encoding="utf-8",
    )
    (proj / "lean" / "Impl.lean").write_text("def Impl.work (n : Int) : Int := n\n", encoding="utf-8")
    (proj / "lean" / "Proof.lean").write_text("theorem work_correct : True := trivial\n", encoding="utf-8")
    (proj / "pbt" / "bench.py").write_text(bench_body, encoding="utf-8")
    wrapper = proj / "dist" / "bench_demo_ffi.py"
    wrapper.write_text(wrapper_body, encoding="utf-8")

    m = ProjectManifest(
        name="bench_demo",
        spec_lang="python",
        impl_lang="lean",
        lean_pkg_name="bench_demo",
        targets=[
            TargetSpec(
                name="work",
                body="stub",
                contract="bool",
                params=[("n", "int")],
                ret_type="int",
                lean_params=[("n", "Int")],
                lean_ret_type="Int",
                impl="lean",
                ffi=True,
            )
        ],
        bench_timeout_s=0.3,
        bench_samples=5,
        bench_warmup_ms=5.0,
        bench_sample_ms=15.0,
        bench_min_speedup=min_speedup or {},
        bench_lock=lock_bench,
    )
    save_manifest(proj, m)

    locked_files = {"spec/spec.py": sha256_file(proj / "spec" / "spec.py")}
    if lock_bench:
        locked_files["pbt/bench.py"] = sha256_file(proj / "pbt" / "bench.py")
    save_locks(
        proj,
        LockState(
            files=locked_files,
            ffi_impl_sha256=ffi_source_hash(m, proj / "lean"),
            ffi_artifacts={"dist/bench_demo_ffi.py": sha256_file(wrapper)},
        ),
    )
    return m


def test_manifest_bench_section_roundtrip_and_default_omission(tmp_path: Path) -> None:
    default_m = ProjectManifest(name="plain", spec_lang="python", impl_lang="lean")
    assert "[bench]" not in dump_manifest(default_m)

    cfg_m = ProjectManifest(
        name="tuned",
        spec_lang="python",
        impl_lang="rust",
        bench_timeout_s=0.75,
        bench_samples=21,
        bench_warmup_ms=40.0,
        bench_sample_ms=120.0,
        bench_min_speedup={"take_wrap": 1.1, "arange_i64": 1.0},
        bench_native_cpu=True,
        bench_lock=True,
    )
    save_manifest(tmp_path, cfg_m)
    raw = (tmp_path / "verleank.toml").read_text(encoding="utf-8")
    assert "[bench]" in raw
    loaded = load_manifest(tmp_path)
    assert loaded.bench_timeout_s == 0.75
    assert loaded.bench_samples == 21
    assert loaded.bench_warmup_ms == 40.0
    assert loaded.bench_sample_ms == 120.0
    assert loaded.bench_min_speedup == {"take_wrap": 1.1, "arange_i64": 1.0}
    assert loaded.bench_native_cpu is True
    assert loaded.bench_lock is True


def test_bench_multi_scenario_sigkill_baseline_goals_and_tamper(tmp_path: Path) -> None:
    proj = tmp_path / "bench_demo"
    wrapper_body = """
import types

def _raw_work(n: int) -> int:
    return n * 2

_NATIVE = types.SimpleNamespace(work=_raw_work)

def work(n: int) -> int:
    return _NATIVE.work(n)
"""
    bench_body = """
def bench_cases_work():
    return {
        "normal": (1000,),
        "adversarial_hang": (-1,),
    }

def bench_sut_work(n: int) -> int:
    if n < 0:
        while True:
            pass
    # Deliberately slower pure-Python loop
    acc = 0
    for _ in range(500):
        acc += n
    return n * 2
"""
    _make_fake_verified_python_project(
        proj,
        wrapper_body=wrapper_body,
        bench_body=bench_body,
        min_speedup={"work": 2.0},
        lock_bench=True,
    )

    rep = bench_project(proj, save_as_baseline=True)
    assert rep.verified
    assert rep.check_passed
    assert rep.baseline_saved
    assert len(rep.results) == 2

    by_sc = {r.scenario: r for r in rep.results}
    normal = by_sc["normal"]
    assert normal.output_matched is True
    assert normal.verified_raw is not None
    assert normal.speedup_vs_sut is not None and normal.speedup_vs_sut > 2.0

    adv = by_sc["adversarial_hang"]
    assert adv.sut is not None and adv.sut.timed_out is True
    assert adv.speedup_vs_sut is not None and math.isinf(adv.speedup_vs_sut)

    assert len(rep.summaries) == 1
    assert rep.summaries[0].timeout_wins == 1
    assert rep.summaries[0].goal_passed is True

    # Baseline saved & comparison works via CLI `--json --compare --check`
    assert "work/normal" in load_baseline(proj)
    assert cli_main(["bench", str(proj), "--compare", "--check", "--json"]) == 0
    # Verify optimize prompt generation
    opt_prompt = write_optimize_prompt(proj, load_manifest(proj))
    text = opt_prompt.read_text(encoding="utf-8")
    assert "Verified Optimization Task" in text
    assert "geomean >= `2.00x`" in text

    # Tampering with locked `pbt/bench.py` refuses benchmark without `--allow-unverified`
    (proj / "pbt" / "bench.py").write_text(bench_body + "\n# tampered\n", encoding="utf-8")
    with pytest.raises(BenchError, match="Locked spec/bench file modified"):
        bench_project(proj)

    # `--allow-unverified` runs but marks [UNVERIFIED] and fails `--check` & `--save-baseline`
    unv = bench_project(proj, allow_unverified=True)
    assert not unv.verified
    assert not unv.check_passed
    with pytest.raises(BenchError, match="UNVERIFIED"):
        bench_project(proj, allow_unverified=True, save_as_baseline=True)


def test_bench_detects_output_mismatch_and_speedup_goal_failure(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    proj = tmp_path / "mismatch_demo"
    _make_fake_verified_python_project(
        proj,
        wrapper_body="def work(n: int) -> int:\n    return n + 999\n",
        bench_body=(
            "def bench_cases_work():\n    return {'small': (10,)}\n"
            "def bench_sut_work(n: int) -> int:\n    return n * 2\n"
        ),
        min_speedup={"work": 1000.0},
    )
    rc = cli_main(["bench", str(proj), "--check", "--json"])
    assert rc == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["check_passed"] is False
    assert payload["results"][0]["output_matched"] is False


@pytest.mark.skipif(shutil.which("cargo") is None, reason="Requires cargo")
def test_inspect_rust_asm_detects_div_vs_no_div(tmp_path: Path) -> None:
    proj = tmp_path / "asm_demo"
    (proj / "rust" / "src").mkdir(parents=True)
    (proj / "rust" / "Cargo.toml").write_text(
        '[package]\nname = "asm_demo"\nversion = "0.1.0"\nedition = "2021"\n',
        encoding="utf-8",
    )
    (proj / "rust" / "src" / "lib.rs").write_text(
        """
#[inline(never)]
pub fn with_mod(x: u64, n: u64) -> u64 {
    x % n
}

#[inline(never)]
pub fn pure_add(x: u64, y: u64) -> u64 {
    x.wrapping_add(y)
}
""",
        encoding="utf-8",
    )
    m = ProjectManifest(
        name="asm_demo",
        spec_lang="lean",
        impl_lang="rust",
        rust_crate_name="asm_demo",
        rust_namespace="AsmDemo",
    )
    reps = inspect_rust_asm(proj, m, ["with_mod", "pure_add"])
    by_name = {r.target: r for r in reps}
    assert "with_mod" in by_name and "pure_add" in by_name
    assert by_name["with_mod"].has_div is True
    assert by_name["pure_add"].has_div is False
    assert by_name["pure_add"].instruction_count > 0
