"""Host QA tests for the unified drop-in integration v2 (Track 2 kernel with
Cvalue_core + Engine hooks + 6 Track 1 overlaid Eva domain plugins).

Checks:
  1. Strict patch disjointness (kernel_patch 7 files vs engine_patch 8 files)
     and zero library name collision.
  2. Unified report completeness: all 25 live Eva defects (#4, #9, #10, #18,
     #19, #21, #22, #32, #33, #34, #43-#48, #57-#61, #106, #117, #181, #198)
     fixed plus 12/12 kernel probe checks (#1-#4, #8, #38, #106 + 5 Cvalue_core
     probes), 0 control regressions, 89/89 simultaneous 6-domain cross-layer
     cases sound with 0 tracked interactions, exact 5 classified ptests diffs
     across all 4 suites (747 cases) with 0 unexpected regressions and 0
     kernel/float/builtins diffs, 5/5 upstream octagon/gauges domain tests
     matching native alarms, 0 corpus soundness misses, and 0 unchecked oracles.
  3. README headline numbers match unified_dropin_report.json.
  4. Hygiene: LF line endings, explicit ./ or ../ Markdown links that resolve,
     and zero emojis / non-text symbols.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import pytest

DROPIN = Path(__file__).resolve().parents[1]
UNIFIED = DROPIN / "unified_patch"
KERNEL = DROPIN / "kernel_patch"
ENGINE = DROPIN / "engine_patch"
REPORT = DROPIN / "reports" / "unified_dropin_report.json"
README = UNIFIED / "README.md"
TCB_AUDIT = UNIFIED / "TCB_AUDIT.md"

UNIFIED_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "run_unified_dropin.sh",
    "unified_report.py",
)

EXPECTED_LIVE_ISSUES = [
    4,
    9,
    10,
    18,
    19,
    21,
    22,
    32,
    33,
    34,
    43,
    44,
    45,
    46,
    47,
    48,
    57,
    58,
    59,
    60,
    61,
    106,
    117,
    181,
    198,
]
EXPECTED_PROBE_ISSUES = {1, 2, 3, 4, 8, 38, 106}
EXPECTED_SUITES = {
    "plugins/eva/tests/value",
    "plugins/eva/tests/float",
    "plugins/eva/tests/builtins",
    "plugins/eva/tests/secure_flow",
}
EXPECTED_PTESTS_DIFFS = {
    "plugins/eva/tests/secure_flow/malloc3.0",
    "plugins/eva/tests/secure_flow/loop3.0",
    "plugins/eva/tests/secure_flow/loop4.0",
    "plugins/eva/tests/secure_flow/loop5.0",
    "plugins/eva/tests/value/taint.0",
}
EXPECTED_CORPUS_COMPARISONS = {
    "cvalue",
    "cvalue_taint_native",
    "cvalue_taint_verified",
    "cvalue_octagon_verified",
    "cvalue_gauges_verified",
    "full_stack",
}
EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")


def _report() -> dict[str, Any]:
    data: dict[str, Any] = json.loads(REPORT.read_text(encoding="utf-8"))
    return data


def _patch_files(patch_path: Path) -> set[str]:
    text = patch_path.read_text(encoding="utf-8")
    return set(re.findall(r"^diff --git a/(\S+) b/\S+$", text, flags=re.MULTILINE))


def _public_name(dune_path: Path) -> str:
    text = dune_path.read_text(encoding="utf-8")
    match = re.search(r"\(public_name\s+([^)\s]+)\)", text)
    assert match is not None, f"missing public_name in {dune_path}"
    return match.group(1)


@pytest.mark.unit
def test_patches_strictly_disjoint_and_no_library_collision() -> None:
    k_files = _patch_files(KERNEL / "verified-kernel.patch")
    e_files = _patch_files(ENGINE / "verified-engine.patch")
    assert len(k_files) == 7
    assert len(e_files) == 8
    assert k_files.isdisjoint(e_files), f"overlapping files: {sorted(k_files & e_files)}"
    assert all(f.startswith("src/kernel/") for f in k_files)
    assert all(f.startswith("plugins/eva/src/") for f in e_files)

    k_lib = _public_name(KERNEL / "verified_cores.dune")
    e_lib = _public_name(ENGINE / "verified_engine_cores.dune")
    assert k_lib == "frama-c.verified_cores"
    assert e_lib == "frama-c.verified_engine_cores"
    assert k_lib != e_lib

    rep = _report()
    comp = rep["composition"]
    assert comp["patches_disjoint"] is True
    assert comp["overlap_files"] == []
    assert comp["library_collision"] is False
    assert comp["kernel_library"] == k_lib
    assert comp["engine_library"] == e_lib
    assert set(comp["kernel_patch_files"]) == k_files
    assert set(comp["engine_patch_files"]) == e_files
    assert comp["registered_verified_domains"] == [
        "verified-equality",
        "verified-gauges",
        "verified-octagon",
        "verified-sign",
        "verified-symbolic-locs",
        "verified-taint",
    ]


@pytest.mark.unit
def test_unified_report_all_live_defects_fixed_and_zero_control_regressions() -> None:
    rep = _report()
    summ = rep["summary"]

    # Kernel probe (#1-#4, #8, #38, #106 + 5 Cvalue_core op probes)
    probe = rep["kernel_probe"]
    assert len(probe) == 12
    assert {p["issue"] for p in probe if p["issue"] is not None} == EXPECTED_PROBE_ISSUES
    assert summ["probe_native_unsound"] == 12
    assert summ["probe_unified_unsound"] == 0
    assert all(p["unified"]["sound"] is True for p in probe)

    # Track 2 Eva reproducers
    t2 = {e["issue"]: e for e in rep["track2_eva_reproducers"]}
    assert t2[4]["verdict"] == "fixed"
    assert t2[106]["verdict"] == "fixed"
    assert summ["track2_eva_fixed"] == 2
    assert summ["track2_eva_regressed"] == 0

    # Track 1 (70 cases across 6 domains) + Engine (16 cases)
    assert summ["track1_cases"] == 70
    assert summ["track1_cases_meeting_expectation"] == 70
    assert summ["track1_control_regressions"] == 0
    assert rep["track1_reproducers"]["failures"] == []
    assert rep["track1_reproducers"]["control_regressions"] == []

    assert summ["engine_cases"] == 16
    assert summ["engine_native_taint_meeting_expectation"] == 16
    assert summ["engine_overlay_meeting_expectation"] == 16
    assert summ["engine_control_regressions"] == 0
    assert rep["engine_reproducers"]["failures_native_taint"] == []
    assert rep["engine_reproducers"]["failures_overlay"] == []
    assert rep["engine_reproducers"]["control_regressions"] == []

    # Consolidated live defect matrix (all 25 live Eva defects, including #198, #9, #10, #32, #18, #19)
    assert summ["live_defects_total_count"] == len(EXPECTED_LIVE_ISSUES)
    assert summ["live_defects_fixed_count"] == len(EXPECTED_LIVE_ISSUES)
    assert summ["live_defects_fixed_issues"] == EXPECTED_LIVE_ISSUES
    matrix = {d["issue"]: d for d in rep["live_defects_matrix"]}
    assert sorted(matrix) == EXPECTED_LIVE_ISSUES
    for iss in EXPECTED_LIVE_ISSUES:
        assert matrix[iss]["fixed"] is True, f"issue #{iss} not fixed"
        assert matrix[iss]["unified_sound"] is True, f"issue #{iss} not unified_sound"
        assert matrix[iss]["full_stack_sound"] is True, f"issue #{iss} not full_stack_sound"

    # Cross-layer simultaneous 6-domain check (89/89 sound, #198 resolved)
    cl = rep["cross_layer_interaction"]
    assert cl["cases_checked"] == 89
    assert cl["crashes"] == []
    assert cl["soundness_regressions"] == []
    assert cl["tracked_interactions"] == []
    assert cl["unexpected_soundness_regressions"] == []
    assert cl["control_differences"] == []


@pytest.mark.unit
def test_unified_report_upstream_ptests_four_suites_exact_five_diffs() -> None:
    rep = _report()
    up = rep["upstream_eva_tests"]
    suites = up["suites"]
    assert set(suites) == EXPECTED_SUITES
    assert suites["plugins/eva/tests/value"]["test_cases"] == 554
    assert suites["plugins/eva/tests/float"]["test_cases"] == 55
    assert suites["plugins/eva/tests/builtins"]["test_cases"] == 62
    assert suites["plugins/eva/tests/secure_flow"]["test_cases"] == 76

    total_cases = sum(s["test_cases"] for s in suites.values())
    assert total_cases == 747
    assert rep["summary"]["upstream_tests"] == 747
    assert rep["summary"]["upstream_tests_identical"] == 742

    differing = {f"{suite}/{case}" for suite, v in suites.items() for case in v["differing"]}
    assert differing == EXPECTED_PTESTS_DIFFS
    assert up["kernel_float_builtins_differences"] == []
    assert up["unexpected_regressions"] == []
    assert rep["summary"]["unexpected_regressions"] == 0
    assert rep["summary"]["upstream_tests_soundness_fix"] == 1
    assert rep["summary"]["upstream_tests_precision"] == 4
    assert len(up["timing"]["native_seconds"]) == 3
    assert len(up["timing"]["unified_seconds"]) == 3

    # Upstream octagon and gauges domain tests (5/5 exact match)
    udom = rep["upstream_domain_tests"]
    assert udom["all_exit_zero"] is True
    assert len(udom["tests"]) == 5
    for t in udom["tests"]:
        assert t["native"]["exit"] == 0 and t["verified"]["exit"] == 0, t["test"]
        assert t["same_alarms"] is True, t["test"]
        assert t["same_assertions"] is True, t["test"]
        assert t["same_statements_reached"] is True, t["test"]


@pytest.mark.unit
def test_unified_report_corpus_zero_misses_and_zero_unchecked() -> None:
    rep = _report()
    comps = rep["corpus"]["comparisons"]
    assert set(comps) == EXPECTED_CORPUS_COMPARISONS
    for name, cfg in comps.items():
        assert cfg["programs_count"] == 20, name
        assert cfg["same_assertion_statuses"] == 20, name
        assert cfg["same_alarm_count"] == 20, name
        assert cfg["all_exit_zero"] is True, name
        assert cfg["soundness_misses_native"] == 0, name
        assert cfg["soundness_misses_unified"] == 0, name
        assert cfg["oracle_unchecked_native"] == 0, name
        assert cfg["oracle_unchecked_unified"] == 0, name
        assert cfg["oracle_contained_unified"] > 0, name
        assert cfg["median_overhead_ratio"] is not None, name
        assert cfg["geomean_overhead_ratio"] is not None, name

    summ = rep["summary"]
    assert summ["corpus_soundness_misses_native"] == 0
    assert summ["corpus_soundness_misses_unified"] == 0
    assert summ["corpus_oracle_unchecked_native"] == 0
    assert summ["corpus_oracle_unchecked_unified"] == 0
    assert summ["corpus_oracle_contained_unified"] == sum(c["oracle_contained_unified"] for c in comps.values())


@pytest.mark.unit
def test_unified_readme_headline_numbers_match_report() -> None:
    rep = _report()
    summ = rep["summary"]
    readme = README.read_text(encoding="utf-8")

    assert f"`{summ['rebuild_and_install_seconds']} s`" in readme
    assert (
        f"`{summ['probe_native_unsound']}/12` native unsound, `{summ['probe_unified_unsound']}/12` unified unsound"
        in readme
    )
    assert f"`{summ['track1_cases_meeting_expectation']}/{summ['track1_cases']}` meet expectation" in readme
    assert (
        f"`{summ['engine_overlay_meeting_expectation']}/{summ['engine_cases']}` meet expectation on unified overlaid"
        in readme
    )
    assert (
        f"**{summ['live_defects_fixed_count']}/{summ['live_defects_total_count']}** distinct live Eva issues fixed"
        in readme
    )
    assert (
        f"| **Total** | **{summ['upstream_tests']}** | **{summ['upstream_tests_identical']}** | **5** | **1** | **4** | **0** |"
        in readme
    )

    timing = rep["upstream_eva_tests"]["timing"]
    assert f"native median `{timing['native_median']} s`" in readme
    assert f"unified median `{timing['unified_median']} s`" in readme
    assert f"ratio `{timing['overhead_ratio']:.4f}x`" in readme

    comps = rep["corpus"]["comparisons"]
    for key in (
        "cvalue",
        "cvalue_taint_native",
        "cvalue_taint_verified",
        "cvalue_octagon_verified",
        "cvalue_gauges_verified",
        "full_stack",
    ):
        c = comps[key]
        assert (
            f"| {c['median_overhead_ratio']:.4f} | {c['geomean_overhead_ratio']:.4f} | {c['max_overhead_ratio']:.4f} |"
            in readme
        ), key


@pytest.mark.unit
def test_unified_files_hygiene_lf_ascii_and_explicit_links() -> None:
    paths = [*(UNIFIED / f for f in UNIFIED_FILES), REPORT, Path(__file__)]
    for path in paths:
        assert path.is_file(), path
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF in {path.name}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji in {path.name}"

    for md in (README, TCB_AUDIT):
        text = md.read_text(encoding="utf-8")
        assert all(ord(ch) < 0x2000 for ch in text), f"non-ASCII symbol in {md.name}"
        for target in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", text):
            if target.startswith(("http://", "https://")):
                continue
            assert target.startswith(("./", "../")), f"{md.name}: link {target} must start with ./ or ../"
            assert (md.parent / target).resolve().exists(), f"{md.name}: broken link {target}"
