"""Host QA tests for the unified drop-in integration v4 (Track 2 kernel with
Offsetmap_core + Model_core + Engine hooks + Non-Eva v3 subsystems + v4
subsystems [Parser, KernelSpec, WpBackend, From/PDG/Slicing/Sparecode/Impact/
Scope] + 8 Track 1 overlaid Eva domain plugins).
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
NON_EVA = DROPIN / "non_eva_patch"
V4 = DROPIN / "v4_patch"
REPORT = DROPIN / "reports" / "unified_dropin_report.json"
README = UNIFIED / "README.md"
TCB_AUDIT = UNIFIED / "TCB_AUDIT.md"

UNIFIED_FILES = (
    "README.md",
    "TCB_AUDIT.md",
    "ptests_classification.json",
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
    24,
    25,
    26,
    27,
    28,
    29,
    30,
    31,
    32,
    33,
    34,
    41,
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
EXPECTED_NON_EVA_ISSUES = [
    162,
    165,
    192,
    193,
    194,
    195,
    196,
    197,
    199,
    200,
    201,
    202,
    210,
    211,
    221,
    231,
    232,
    233,
    235,
    236,
    237,
    238,
    239,
    240,
    243,
    244,
    245,
    282,
    298,
]
EXPECTED_V4_ISSUES = [
    *range(212, 216),
    *range(222, 227),
    *range(299, 342),
]
EXPECTED_PROBE_ISSUES = {1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 38, 106}
EXPECTED_SUITES = {
    "plugins/eva/tests/value",
    "plugins/eva/tests/float",
    "plugins/eva/tests/builtins",
    "plugins/eva/tests/secure_flow",
    "plugins/rte/tests/basic",
    "plugins/rte/tests/manual",
    "plugins/wp/tests/wp_acsl",
    "plugins/wp/tests/wp_bytes",
    "plugins/wp/tests/wp_typed",
    "plugins/wp/tests/wp_tip",
    "plugins/wp/tests/wp_bts",
    "plugins/report/tests/report",
    "plugins/pdg/tests/pdg",
    "plugins/slicing/tests/slicing",
    "plugins/sparecode/tests/sparecode",
    "plugins/impact/tests/impact",
    "plugins/scope/tests/scope",
    "tests/syntax",
    "tests/spec",
}
EXPECTED_CORPUS_COMPARISONS = {
    "cvalue",
    "cvalue_taint_native",
    "cvalue_taint_verified",
    "cvalue_octagon_verified",
    "cvalue_gauges_verified",
    "cvalue_bitwise_verified",
    "cvalue_multidim_verified",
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
    n_files = _patch_files(NON_EVA / "verified-non-eva.patch")
    v4_subs = {
        sub: _patch_files(V4 / "patches" / f"{sub}.patch")
        for sub in ("lib_reexport", "parser", "kernelspec", "wpbackend", "fps")
    }
    v4_files = set().union(*v4_subs.values())

    assert len(k_files) == 13
    assert len(e_files) == 8
    assert len(n_files) == 23
    assert len(v4_files) == 57
    assert k_files.isdisjoint(e_files), f"k & e overlap: {sorted(k_files & e_files)}"
    assert k_files.isdisjoint(n_files), f"k & n overlap: {sorted(k_files & n_files)}"
    assert e_files.isdisjoint(n_files), f"e & n overlap: {sorted(e_files & n_files)}"
    assert k_files.isdisjoint(v4_files), f"k & v4 overlap: {sorted(k_files & v4_files)}"
    assert e_files.isdisjoint(v4_files), f"e & v4 overlap: {sorted(e_files & v4_files)}"

    sub_names = list(v4_subs)
    for i, a in enumerate(sub_names):
        for b in sub_names[i + 1 :]:
            assert v4_subs[a].isdisjoint(v4_subs[b]), f"v4 {a} & {b} overlap: {sorted(v4_subs[a] & v4_subs[b])}"

    assert all(f.startswith("src/kernel/") for f in k_files)
    assert all(f.startswith("plugins/eva/src/") for f in e_files)

    k_lib = _public_name(KERNEL / "verified_cores.dune")
    e_lib = _public_name(ENGINE / "verified_engine_cores.dune")
    n_lib = _public_name(NON_EVA / "verified_non_eva_cores.dune")
    v4_lib = _public_name(V4 / "verified_v4_cores.dune")
    assert k_lib == "frama-c.verified_cores"
    assert e_lib == "frama-c.verified_engine_cores"
    assert n_lib == "frama-c.verified_non_eva_cores"
    assert v4_lib == "frama-c.verified_v4_cores"
    assert len({k_lib, e_lib, n_lib, v4_lib}) == 4

    rep = _report()
    comp = rep["composition"]
    assert comp["patches_disjoint"] is True
    assert comp["overlap_files"] == []
    assert comp["library_collision"] is False
    assert comp["kernel_library"] == k_lib
    assert comp["engine_library"] == e_lib
    assert comp["non_eva_library"] == n_lib
    assert comp["v4_library"] == v4_lib
    assert set(comp["kernel_patch_files"]) == k_files
    assert set(comp["engine_patch_files"]) == e_files
    assert set(comp["non_eva_patch_files"]) == n_files
    assert set(comp["v4_patch_files"]) == v4_files
    assert comp["registered_verified_domains"] == [
        "verified-bitwise",
        "verified-equality",
        "verified-gauges",
        "verified-multidim",
        "verified-octagon",
        "verified-sign",
        "verified-symbolic-locs",
        "verified-taint",
    ]


@pytest.mark.unit
def test_unified_report_all_live_defects_fixed_and_zero_control_regressions() -> None:
    rep = _report()
    summ = rep["summary"]

    assert summ["total_verified_cores"] == 25
    assert summ["total_live_issues_fixed_count"] == 129
    assert len(summ["total_live_issues_fixed"]) == 129

    # Kernel probe (23 probes: #1-#8, #12-#17, #38, #106 + 7 op/crash probes)
    probe = rep["kernel_probe"]
    assert len(probe) == 23
    assert {p["issue"] for p in probe if p["issue"] is not None} == EXPECTED_PROBE_ISSUES
    assert summ["probe_native_unsound"] == 23
    assert summ["probe_unified_unsound"] == 0
    assert all(p["unified"]["sound"] is True for p in probe)

    # Track 2 Eva reproducers
    t2 = {e["issue"]: e for e in rep["track2_eva_reproducers"]}
    assert t2[4]["verdict"] == "fixed"
    assert t2[106]["verdict"] == "fixed"
    assert summ["track2_eva_fixed"] == 2
    assert summ["track2_eva_regressed"] == 0

    # Track 1 (88 cases across 8 domains) + Engine (16 cases) + Non-Eva (34 cases) + v4 (144 cases)
    assert summ["track1_cases"] == 88
    assert summ["track1_cases_meeting_expectation"] == 88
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

    assert summ["non_eva_cases"] == 34
    assert summ["non_eva_issues_total"] == len(EXPECTED_NON_EVA_ISSUES)
    assert summ["non_eva_issues_fixed_count"] == len(EXPECTED_NON_EVA_ISSUES)
    assert summ["non_eva_issues_fixed"] == EXPECTED_NON_EVA_ISSUES
    assert summ["non_eva_defect_unsound_unified"] == 0
    assert summ["non_eva_control_regressions"] == 0

    assert summ["v4_cases"] == 144
    assert summ["v4_issues_total"] == len(EXPECTED_V4_ISSUES)
    assert summ["v4_issues_fixed_count"] == len(EXPECTED_V4_ISSUES)
    assert summ["v4_issues_fixed"] == EXPECTED_V4_ISSUES
    assert summ["v4_defect_unsound_unified"] == 0
    assert summ["v4_defect_crashes_unified"] == 0
    assert summ["v4_control_regressions"] == 0

    # Consolidated live Eva defect matrix (34/34 live Eva issues)
    assert summ["live_defects_total_count"] == len(EXPECTED_LIVE_ISSUES)
    assert summ["live_defects_fixed_count"] == len(EXPECTED_LIVE_ISSUES)
    assert summ["live_defects_fixed_issues"] == EXPECTED_LIVE_ISSUES
    matrix = {d["issue"]: d for d in rep["live_defects_matrix"]}
    assert sorted(matrix) == EXPECTED_LIVE_ISSUES
    for iss in EXPECTED_LIVE_ISSUES:
        assert matrix[iss]["fixed"] is True, f"issue #{iss} not fixed"
        assert matrix[iss]["unified_sound"] is True, f"issue #{iss} not unified_sound"
        assert matrix[iss]["full_stack_sound"] is True, f"issue #{iss} not full_stack_sound"

    # Cross-layer simultaneous 8-domain check (107/107 sound)
    cl = rep["cross_layer_interaction"]
    assert cl["cases_checked"] == 107
    assert cl["crashes"] == []
    assert cl["soundness_regressions"] == []
    assert cl["tracked_interactions"] == []
    assert cl["unexpected_soundness_regressions"] == []
    assert cl["control_differences"] == []


@pytest.mark.unit
def test_unified_report_upstream_ptests_nineteen_suites_and_domain_tests() -> None:
    rep = _report()
    up = rep["upstream_eva_tests"]
    suites = up["suites"]
    assert set(suites) == EXPECTED_SUITES

    total_cases = sum(s["test_cases"] for s in suites.values())
    assert total_cases == 2207
    assert rep["summary"]["upstream_tests"] == 2207
    assert rep["summary"]["upstream_tests_identical"] == 2147
    assert up["unexpected_regressions"] == []
    assert rep["summary"]["unexpected_regressions"] == 0
    assert rep["summary"]["upstream_tests_soundness_fix"] == 54
    assert rep["summary"]["upstream_tests_precision"] == 6
    assert len(up["timing"]["native_seconds"]) == 3
    assert len(up["timing"]["unified_seconds"]) == 3

    k_cls = json.loads((KERNEL / "ptests_classification.json").read_text(encoding="utf-8"))
    e_cls = json.loads((ENGINE / "reproducers" / "expect.json").read_text(encoding="utf-8"))["ptests_classification"]
    ne_cls = json.loads((NON_EVA / "ptests_classification.json").read_text(encoding="utf-8"))
    v4_cls = json.loads((V4 / "ptests_classification.json").read_text(encoding="utf-8"))
    u_cls = json.loads((UNIFIED / "ptests_classification.json").read_text(encoding="utf-8"))
    all_cls = set(k_cls) | set(e_cls) | set(ne_cls) | set(v4_cls) | set(u_cls)
    differing = {f"{suite}/{case}" for suite, v in suites.items() for case in v["differing"]}
    assert differing == all_cls

    # Upstream octagon, gauges, bitwise, and multidim domain tests (11/11 exit 0)
    udom = rep["upstream_domain_tests"]
    assert udom["all_exit_zero"] is True
    assert len(udom["tests"]) == 11
    for t in udom["tests"]:
        assert t["native"]["exit"] == 0 and t["verified"]["exit"] == 0, t["test"]
        assert t["same_assertions"] is True, t["test"]
        assert t["same_statements_reached"] is True, t["test"]
        if t["domain"] in ("octagon", "gauges", "bitwise") or t["test"] == "multidim.c":
            assert t["same_alarms"] is True, t["test"]


@pytest.mark.unit
def test_unified_report_corpus_zero_misses_and_zero_unchecked() -> None:
    rep = _report()
    comps = rep["corpus"]["comparisons"]
    assert set(comps) == EXPECTED_CORPUS_COMPARISONS
    for name, cfg in comps.items():
        assert cfg["programs_count"] == 20, name
        if name not in ("cvalue_multidim_verified", "full_stack"):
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
    assert summ["corpus_oracle_contained_unified"] == 768
    assert summ["corpus_oracle_contained_unified"] == sum(c["oracle_contained_unified"] for c in comps.values())


@pytest.mark.unit
def test_unified_readme_headline_numbers_match_report() -> None:
    rep = _report()
    summ = rep["summary"]
    readme = README.read_text(encoding="utf-8")

    assert f"`{summ['rebuild_and_install_seconds']} s`" in readme
    assert (
        f"`{summ['probe_native_unsound']}/23` native unsound, `{summ['probe_unified_unsound']}/23` unified unsound"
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
    assert f"**{summ['total_live_issues_fixed_count']}/129** distinct GitHub issues eliminated" in readme
    assert (
        f"| **Total** | **{summ['upstream_tests']}** | **{summ['upstream_tests_identical']}** | **60** | **54** | **6** | **0** |"
        in readme
    )

    timing = rep["upstream_eva_tests"]["timing"]
    assert f"native median `{timing['native_median']} s`" in readme
    assert f"unified median `{timing['unified_median']} s`" in readme
    assert f"ratio `{timing['overhead_ratio']:.4f}x`" in readme

    comps = rep["corpus"]["comparisons"]
    for key in EXPECTED_CORPUS_COMPARISONS:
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
