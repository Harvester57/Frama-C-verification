"""Host unit tests for Heurix-inspired cost-aware domain search, failure isolation,
Pareto frontiers, coverage-drop anomaly flagging, and post-freeze blueprint hygiene."""

from __future__ import annotations

import json
import pathlib
import re
import sys
from typing import Any

import pytest

BENCH_DIR = pathlib.Path(__file__).resolve().parent.parent
REPO_ROOT = BENCH_DIR.parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import analyze_bench  # noqa: E402
from domain_heuristics import (  # noqa: E402
    CANDIDATE_DOMAINS,
    DomainEvalRecord,
    analyze_domain_sweep_anomalies,
    canonical_domain_subset,
    classify_domain_anomaly,
    compute_pareto_frontier,
    cost_aware_decremental_search,
    cost_aware_incremental_search,
    extract_ocaml_backtrace,
    format_eva_domains_flag,
    minimize_failure_subset,
)

PROBE_REPORT_PATH = BENCH_DIR / "reports" / "domain_heuristics_probe_report.json"
BLUEPRINTS = (
    REPO_ROOT / "docs" / "PLAN_CIL_NATIVE_HEURISTICS.md",
    REPO_ROOT / "docs" / "PLAN_WP_SOLVER_HEURISTICS.md",
)

EMOJI_RE = re.compile("[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\u2600-\u27bf\ufe0f]+")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
FLAGGED_WORDING_RE = re.compile(r"(?i)\bwired live\b|\bconfirmed\b|\beliminat\w*|\b100[ \t]?%")


def _rec(
    domains: tuple[str, ...],
    *,
    exit_code: int = 0,
    timed_out: bool = False,
    wall_s: float = 1.0,
    alarms: int = 10,
    stmts: int | None = 100,
    stmts_total: int | None = 120,
    exc: str | None = None,
) -> DomainEvalRecord:
    return DomainEvalRecord(
        domains=canonical_domain_subset(domains),
        exit_code=exit_code,
        timed_out=timed_out,
        wall_s=wall_s,
        rss_mib=128.0,
        alarms_total=alarms,
        sure_alarms=0,
        statements_reached=stmts,
        statements_total=stmts_total,
        exception_class=exc,
        exception_excerpt=(exc or ""),
    )


def test_canonical_subset_and_flag_formatting() -> None:
    assert canonical_domain_subset(["multidim", "sign", "cvalue", "sign"]) == ("cvalue", "sign", "multidim")
    assert format_eva_domains_flag(("symbolic-locs", "octagon"), "vanilla") == "cvalue,symbolic-locations,octagon"
    assert (
        format_eva_domains_flag(("symbolic-locs", "octagon"), "verified")
        == "cvalue,verified-symbolic-locs,verified-octagon"
    )
    with pytest.raises(ValueError):
        canonical_domain_subset(["nonexistent-domain"])


def test_decremental_prunes_redundant_domains_and_respects_cost_weight() -> None:
    # octagon cuts 4 alarms cheaply (+0.5s); multidim cuts 1 alarm at +50s; sign is redundant.
    def _eval(doms: tuple[str, ...]) -> DomainEvalRecord:
        s = set(doms)
        alarms = 10 - (4 if "octagon" in s else 0) - (1 if "multidim" in s else 0)
        wall = (
            1.0 + (0.2 if "sign" in s else 0.0) + (0.5 if "octagon" in s else 0.0) + (50.0 if "multidim" in s else 0.0)
        )
        return _rec(doms, wall_s=wall, alarms=alarms)

    # Pure alarm-preserving decremental drops sign, keeps octagon and multidim.
    pure = cost_aware_decremental_search(("sign", "octagon", "multidim"), _eval, cost_weight=0.0)
    assert pure.selected_domains == ("cvalue", "octagon", "multidim")
    assert pure.selected_record.alarms_total == 5

    # Cost-weighted decremental (0.1 alarms/sec) drops the +50s multidim domain (5.0 penalty > 1 alarm).
    costed = cost_aware_decremental_search(("sign", "octagon", "multidim"), _eval, cost_weight=0.1)
    assert costed.selected_domains == ("cvalue", "octagon")
    assert costed.selected_record.alarms_total == 6
    assert costed.selected_record.wall_s == pytest.approx(1.5)


def test_decremental_recovers_from_single_and_multi_domain_initial_timeouts() -> None:
    # Case 1: single bad domain (multidim) times out Omega = T.
    def _eval_one_bad(doms: tuple[str, ...]) -> DomainEvalRecord:
        s = set(doms)
        if "multidim" in s:
            return _rec(doms, exit_code=124, timed_out=True, wall_s=60.0, alarms=0, stmts=None, exc="Timeout")
        alarms = 10 - (3 if "gauges" in s else 0)
        return _rec(doms, wall_s=1.0 + 0.5 * (len(s) - 1), alarms=alarms)

    res1 = cost_aware_decremental_search(("sign", "gauges", "multidim"), _eval_one_bad)
    assert res1.selected_record.succeeded
    assert res1.selected_domains == ("cvalue", "gauges")
    assert res1.fallback_filtered_domains == ()

    # Case 2: TWO domains (equality and multidim) independently crash/timeout;
    # primary single-drop pass stays stuck, fallback singleton filter recovers cleanly.
    def _eval_two_bad(doms: tuple[str, ...]) -> DomainEvalRecord:
        s = set(doms)
        if "equality" in s or "multidim" in s:
            return _rec(doms, exit_code=125, timed_out=False, wall_s=2.0, alarms=0, stmts=None, exc="Assert_failure")
        alarms = 10 - (2 if "octagon" in s else 0)
        return _rec(doms, wall_s=1.0 + 0.3 * (len(s) - 1), alarms=alarms)

    res2 = cost_aware_decremental_search(("equality", "octagon", "multidim"), _eval_two_bad)
    assert res2.selected_record.succeeded
    assert res2.selected_domains == ("cvalue", "octagon")
    assert set(res2.fallback_filtered_domains) == {"equality", "multidim"}


def test_coverage_drop_guard_blocks_issue_198_style_silent_bottom() -> None:
    # Simulates #198: enabling equality drops alarms 10 -> 4 by killing 25 reachable statements.
    def _eval(doms: tuple[str, ...]) -> DomainEvalRecord:
        s = set(doms)
        if "equality" in s:
            return _rec(doms, wall_s=1.4, alarms=4, stmts=75)
        if "octagon" in s:
            return _rec(doms, wall_s=1.6, alarms=7, stmts=100)
        return _rec(doms, wall_s=1.0, alarms=10, stmts=100)

    dec = cost_aware_decremental_search(("equality", "octagon"), _eval, guard_coverage=True)
    assert dec.selected_domains == ("cvalue", "octagon")
    assert "equality" in dec.coverage_guarded_domains
    high_anoms = [a for a in dec.anomalies if a.kind == "coverage_drop_with_alarm_drop"]
    assert high_anoms and all(a.severity_hint == "high" for a in high_anoms)

    inc = cost_aware_incremental_search(("equality", "octagon"), _eval, guard_coverage=True)
    assert inc.selected_domains == ("cvalue", "octagon")
    assert "equality" in inc.coverage_guarded_domains


def test_incremental_search_enforces_rate_and_wall_budget() -> None:
    def _eval(doms: tuple[str, ...]) -> DomainEvalRecord:
        s = set(doms)
        alarms = 20 - (5 if "gauges" in s else 0) - (1 if "octagon" in s else 0) - (8 if "multidim" in s else 0)
        wall = (
            1.0
            + (1.0 if "gauges" in s else 0.0)
            + (20.0 if "octagon" in s else 0.0)
            + (40.0 if "multidim" in s else 0.0)
        )
        return _rec(doms, wall_s=wall, alarms=alarms)

    res = cost_aware_incremental_search(
        ("gauges", "octagon", "multidim"),
        _eval,
        min_alarms_per_second=1.0,
        max_wall_s=15.0,
    )
    # gauges: 5 alarms / 1.0s = 5.0 >= 1.0 (kept); octagon: 1/20s = 0.05 < 1.0 (rejected);
    # multidim: wall 42s > 15s (rejected).
    assert res.selected_domains == ("cvalue", "gauges")


def test_minimize_failure_subset_isolates_interacting_pair() -> None:
    # Failure triggers only when BOTH equality AND multidim are enabled together.
    def _eval(doms: tuple[str, ...]) -> DomainEvalRecord:
        s = set(doms)
        if {"equality", "multidim"}.issubset(s):
            return _rec(doms, exit_code=124, timed_out=True, wall_s=60.0, alarms=0, stmts=None, exc="Timeout")
        return _rec(doms, wall_s=2.0, alarms=5)

    res = minimize_failure_subset(CANDIDATE_DOMAINS, _eval, match_exception_class=True)
    assert res.reproduced is True
    assert res.minimal_domains == ("cvalue", "equality", "multidim")
    assert res.minimal_record.timed_out is True


def test_pareto_frontier_and_anomaly_classification() -> None:
    base = _rec(("cvalue",), wall_s=1.0, alarms=20, stmts=100)
    r_dom = _rec(("cvalue", "sign"), wall_s=2.0, alarms=20, stmts=100)  # dominated by base
    r_good = _rec(("cvalue", "gauges"), wall_s=2.5, alarms=12, stmts=100)  # Pareto optimal
    r_best = _rec(("cvalue", "gauges", "octagon"), wall_s=5.0, alarms=8, stmts=100)  # Pareto optimal
    r_crash = _rec(("cvalue", "multidim"), exit_code=125, wall_s=0.8, alarms=0, stmts=None, exc="Assert_failure")
    r_cov = _rec(("cvalue", "equality"), wall_s=1.2, alarms=15, stmts=80)

    frontier = compute_pareto_frontier([base, r_dom, r_good, r_best, r_crash], baseline=base)
    assert [p.domains for p in frontier] == [
        ("cvalue",),
        ("cvalue", "gauges"),
        ("cvalue", "octagon", "gauges"),
    ]
    assert frontier[1].alarm_reduction_vs_baseline == 8
    assert frontier[1].alarms_removed_per_extra_sec == pytest.approx(8 / 1.5, rel=1e-3)

    a_crash = classify_domain_anomaly(base, r_crash)
    assert a_crash is not None and a_crash.kind == "domain_crash_or_error" and a_crash.severity_hint == "high"
    a_cov = classify_domain_anomaly(base, r_cov)
    assert a_cov is not None and a_cov.kind == "coverage_drop_with_alarm_drop" and a_cov.severity_hint == "high"
    anoms = analyze_domain_sweep_anomalies(base, [r_dom, r_good, r_crash, r_cov])
    assert [a.kind for a in anoms[:2]] == ["coverage_drop_with_alarm_drop", "domain_crash_or_error"]


def test_extract_ocaml_backtrace() -> None:
    stderr = (
        'Fatal error: exception Assert_failure("src/plugins/eva/domains/multidim/segmentation.ml", 515, 4)\n'
        'Raised at Eva_multidim__Segmentation.partition in file "segmentation.ml", line 515\n'
        'Called from Eva_multidim__Typed_memory.assign in file "typed_memory.ml", line 531\n'
    )
    frames = extract_ocaml_backtrace("", stderr)
    assert len(frames) == 3
    assert "segmentation.ml" in frames[0]


def test_classify_eva_user_error_captures_detail_line() -> None:
    stdout = (
        "[eva:recursion] count.c:70: detected recursive call of function count.\n"
        "[eva] count.c:70: User Error:\n"
        "  The multidim domain relies on the cell memory model, which does not support recursive calls yet.\n"
        "[kernel] Plug-in eva aborted: invalid user input.\n"
    )
    cls, excerpt = analyze_bench.classify_exception(stdout, "Exit status: 1\n", 1)
    assert cls == "User_error"
    assert "does not support recursive calls yet" in excerpt


def test_post_freeze_blueprints_hygiene_and_links() -> None:
    for path in BLUEPRINTS:
        assert path.exists(), f"missing blueprint {path}"
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF found in {path}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji found in {path}"
        assert not FLAGGED_WORDING_RE.search(text), f"flagged alignment wording found in {path}"
        for target in MD_LINK_RE.findall(text):
            if target.startswith(("http://", "https://", "#")):
                continue
            assert target.startswith(("./", "../")), f"non-explicit relative link '{target}' in {path.name}"
            rel_no_anchor = target.split("#", 1)[0]
            resolved = (path.parent / rel_no_anchor).resolve()
            assert resolved.exists(), f"broken relative link '{target}' in {path.name} -> {resolved}"


def test_committed_probe_report_schema_if_present() -> None:
    assert PROBE_REPORT_PATH.exists(), f"missing committed offline probe report {PROBE_REPORT_PATH}"
    data: dict[str, Any] = json.loads(PROBE_REPORT_PATH.read_text(encoding="utf-8"))
    assert data["schema_version"] == "1.0"
    assert data["kind"] == "domain_heuristics_probe_report"
    assert data["metadata"]["network_mode"] == "none"
    assert data["metadata"]["docker_image"] == "framac-realworld-corpus:local"

    gs_targets = {t["target_id"]: t for t in data["heurix_table4_multidim_probe"]["targets"]}
    assert set(gs_targets.keys()) == {"oscs_gnugo", "oscs_stmr"}
    for tid, tdata in gs_targets.items():
        assert len(tdata["evaluations"]) == 3, f"expected 3 configs for {tid}"
        assert tdata["evaluations"][0]["domains"] == ["cvalue"]
        assert tdata["evaluations"][0]["succeeded"] is True, f"cvalue control should pass for {tid}"
        assert tdata["evaluations"][1]["exception_class"] == "User_error"
        assert "does not support recursive calls" in tdata["evaluations"][1]["exception_excerpt"]

    sweep = data["representative_domain_sweep"]
    assert sweep["kind"] == "domain_sweep"
    assert len(sweep["targets"]) == 6
    for tgt in sweep["targets"]:
        assert tgt["baseline"]["succeeded"] is True
        assert "decremental" in tgt["searches"]
        assert len(tgt["pareto_frontier"]) >= 1
