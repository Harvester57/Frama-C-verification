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
import train_heuristics  # noqa: E402
from domain_heuristics import (  # noqa: E402
    CANDIDATE_DOMAINS,
    CIL_FUNCTION_FEATURE_NAMES,
    CIL_FUNCTION_FEATURE_NAMES_V1,
    CORPUS_MANIFEST_PROJECT_IDS,
    DATASET_SCHEMA_VERSION,
    DATASET_SCHEMA_VERSION_V1,
    EXPANSION_PROJECT_IDS,
    PARTITIONING_SLEVEL_BUCKETS,
    PARTITIONING_UNROLL_BUCKETS,
    VERKER_PROJECT_ID,
    DomainEvalRecord,
    PartitioningAction,
    analyze_domain_sweep_anomalies,
    build_feature_dump_command,
    build_partitioning_probe_configs,
    build_sparse_label_expansion_manifest,
    build_training_dataset,
    build_verker_sparse_label_manifest,
    canonical_domain_subset,
    canonical_project_id,
    classify_domain_anomaly,
    compute_estimated_cost_score,
    compute_pareto_frontier,
    cost_aware_decremental_search,
    cost_aware_incremental_search,
    export_training_dataset,
    extract_ocaml_backtrace,
    format_eva_domains_flag,
    format_eva_domains_function_flag,
    format_eva_partitioning_flags,
    has_taint_annotations,
    label_function_partitioning,
    label_target_per_function,
    load_training_dataset,
    minimize_failure_subset,
    parse_eva_alarms_by_function,
    parse_taint_report_statuses,
    prioritize_functions_for_labeling,
    select_partitioning_action,
    should_accept_domain_activation,
    should_accept_partitioning_action,
    should_accept_taint_activation,
    validate_project_isolation,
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


def _make_feature_entry(
    name: str,
    *,
    callees: list[str] | None = None,
    callers: list[str] | None = None,
    overrides: dict[str, float] | None = None,
) -> dict[str, Any]:
    feats = {k: 0.0 for k in CIL_FUNCTION_FEATURE_NAMES}
    feats["stmt_count"] = 20.0
    feats["cyclomatic_complexity"] = 3.0
    if overrides:
        feats.update(overrides)
    return {
        "name": name,
        "kf_id": abs(hash(name)) % 10000,
        "file": f"{name}.c",
        "line": 10,
        "is_entry_point": name == "main",
        "callees": list(callees or []),
        "callers": list(callers or []),
        "features": feats,
        "feature_vector": [feats[k] for k in CIL_FUNCTION_FEATURE_NAMES],
        "loops": [],
        "branches": [],
    }


def test_per_function_flag_formatting_and_eva_log_parsing() -> None:
    flag_v = format_eva_domains_function_flag(
        {"matrix_sum": ("cvalue", "multidim", "gauges"), "bit_mix": ("bitwise",)},
        mode="verified",
    )
    assert flag_v == "verified-bitwise:bit_mix,verified-gauges:matrix_sum,verified-multidim:matrix_sum"
    flag_u = format_eva_domains_function_flag({"ptr_fn": ("symbolic-locs",)}, mode="vanilla")
    assert flag_u == "symbolic-locations:ptr_fn"

    cmd = build_feature_dump_command(["frama-c", "foo.c"], "/tmp/f.json")
    assert cmd[-4:] == ["-verified-heuristic-mode", "off", "-verified-heuristic-dump-features", "/tmp/f.json"]

    log = (
        "[eva] computing for function main\n"
        "[eva] computing for function matrix_sum\n"
        "[eva:alarm] foo.c:11: Warning: signed overflow.\n"
        "[eva:alarm] foo.c:12: Warning: out of bounds.\n"
        "[eva] Done for function matrix_sum\n"
        "[eva:alarm] foo.c:49: Warning: signed overflow.\n"
        "[eva] Done for function main\n"
    )
    assert parse_eva_alarms_by_function(log) == {"matrix_sum": 2, "main": 1}


def test_callgraph_prioritization_orders_alarmed_and_feeding_neighbors() -> None:
    payload = {
        "functions": [
            _make_feature_entry("isolated_big", overrides={"stmt_count": 500.0}),
            _make_feature_entry("helper_leaf", callers=["mid_fn"], overrides={"stmt_count": 15.0}),
            _make_feature_entry("mid_fn", callees=["helper_leaf"], callers=["alarmed_fn"]),
            _make_feature_entry("alarmed_fn", callees=["mid_fn"], callers=["main"]),
            _make_feature_entry("main", callees=["alarmed_fn"]),
        ]
    }
    ordered = prioritize_functions_for_labeling(
        payload,
        {"alarmed_fn": 3},
        max_callgraph_hops=2,
    )
    names = [f["name"] for f in ordered]
    assert names[0] == "alarmed_fn"
    assert ordered[0]["callgraph_hop"] == 0
    assert set(names[1:3]) == {"main", "mid_fn"}
    assert names[3] == "helper_leaf"
    assert ordered[3]["callgraph_hop"] == 2
    assert "isolated_big" not in names


def test_section_31_acceptance_objective_and_oracle_coverage_guard() -> None:
    base = _rec(("cvalue",), wall_s=1.0, alarms=10, stmts=100)
    cur = base

    # Wall budget violation rejected.
    slow = _rec(("cvalue", "multidim"), wall_s=12.0, alarms=2, stmts=100)
    ok, reason, _ = should_accept_domain_activation(base, cur, slow, max_wall_s=10.0)
    assert not ok and reason == "exceeded_wall_budget"

    # Rate threshold: 2 alarms / 5s = 0.4 < 1.0 rejected; 2 alarms / 1s = 2.0 >= 1.0 accepted.
    low_rate = _rec(("cvalue", "octagon"), wall_s=6.0, alarms=8, stmts=100)
    ok, reason, _ = should_accept_domain_activation(base, cur, low_rate, min_alarms_per_second=1.0)
    assert not ok and reason == "below_min_alarms_per_second"
    good_rate = _rec(("cvalue", "gauges"), wall_s=2.0, alarms=8, stmts=100)
    ok, reason, _ = should_accept_domain_activation(base, cur, good_rate, min_alarms_per_second=1.0)
    assert ok and reason == "accepted_rate_threshold"

    # Coverage drop + alarm drop blocked without oracle or with unconfirmed oracle.
    cov_drop = _rec(("cvalue", "equality"), wall_s=1.2, alarms=4, stmts=75)
    ok, reason, _ = should_accept_domain_activation(base, cur, cov_drop, guard_coverage=True)
    assert not ok and reason == "blocked_by_coverage_drop_guard"

    ok, reason, ov = should_accept_domain_activation(
        base,
        cur,
        cov_drop,
        guard_coverage=True,
        concrete_oracle_fn=lambda: {"ub_free_run": True, "dead_path_confirmed": False},
    )
    assert not ok and not ov and "oracle_unconfirmed" in reason

    ok, reason, ov = should_accept_domain_activation(
        base,
        cur,
        cov_drop,
        guard_coverage=True,
        concrete_oracle_fn=lambda: {"ub_free_run": True, "dead_path_confirmed": True},
    )
    assert ok and ov


def test_per_function_labeling_and_dataset_export_roundtrip(tmp_path: pathlib.Path) -> None:
    payload = {
        "functions": [
            _make_feature_entry(
                "matrix_sum",
                callers=["main"],
                overrides={"array_subscripts_multid": 4.0, "const_bounded_loops": 2.0, "affine_iv_candidates": 2.0},
            ),
            _make_feature_entry(
                "rec_fn",
                callers=["main"],
                callees=["rec_fn"],
                overrides={"array_subscripts_multid": 2.0, "is_recursive": 1.0},
            ),
            _make_feature_entry(
                "bit_fn", callers=["main"], overrides={"bitwise_op_count": 12.0, "bitwise_density": 0.4}
            ),
        ]
    }

    def _eval_assign(assign: dict[str, tuple[str, ...]] | Any) -> DomainEvalRecord:
        alarms = 12
        wall = 1.0
        stmts = 100
        if "multidim" in assign.get("matrix_sum", ()):
            alarms -= 4
            wall += 0.4
        if "gauges" in assign.get("matrix_sum", ()):
            alarms -= 2
            wall += 0.2
        if "equality" in assign.get("matrix_sum", ()):
            # Simulate unsound coverage drop -> must be blocked by guard.
            alarms -= 3
            stmts = 70
            wall += 0.1
        if "bitwise" in assign.get("bit_fn", ()):
            alarms -= 3
            wall += 0.2
        if "multidim" in assign.get("rec_fn", ()):
            return _rec(("cvalue", "multidim"), exit_code=1, wall_s=0.5, alarms=0, stmts=None, exc="User_error")
        doms = ["cvalue"] + [d for ds in assign.values() for d in ds]
        return _rec(tuple(doms), wall_s=wall, alarms=alarms, stmts=stmts)

    res = label_target_per_function(
        target_id="t_demo",
        project_id="proj_demo",
        feature_payload=payload,
        baseline_alarms_by_func={"matrix_sum": 6, "bit_fn": 3, "rec_fn": 3},
        eval_assignment_fn=_eval_assign,
        cost_weight=0.5,
        guard_coverage=True,
    )
    assert res.selected_assignments["matrix_sum"] == ("gauges", "multidim")
    assert res.selected_assignments["bit_fn"] == ("bitwise",)
    assert "rec_fn" not in res.selected_assignments
    by_fn = {fl.function_name: fl for fl in res.function_labels}
    assert "equality" in by_fn["matrix_sum"].coverage_guarded_domains
    assert any(s["reason"] == "skipped_recursive_multidim_gate" for s in by_fn["rec_fn"].steps)
    assert "verified-multidim:matrix_sum" in res.eva_domains_function_flag

    ds = build_training_dataset({"t_demo": payload}, {"t_demo": res})
    out_file = export_training_dataset(ds, tmp_path / "dataset.json")
    assert b"\r\n" not in out_file.read_bytes()
    loaded = load_training_dataset(out_file)
    assert loaded["sample_count"] == 3
    assert len(loaded["samples"][0]["feature_vector"]) == len(CIL_FUNCTION_FEATURE_NAMES)


def _synthetic_cross_project_samples() -> list[dict[str, Any]]:
    samples: list[dict[str, Any]] = []
    for proj_idx in range(6):
        proj = f"project_{proj_idx}"
        for fn_idx in range(6):
            is_bit = fn_idx % 2 == 0
            is_md = fn_idx % 3 == 0
            is_rec = fn_idx == 5
            feats = {k: 0.0 for k in CIL_FUNCTION_FEATURE_NAMES}
            feats["stmt_count"] = float(20 + 10 * fn_idx + proj_idx)
            feats["bitwise_op_count"] = 14.0 if is_bit else 0.0
            feats["bitwise_density"] = 0.35 if is_bit else 0.01
            feats["array_subscripts_multid"] = 3.0 if is_md else 0.0
            feats["const_bounded_loops"] = 2.0 if is_md else 0.0
            feats["is_recursive"] = 1.0 if is_rec else 0.0
            feats["affine_iv_candidates"] = 2.0 if is_md else 0.0
            feats["loop_count"] = 2.0 if is_md else 0.0
            labels = {d: 0 for d in CANDIDATE_DOMAINS}
            if is_bit:
                labels["bitwise"] = 1
            if is_md and not is_rec:
                labels["multidim"] = 1
                labels["gauges"] = 1
            samples.append(
                {
                    "target_id": f"{proj}_t{fn_idx // 3}",
                    "project_id": proj,
                    "function_name": f"fn_{proj_idx}_{fn_idx}",
                    "features": feats,
                    "feature_vector": [feats[k] for k in CIL_FUNCTION_FEATURE_NAMES],
                    "labels": labels,
                }
            )
    return samples


def test_cross_project_splits_have_zero_project_leakage() -> None:
    samples = _synthetic_cross_project_samples()
    train_s, test_s = train_heuristics.cross_project_train_test_split(samples, test_fraction=0.33, seed=7)
    train_projs = {s["project_id"] for s in train_s}
    test_projs = {s["project_id"] for s in test_s}
    assert train_projs and test_projs
    assert train_projs.isdisjoint(test_projs)
    assert len(train_s) + len(test_s) == len(samples)

    folds = train_heuristics.cross_project_kfold_splits(samples, n_folds=3, seed=7)
    assert len(folds) == 3
    seen_test_projs: set[str] = set()
    for tr, te in folds:
        tr_p = {s["project_id"] for s in tr}
        te_p = {s["project_id"] for s in te}
        assert tr_p.isdisjoint(te_p)
        seen_test_projs.update(te_p)
    assert seen_test_projs == {f"project_{i}" for i in range(6)}

    with pytest.raises(ValueError):
        train_heuristics.cross_project_train_test_split([samples[0]], test_fraction=0.25)


def test_gbdt_training_cv_and_deterministic_ocaml_codegen(tmp_path: pathlib.Path) -> None:
    samples = _synthetic_cross_project_samples()
    cv = train_heuristics.evaluate_cross_project(samples, n_folds=3, seed=42, n_estimators=8, max_depth=2)
    assert cv["gbdt"]["micro_f1"] >= 0.90
    assert cv["linear_baseline"]["micro_f1"] >= 0.85

    heads_a = train_heuristics.train_gbdt_ensemble(samples, n_estimators=6, max_depth=2)
    heads_b = train_heuristics.train_gbdt_ensemble(samples, n_estimators=6, max_depth=2)
    ocaml_a = train_heuristics.emit_ocaml_gbdt_section(heads_a, model_version="test-v1")
    ocaml_b = train_heuristics.emit_ocaml_gbdt_section(heads_b, model_version="test-v1")
    assert ocaml_a == ocaml_b
    assert train_heuristics.BEGIN_MARKER in ocaml_a
    assert train_heuristics.END_MARKER in ocaml_a
    assert "head_domain = Bitwise;" in ocaml_a
    assert "head_domain = Multidim;" in ocaml_a

    # Verify splicing into a copy of heuristic_model.ml preserves surrounding code and LF endings.
    src_model = REPO_ROOT / "dropin-integration" / "eva_plugins" / "verified_heuristics" / "heuristic_model.ml"
    dst_model = tmp_path / "heuristic_model.ml"
    dst_model.write_bytes(src_model.read_bytes())
    train_heuristics.splice_ocaml_model(dst_model, ocaml_a)
    raw = dst_model.read_bytes()
    assert b"\r\n" not in raw
    text = raw.decode("utf-8")
    assert 'let tier1_model_version : string = "test-v1"' in text
    assert "let predict_file" in text


def test_ocaml_feature_names_and_notes_hygiene() -> None:
    vh_dir = REPO_ROOT / "dropin-integration" / "eva_plugins" / "verified_heuristics"
    cil_ml = (vh_dir / "cil_features.ml").read_text(encoding="utf-8")
    expected_features = (
        CIL_FUNCTION_FEATURE_NAMES if '"max_loop_stmt_count"' in cil_ml else CIL_FUNCTION_FEATURE_NAMES_V1
    )
    for fname in expected_features:
        assert f'"{fname}"' in cil_ml, f"feature {fname} missing from cil_features.ml"

    for fname in ("cil_features.ml", "heuristic_model.ml", "verified_heuristics.ml", "NOTES.md"):
        p = vh_dir / fname
        assert p.exists(), f"missing {p}"
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF found in {p}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"emoji found in {p}"

    notes = (vh_dir / "NOTES.md").read_text(encoding="utf-8")
    for target in MD_LINK_RE.findall(notes):
        if target.startswith(("http://", "https://", "#")):
            continue
        assert target.startswith(("./", "../")), f"non-explicit relative link '{target}' in NOTES.md"
        resolved = (vh_dir / target.split("#", 1)[0]).resolve()
        assert resolved.exists(), f"broken relative link '{target}' in NOTES.md -> {resolved}"


def test_trained_heuristic_model_gbdt_block_and_hygiene() -> None:
    model_path = REPO_ROOT / "dropin-integration" / "eva_plugins" / "verified_heuristics" / "heuristic_model.ml"
    raw = model_path.read_bytes()
    assert b"\r\n" not in raw, "CRLF found in heuristic_model.ml"
    text = raw.decode("utf-8")
    start = text.find(train_heuristics.BEGIN_MARKER)
    end = text.find(train_heuristics.END_MARKER)
    assert 0 <= start < end, "Missing Tier 1 GBDT markers in heuristic_model.ml"

    block = text[start:end]
    m_ver = re.search(r'let tier1_model_version : string = "([^"]+)"', block)
    assert m_ver is not None, "Missing tier1_model_version in heuristic_model.ml"
    assert m_ver.group(1).startswith("trained-"), f"Expected trained model version, got {m_ver.group(1)!r}"
    assert "bootstrap-v1" not in block

    for ctor in train_heuristics.OCAML_DOMAIN_CONSTRUCTOR.values():
        assert f"head_domain = {ctor};" in block, f"Missing GBDT head for {ctor}"
    assert "Split (" in block, "Trained GBDT block should contain learned decision tree splits"
    for forbidden in ("Obj.magic", "assert false", " == "):
        assert forbidden not in block, f"Forbidden OCaml construct {forbidden!r} in generated GBDT block"


def test_weighted_gbdt_roc_auc_and_threshold_calibration() -> None:
    samples = _synthetic_cross_project_samples()
    cv = train_heuristics.evaluate_cross_project(
        samples,
        n_folds=3,
        seed=42,
        n_estimators=8,
        max_depth=2,
        learning_rate=0.2,
        l2_reg=2.0,
        min_child_weight=1.0,
        pos_weight_cap=10.0,
        calibrate_thresholds=True,
    )
    assert cv["pos_weight_cap"] == 10.0
    assert cv["calibrate_thresholds"] is True
    assert cv["gbdt"]["macro_roc_auc_active_domains"] >= 0.90
    assert cv["linear_baseline"]["macro_roc_auc_active_domains"] >= 0.85
    assert "calibrated_gbdt_thresholds" in cv
    for dom in CANDIDATE_DOMAINS:
        assert 0.0 < cv["calibrated_gbdt_thresholds"][dom] < 1.0


def test_committed_cil_heuristics_dataset_and_eval_report_invariants() -> None:
    ds_path = BENCH_DIR / "reports" / "cil_heuristics_dataset.json"
    eval_path = BENCH_DIR / "reports" / "cil_heuristics_eval_report.json"
    assert ds_path.exists(), f"missing {ds_path}"
    assert eval_path.exists(), f"missing {eval_path}"
    assert b"\r\n" not in ds_path.read_bytes(), "CRLF found in cil_heuristics_dataset.json"
    assert b"\r\n" not in eval_path.read_bytes(), "CRLF found in cil_heuristics_eval_report.json"

    ds = load_training_dataset(ds_path)
    assert ds["schema_version"] == "2.0"
    assert len(ds["feature_names"]) == 32
    assert ds["metadata"]["network_mode"] == "none"
    assert ds["metadata"]["target_count"] >= 19
    assert ds["sample_count"] == len(ds["samples"]) >= 2500
    projects = {s["project_id"] for s in ds["samples"]}
    assert len(projects) >= 19

    ev: dict[str, Any] = json.loads(eval_path.read_text(encoding="utf-8"))
    assert ev["schema_version"] == "2.0"
    assert ev["kind"] == "cil_heuristics_eval_report"
    assert ev["metadata"]["network_mode"] == "none"
    assert ev["metadata"]["target_count"] == 19
    assert ev["metadata"]["config_count"] >= 9
    assert ev["metadata"]["tier1_evaluation_protocol"] == "strictly_out_of_sample_per_project_fold_models"
    assert ev["metadata"]["tier2_gnn_status"] == "ARCHIVE_NO_GO_UPFRONT"
    assert len(ev["per_target"]) == 19

    required_cfgs = {
        "cvalue",
        "eva-precision-1",
        "eva-precision-2",
        "eva-precision-3",
        "full-domains-eva-no-multidim",
        "full-domains-eva",
        "tier0-apply",
        "tier1-apply",
        "tier1-combine",
    }
    assert required_cfgs.issubset(set(ev["config_summaries"].keys()))
    for tid, cfgs in ev["per_target"].items():
        assert required_cfgs.issubset(set(cfgs.keys())), f"Missing required configs for {tid}"
        t1_row = cfgs["tier1-apply"]
        assert t1_row["evaluation_split"] == "strictly_out_of_sample"
        assert t1_row["heuristic"] is not None, f"Missing heuristic timing instrumentation on {tid}"
        assert t1_row["heuristic"]["extract_ms"] >= 0.0
        assert t1_row["heuristic"]["infer_ms"] >= 0.0
        # Symmetric coverage_drop_triage: no config with a coverage drop is left untriaged (null).
        for cfg_name, row in cfgs.items():
            if cfg_name != "cvalue" and row.get("coverage_drop_with_alarm_drop"):
                assert row.get("coverage_drop_triage") is not None, f"Untriaged coverage drop on {tid} {cfg_name}"

    # Cross-project CV sanity (strict zero project leakage and leak-free nested threshold calibration)
    cv = ev["cross_project_cv"]
    assert cv["threshold_calibration_mode"] == "nested_inner_cv_leak_free"
    for fold in cv["folds"]:
        assert set(fold["train_projects"]).isdisjoint(set(fold["test_projects"]))
    assert cv["gbdt"]["macro_roc_auc_active_domains"] > 0.80

    # Exit gates checks (stability/soundness/speedup pass strictly OOS; 80% retention gate preserved honestly)
    eg = ev["exit_gates"]
    t1 = ev["config_summaries"]["tier1-apply"]
    fd = ev["config_summaries"]["full-domains-eva"]
    assert eg["zero_ooms"] is True and t1["oom_count"] == 0
    assert eg["zero_timeouts_tier1_apply"] is True and t1["timeout_count"] == 0
    assert eg["strictly_fewer_timeouts_than_full_domains"] is True
    assert t1["timeout_count"] < fd["timeout_count"]
    assert eg["zero_unexplained_coverage_drop_with_alarm_drop"] is True
    assert t1["unexplained_coverage_drop_count"] == 0
    assert eg["median_wall_faster_than_full_domains"] is True
    assert t1["median_wall_s_on_full_completing"] < fd["median_wall_s_on_full_completing"]
    assert eg["retains_at_least_80pct_alarm_reductions"] is (t1["alarm_reduction_retention_pct_capped"] >= 80.0)
    assert eg["all_gates_passed"] is (
        eg["zero_ooms"]
        and eg["strictly_fewer_timeouts_than_full_domains"]
        and eg["zero_unexplained_coverage_drop_with_alarm_drop"]
        and eg["median_wall_faster_than_full_domains"]
        and eg["retains_at_least_80pct_alarm_reductions"]
    )


def test_schema_v2_32_features_and_v1_v2_dataset_backward_compat(tmp_path: pathlib.Path) -> None:
    assert len(CIL_FUNCTION_FEATURE_NAMES_V1) == 24
    assert len(CIL_FUNCTION_FEATURE_NAMES) == 32
    assert CIL_FUNCTION_FEATURE_NAMES[:24] == CIL_FUNCTION_FEATURE_NAMES_V1
    assert CIL_FUNCTION_FEATURE_NAMES[24:] == (
        "max_loop_stmt_count",
        "max_loop_inner_branches",
        "unbounded_loop_count",
        "branch_count",
        "post_merge_deref_branches",
        "callgraph_depth_from_entry",
        "callgraph_transitive_callees",
        "estimated_cost_score",
    )
    assert PARTITIONING_SLEVEL_BUCKETS == (0, 8, 16, 32)
    assert PARTITIONING_UNROLL_BUCKETS == (0, 8, 16, 32)

    cost = compute_estimated_cost_score(
        {
            "stmt_count": 100.0,
            "max_loop_nesting_depth": 2.0,
            "loop_count": 5.0,
            "cyclomatic_complexity": 10.0,
        }
    )
    assert cost == pytest.approx(100.0 * 2.0 + 50.0 + 20.0)

    cmd = build_feature_dump_command(["frama-c", "a.c"], "/tmp/out.json")
    assert "-verified-heuristic-dump-features" in cmd
    assert "-verified-heuristic-dump-graph" not in cmd

    # Backward-compatible loading of v1.0 (24 features) and v2.0 (32 features).
    v1_path = tmp_path / "ds_v1.json"
    export_training_dataset(
        {
            "schema_version": DATASET_SCHEMA_VERSION_V1,
            "kind": "cil_heuristics_dataset",
            "feature_names": list(CIL_FUNCTION_FEATURE_NAMES_V1),
            "candidate_domains": list(CANDIDATE_DOMAINS),
            "sample_count": 0,
            "samples": [],
        },
        v1_path,
    )
    loaded_v1 = load_training_dataset(v1_path)
    assert loaded_v1["schema_version"] == "1.0"
    assert len(loaded_v1["feature_names"]) == 24

    v2_path = tmp_path / "ds_v2.json"
    export_training_dataset(
        {
            "schema_version": DATASET_SCHEMA_VERSION,
            "kind": "cil_heuristics_dataset",
            "feature_names": list(CIL_FUNCTION_FEATURE_NAMES),
            "candidate_domains": list(CANDIDATE_DOMAINS),
            "sample_count": 0,
            "samples": [],
        },
        v2_path,
    )
    loaded_v2 = load_training_dataset(v2_path)
    assert loaded_v2["schema_version"] == "2.0"
    assert len(loaded_v2["feature_names"]) == 32

    bad_path = tmp_path / "ds_bad.json"
    export_training_dataset(
        {
            "schema_version": "2.0",
            "kind": "cil_heuristics_dataset",
            "feature_names": list(CIL_FUNCTION_FEATURE_NAMES_V1),
            "sample_count": 0,
            "samples": [],
        },
        bad_path,
    )
    with pytest.raises(ValueError, match="v2.0 feature_names"):
        load_training_dataset(bad_path)


def test_joint_partitioning_labeling_and_redundant_unroll_suppression() -> None:
    # 1. Probe config builder suppresses large unroll when gauges/multidim already discharges loops.
    cfgs_with_gauges = build_partitioning_probe_configs(
        ("gauges",),
        fn_features={"branch_count": 4.0, "post_merge_deref_branches": 2.0, "unbounded_loop_count": 0.0},
        loop_alarms_discharged_by_domains=True,
    )
    assert all(a.unroll_bucket == 0 for a in cfgs_with_gauges)
    cfgs_with_md = build_partitioning_probe_configs(
        ("multidim",),
        fn_features={"branch_count": 2.0, "unbounded_loop_count": 1.0},
    )
    assert all(a.slevel_bucket <= 1 for a in cfgs_with_md)

    # 2. select_partitioning_action enforces cost_weight, max_wall_s, and suppresses redundant unroll.
    base = _rec(("cvalue", "gauges"), wall_s=1.0, alarms=10, stmts=100)
    cand_evals = [
        (PartitioningAction(1, 0, 0), _rec(("cvalue", "gauges"), wall_s=1.2, alarms=6, stmts=100)),
        (PartitioningAction(2, 0, 0), _rec(("cvalue", "gauges"), wall_s=1.4, alarms=4, stmts=100)),
        # Redundant unroll=16 with gauges gives zero extra alarm reduction -> must be suppressed.
        (PartitioningAction(2, 2, 0), _rec(("cvalue", "gauges"), wall_s=3.5, alarms=4, stmts=100)),
        # Unroll=32 exceeds wall budget -> must be rejected.
        (PartitioningAction(2, 3, 0), _rec(("cvalue", "gauges"), wall_s=15.0, alarms=2, stmts=100)),
        # Split reduces 1 more alarm cheaply (+0.1s) -> accepted.
        (PartitioningAction(2, 0, 1), _rec(("cvalue", "gauges"), wall_s=1.5, alarms=3, stmts=100)),
    ]
    sel = select_partitioning_action(
        base,
        cand_evals,
        conditioned_on_domains=("gauges",),
        max_wall_s=10.0,
        cost_weight=0.5,
        guard_coverage=True,
    )
    assert sel.slevel_bucket == 2
    assert sel.unroll_bucket == 0
    assert sel.split_enabled == 1
    assert sel.conditioned_on_domains == ("gauges",)
    assert sel.partitioning_alarm_delta == -7
    assert sel.partitioning_wall_delta_s == pytest.approx(0.5)
    assert sel.redundant_unroll_suppressed is True

    # 3. label_function_partitioning suppresses unrolling when gauges already discharged all alarms.
    calls: list[PartitioningAction] = []

    def _eval_zero_left(_fn: str, act: PartitioningAction) -> DomainEvalRecord:
        calls.append(act)
        return _rec(("cvalue", "gauges"), wall_s=1.0 + 0.5 * act.unroll_bucket, alarms=0, stmts=100)

    zero_base = _rec(("cvalue", "gauges"), wall_s=1.0, alarms=0, stmts=100)
    lbl_zero = label_function_partitioning(
        "loop_kernel",
        ("gauges",),
        zero_base,
        _eval_zero_left,
        cost_weight=0.2,
    )
    assert lbl_zero.unroll_bucket == 0
    assert lbl_zero.redundant_unroll_suppressed is True
    assert all(a.unroll_bucket == 0 for a in calls)

    # 4. Formatting helper emits expected Eva flags.
    flags = format_eva_partitioning_flags({"f_b": 16, "f_a": 8}, auto_loop_unroll=16, split_return_auto=True)
    assert flags == ["-eva-slevel-function", "f_a:8,f_b:16", "-eva-auto-loop-unroll", "16", "-eva-split-return", "auto"]


def test_partitioning_coverage_drop_guard_and_oracle_override() -> None:
    base = _rec(("cvalue",), wall_s=2.0, alarms=20, stmts=200)
    act = PartitioningAction(slevel_bucket=1, unroll_bucket=2, split_enabled=0)
    # Coverage drop with alarm drop (200 -> 140 stmts, 20 -> 5 alarms).
    pruned = _rec(("cvalue",), wall_s=1.2, alarms=5, stmts=140)

    ok, reason, ov = should_accept_partitioning_action(base, base, pruned, action=act, guard_coverage=True)
    assert not ok and not ov and reason == "blocked_by_coverage_drop_guard"

    ok, reason, ov = should_accept_partitioning_action(
        base,
        base,
        pruned,
        action=act,
        guard_coverage=True,
        concrete_oracle_fn=lambda: {"ub_free_run": True, "dead_path_confirmed": False},
    )
    assert not ok and not ov and "oracle_unconfirmed" in reason

    ok, reason, ov = should_accept_partitioning_action(
        base,
        base,
        pruned,
        action=act,
        guard_coverage=True,
        concrete_oracle_fn=lambda: {"ub_free_run": True, "dead_path_confirmed": True},
    )
    assert ok and ov and "oracle_verified" in reason

    # Non-zero exit code / crash is always rejected.
    crash = _rec(("cvalue",), exit_code=124, timed_out=True, wall_s=60.0, alarms=0, stmts=None, exc="Timeout")
    ok_c, reason_c, _ = should_accept_partitioning_action(base, base, crash, action=act)
    assert not ok_c and reason_c == "trial_failed_or_timed_out"


def test_per_function_joint_labeling_dataset_v2_and_cfg_wto_passthrough(tmp_path: pathlib.Path) -> None:
    fn_entry = _make_feature_entry(
        "decode_block",
        callers=["main"],
        overrides={
            "bitwise_op_count": 16.0,
            "bitwise_density": 0.4,
            "unbounded_loop_count": 2.0,
            "branch_count": 5.0,
            "post_merge_deref_branches": 2.0,
            "callgraph_depth_from_entry": 1.0,
            "callgraph_transitive_callees": 3.0,
            "estimated_cost_score": 85.0,
        },
    )
    payload = {"functions": [fn_entry]}

    def _eval_dom(assign: dict[str, tuple[str, ...]] | Any) -> DomainEvalRecord:
        alarms = 10 - (3 if "bitwise" in assign.get("decode_block", ()) else 0)
        wall = 1.0 + (0.15 if "bitwise" in assign.get("decode_block", ()) else 0.0)
        return _rec(("cvalue", *assign.get("decode_block", ())), wall_s=wall, alarms=alarms, stmts=100)

    def _eval_joint(
        assign: dict[str, tuple[str, ...]] | Any,
        parts: dict[str, PartitioningAction] | Any,
    ) -> DomainEvalRecord:
        rec = _eval_dom(assign)
        act = parts.get("decode_block", PartitioningAction(0, 0, 0))
        alarms = rec.alarms_total
        wall = rec.wall_s
        if act.slevel_bucket >= 1:
            alarms -= 2
            wall += 0.1 * act.slevel_bucket
        if act.unroll_bucket >= 2:
            alarms -= 3
            wall += 0.2 * act.unroll_bucket
        if act.split_enabled == 1:
            alarms -= 1
            wall += 0.05
        return _rec(rec.domains, wall_s=wall, alarms=max(0, alarms), stmts=100)

    res = label_target_per_function(
        target_id="verker_strscpy",
        project_id="verker_linux",
        feature_payload=payload,
        baseline_alarms_by_func={"decode_block": 10},
        eval_assignment_fn=_eval_dom,
        candidates=("bitwise", "sign"),
        cost_weight=0.5,
        guard_coverage=True,
        eval_partitioning_fn=_eval_joint,
    )
    assert res.selected_assignments["decode_block"] == ("bitwise",)
    assert res.selected_partitioning["decode_block"] == PartitioningAction(1, 2, 1)

    ds = build_training_dataset({"verker_strscpy": payload}, {"verker_strscpy": res})
    assert ds["schema_version"] == "2.0"
    assert len(ds["feature_names"]) == 32
    assert ds["partitioning_slevel_buckets"] == [0, 8, 16, 32]
    assert ds["partitioning_unroll_buckets"] == [0, 8, 16, 32]
    sample = ds["samples"][0]
    assert sample["project_id"] == "verker_linux"
    assert len(sample["feature_vector"]) == 32
    assert sample["partitioning_labels"] == {
        "slevel_bucket": 1,
        "unroll_bucket": 2,
        "split_enabled": 1,
        "conditioned_on_domains": ["bitwise"],
        "partitioning_alarm_delta": -6,
        "partitioning_wall_delta_s": 0.55,
    }
    assert "cfg_wto_graph" not in sample

    out_path = export_training_dataset(ds, tmp_path / "ds_joint_v2.json")
    assert b"\r\n" not in out_path.read_bytes()
    reloaded = load_training_dataset(out_path)
    assert reloaded["sample_count"] == 1
    assert reloaded["samples"][0]["partitioning_labels"]["unroll_bucket"] == 2


def test_verker_and_sparse_label_expansion_manifests_and_project_isolation() -> None:
    corpus_manifest = json.loads((BENCH_DIR / "corpus_manifest.json").read_text(encoding="utf-8"))
    verker_manifest_path = BENCH_DIR / "verker_manifest.json"
    verker_sparse = build_verker_sparse_label_manifest(verker_manifest_path)
    assert verker_sparse["project_id"] == VERKER_PROJECT_ID == "verker_linux"
    v_ids = {t["verker_function_id"] for t in verker_sparse["targets"]}
    assert {"strscpy", "memchr_inv", "ctype", "hex2bin", "kstrtobool"}.issubset(v_ids)
    assert all(t["project_id"] == "verker_linux" for t in verker_sparse["targets"])

    expansion = build_sparse_label_expansion_manifest(REPO_ROOT)
    exp_projs = set(expansion["project_ids"])
    assert EXPANSION_PROJECT_IDS == exp_projs
    assert CORPUS_MANIFEST_PROJECT_IDS.isdisjoint(exp_projs)
    assert canonical_project_id("verker_strscpy", family="verker") == "verker_linux"

    # Confirm all repo-local probe source files exist on disk, and verify migrated
    # crypto case-study sources against the sibling Frama-C-case-studies repo when present.
    case_studies_root = REPO_ROOT.parent / "Frama-C-case-studies"
    for tgt in expansion["targets"]:
        if tgt["family"] == "verker":
            continue
        if tgt["family"] == "crypto_case_study":
            assert tgt["source_repo"] == "Harvester57/Frama-C-case-studies"
            if case_studies_root.is_dir():
                for rel_src in tgt["sources_files"]:
                    assert (case_studies_root / rel_src).is_file(), f"missing case-study source {rel_src}"
            continue
        for rel_src in tgt["sources_files"]:
            assert (REPO_ROOT / rel_src).is_file(), f"missing sparse-label source {rel_src}"

    # Strict cross-project isolation against all 19 corpus_manifest.json targets.
    audit = validate_project_isolation(corpus_manifest["targets"], expansion["targets"], strict=True)
    assert audit["isolated"] is True
    assert audit["corpus_project_count"] == 19
    assert audit["expansion_project_count"] == len(EXPANSION_PROJECT_IDS)
    assert audit["overlap"] == []
    assert audit["verker_grouped_single_project"] is True

    # Confirm leakage raises ValueError when strict=True.
    with pytest.raises(ValueError, match="Cross-project CV leakage"):
        validate_project_isolation(
            corpus_manifest["targets"],
            [{"id": "oscs_2048", "project_id": "oscs_2048", "family": "oscs"}],
            strict=True,
        )

    # Confirm 5-fold cross-project CV keeps all VerKer targets together and never leaks projects.
    combined_samples: list[dict[str, Any]] = []
    for pid in sorted(CORPUS_MANIFEST_PROJECT_IDS):
        combined_samples.append(
            {
                "target_id": pid,
                "project_id": pid,
                "function_name": f"{pid}_fn",
                "feature_vector": [0.0] * len(CIL_FUNCTION_FEATURE_NAMES),
                "labels": {d: 0 for d in CANDIDATE_DOMAINS},
            }
        )
    for tgt in expansion["targets"]:
        combined_samples.append(
            {
                "target_id": tgt["id"],
                "project_id": tgt["project_id"],
                "function_name": f"{tgt['id']}_fn",
                "feature_vector": [0.0] * len(CIL_FUNCTION_FEATURE_NAMES),
                "labels": {d: 0 for d in CANDIDATE_DOMAINS},
            }
        )
    folds = train_heuristics.cross_project_kfold_splits(combined_samples, n_folds=5, seed=42)
    verker_test_fold_count = 0
    for tr, te in folds:
        tr_p = {s["project_id"] for s in tr}
        te_p = {s["project_id"] for s in te}
        assert tr_p.isdisjoint(te_p)
        if "verker_linux" in te_p:
            verker_test_fold_count += 1
            assert "verker_linux" not in tr_p
    assert verker_test_fold_count == 1


def test_taint_annotation_aware_labeling_never_fabricates_rte_labels() -> None:
    rte_src = "int f(int x) { return x + 1; }\n"
    taint_src = "/*@ taint secret; */\n/*@ check ctrl_target: !\\tainted(out); */\n"
    assert not has_taint_annotations(rte_src)
    assert has_taint_annotations(taint_src)

    base_rep = parse_taint_report_statuses("[    -    ] Check 'ctrl_target'\n")
    taint_rep = parse_taint_report_statuses("[  Valid  ] Check 'ctrl_target'\n")
    assert base_rep == {"valid": 0, "unknown": 1, "invalid": 0, "total": 1}
    assert taint_rep == {"valid": 1, "unknown": 0, "invalid": 0, "total": 1}

    # RTE-only target must NEVER receive a positive taint label.
    ok_rte, reason_rte = should_accept_taint_activation(
        base_rep, taint_rep, has_taint_annot=False, trial_succeeded=True, trial_wall_s=0.5
    )
    assert not ok_rte and reason_rte == "no_taint_annotations_rte_only"

    # Taint-annotated probe receives taint=1 only when taint assertions improve.
    ok_t, reason_t = should_accept_taint_activation(
        base_rep, taint_rep, has_taint_annot=True, trial_succeeded=True, trial_wall_s=0.5, max_wall_s=10.0
    )
    assert ok_t and reason_t == "accepted_taint_assertion_precision_gain"

    ok_none, reason_none = should_accept_taint_activation(
        base_rep, base_rep, has_taint_annot=True, trial_succeeded=True, trial_wall_s=0.5
    )
    assert not ok_none and reason_none == "no_taint_assertion_gain"


def test_probe_script_lf_and_sparse_partitioning_modes() -> None:
    probe_sh = BENCH_DIR / "run_domain_heuristics_probe.sh"
    raw = probe_sh.read_bytes()
    assert b"\r\n" not in raw, "CRLF found in run_domain_heuristics_probe.sh"
    text = raw.decode("utf-8")
    assert not EMOJI_RE.search(text), "emoji found in run_domain_heuristics_probe.sh"
    for mode_name in ("verker-sparse", "repo-sparse", "partitioning-probe"):
        assert mode_name in text, f"missing probe mode {mode_name} in run_domain_heuristics_probe.sh"
