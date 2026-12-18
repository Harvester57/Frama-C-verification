"""Unit tests for Phase 2 cross-project Tier 1 GBDT + joint partitioning trainer
and Tier 2 compact CFG+WTO message-passing GNN ablation."""

from __future__ import annotations

import ast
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

import ablate_tier2_gnn  # noqa: E402
import train_heuristics  # noqa: E402
from domain_heuristics import CANDIDATE_DOMAINS  # noqa: E402

EMOJI_RE = re.compile("[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\u2600-\u27bf\ufe0f]+")

EXPECTED_V2_TAIL: tuple[str, ...] = (
    "max_loop_stmt_count",
    "max_loop_inner_branches",
    "unbounded_loop_count",
    "branch_count",
    "post_merge_deref_branches",
    "callgraph_depth_from_entry",
    "callgraph_transitive_callees",
    "estimated_cost_score",
)


def _make_v2_sample(
    *,
    project_id: str,
    target_id: str,
    fn_name: str,
    overrides: dict[str, float] | None = None,
    labels: dict[str, int] | None = None,
    partitioning_labels: dict[str, Any] | None = None,
    cfg_wto_graph: dict[str, Any] | None = None,
    include_v2_features: bool = True,
    timeout_prone: bool = False,
) -> dict[str, Any]:
    feats = {k: 0.0 for k in train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V2}
    feats["stmt_count"] = 25.0
    feats["cyclomatic_complexity"] = 4.0
    feats["loop_count"] = 1.0
    feats["max_loop_nesting_depth"] = 1.0
    if overrides:
        feats.update(overrides)
    if "estimated_cost_score" not in (overrides or {}):
        feats["estimated_cost_score"] = train_heuristics.compute_estimated_cost_score(
            feats["stmt_count"],
            feats["max_loop_nesting_depth"],
            feats["loop_count"],
            feats["cyclomatic_complexity"],
        )

    names = (
        train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V2
        if include_v2_features
        else train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V1
    )
    sample_feats = {k: feats[k] for k in names}
    lbl_map = {d: 0 for d in CANDIDATE_DOMAINS}
    if labels:
        lbl_map.update(labels)

    sample: dict[str, Any] = {
        "target_id": target_id,
        "project_id": project_id,
        "function_name": fn_name,
        "features": sample_feats,
        "feature_vector": [sample_feats[k] for k in names],
        "labels": lbl_map,
        "loops": [],
        "branches": [],
    }
    if timeout_prone:
        sample["timeout_prone"] = True
    if partitioning_labels is not None:
        sample["partitioning_labels"] = dict(partitioning_labels)
    if cfg_wto_graph is not None:
        sample["cfg_wto_graph"] = cfg_wto_graph
    return sample


def _synthetic_cfg_graph(has_loop: bool, has_branch: bool, derefs: int) -> dict[str, Any]:
    nodes: list[dict[str, Any]] = [{"sid": 1, "kind": "Block", "wto_depth": 0, "derefs": 0}]
    edges: list[list[int]] = []
    wto_heads: list[int] = []
    prev = 1
    nxt = 2
    if has_loop:
        head = nxt
        body = nxt + 1
        nxt += 2
        nodes.append({"sid": head, "kind": "Loop", "wto_depth": 1, "derefs": 0})
        nodes.append({"sid": body, "kind": "Instr", "wto_depth": 1, "derefs": derefs})
        edges.extend([[prev, head], [head, body], [body, head]])
        wto_heads.append(head)
        prev = head
    if has_branch:
        br = nxt
        merge = nxt + 1
        nxt += 2
        nodes.append({"sid": br, "kind": "If", "wto_depth": 0, "derefs": 0})
        nodes.append({"sid": merge, "kind": "Instr", "wto_depth": 0, "derefs": max(2, derefs)})
        edges.extend([[prev, br], [br, merge]])
        prev = merge
    nodes.append({"sid": nxt, "kind": "Return", "wto_depth": 0, "derefs": 0})
    edges.append([prev, nxt])
    return {"nodes": nodes, "edges": edges, "wto_heads": wto_heads}


def _build_rich_v2_dataset(*, n_projects: int = 6, with_graphs: bool = True) -> list[dict[str, Any]]:
    samples: list[dict[str, Any]] = []
    for p_idx in range(n_projects):
        proj = f"proj_{p_idx}"
        for f_idx in range(8):
            is_bit = f_idx in (0, 1)
            is_md = f_idx in (2, 3)
            is_unbounded_part = f_idx in (4, 5)
            is_split_fn = f_idx in (5, 6)
            is_high_cost_neg = f_idx == 7

            overrides: dict[str, float] = {
                "stmt_count": float(30 + 6 * f_idx + p_idx),
                "cyclomatic_complexity": float(3 + f_idx),
                "loop_count": 0.0,
                "max_loop_nesting_depth": 0.0,
                "callgraph_depth_from_entry": 1.0,
                "callgraph_transitive_callees": 2.0,
            }
            labels: dict[str, int] = {}
            slevel_b = 0
            unroll_b = 0
            split_en = 0

            if is_bit:
                overrides.update({"bitwise_op_count": 20.0, "bitwise_density": 0.45})
                labels["bitwise"] = 1
            if is_md:
                overrides.update(
                    {
                        "array_subscripts_multid": 4.0,
                        "const_bounded_loops": 2.0,
                        "affine_iv_candidates": 2.0,
                        "loop_count": 2.0,
                        "max_loop_nesting_depth": 2.0,
                        "max_loop_stmt_count": 18.0,
                    }
                )
                labels["multidim"] = 1
                labels["gauges"] = 1
                # Joint coupling: when multidim/gauges is active, no large unroll needed.
                unroll_b = 0
                slevel_b = 1
            if is_unbounded_part:
                overrides.update(
                    {
                        "loop_count": 3.0,
                        "max_loop_nesting_depth": 1.0,
                        "unbounded_loop_count": 3.0,
                        "max_loop_stmt_count": 22.0,
                        "branch_count": 5.0,
                    }
                )
                slevel_b = 2
                unroll_b = 2
            if is_split_fn:
                overrides.update(
                    {
                        "branch_count": 6.0,
                        "post_merge_deref_branches": 3.0,
                        "ptr_deref_count": 10.0,
                        "ptr_density": 0.28,
                    }
                )
                split_en = 1
                if not is_unbounded_part:
                    slevel_b = 1
            if is_high_cost_neg:
                overrides.update(
                    {
                        "stmt_count": 1150.0,
                        "cyclomatic_complexity": 210.0,
                        "loop_count": 48.0,
                        "max_loop_nesting_depth": 6.0,
                        "callgraph_fan_out": 85.0,
                        "callgraph_transitive_callees": 120.0,
                    }
                )

            part_labels = {
                "slevel_bucket": slevel_b,
                "unroll_bucket": unroll_b,
                "split_enabled": split_en,
                "conditioned_on_domains": sorted(k for k, v in labels.items() if v > 0),
                "partitioning_alarm_delta": -5 if (slevel_b > 0 or unroll_b > 0 or split_en > 0) else 0,
                "partitioning_wall_delta_s": 0.3 if (slevel_b > 0 or unroll_b > 0) else 0.0,
            }
            graph = (
                _synthetic_cfg_graph(
                    has_loop=overrides["loop_count"] > 0.0,
                    has_branch=overrides.get("branch_count", 0.0) > 0.0,
                    derefs=int(overrides.get("ptr_deref_count", 0.0)),
                )
                if with_graphs
                else None
            )
            samples.append(
                _make_v2_sample(
                    project_id=proj,
                    target_id=f"{proj}_file_{f_idx // 4}",
                    fn_name=f"fn_{p_idx}_{f_idx}",
                    overrides=overrides,
                    labels=labels,
                    partitioning_labels=part_labels,
                    cfg_wto_graph=graph,
                    timeout_prone=is_high_cost_neg,
                )
            )
    return samples


def test_v1_and_v2_feature_schema_loading_and_vectors(tmp_path: pathlib.Path) -> None:
    assert len(train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V1) == 24
    assert len(train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V2) == 32
    assert train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V2[24:] == EXPECTED_V2_TAIL
    assert train_heuristics.PARTITIONING_BUCKET_VALUES == (0, 8, 16, 32)
    assert train_heuristics.JOINT_FEATURE_DIM == 40

    s_v1 = _make_v2_sample(
        project_id="p1",
        target_id="t1",
        fn_name="f_v1",
        overrides={"stmt_count": 40.0, "cyclomatic_complexity": 5.0, "loop_count": 2.0, "max_loop_nesting_depth": 2.0},
        include_v2_features=False,
    )
    s_v1["loops"] = [
        {"stmt_count": 14, "inner_branch_count": 3, "is_natural": True, "static_bound_detectable": False},
        {"stmt_count": 6, "inner_branch_count": 1, "is_natural": True, "static_bound_detectable": True},
    ]
    s_v1["branches"] = [{"post_merge_derefs": 3}, {"post_merge_derefs": 1}]
    vec32 = train_heuristics._sample_feature_vector(s_v1, feature_dim=32)
    assert len(vec32) == 32
    assert vec32[24] == pytest.approx(14.0)
    assert vec32[25] == pytest.approx(3.0)
    assert vec32[26] == pytest.approx(1.0)
    assert vec32[27] == pytest.approx(2.0)
    assert vec32[28] == pytest.approx(1.0)
    assert vec32[31] == pytest.approx(40.0 * (1.0 + 0.5 * 2.0) + 10.0 * 2.0 + 2.0 * 5.0)

    # Roundtrip load_dataset for both v1 and v2 JSON files
    for ver, fnames, sample in (
        ("1.0", train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V1, s_v1),
        (
            "2.0",
            train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V2,
            _make_v2_sample(project_id="p2", target_id="t2", fn_name="f_v2", include_v2_features=True),
        ),
    ):
        ds_file = tmp_path / f"ds_{ver}.json"
        payload = {
            "schema_version": ver,
            "kind": "cil_heuristics_dataset",
            "feature_names": list(fnames),
            "candidate_domains": list(CANDIDATE_DOMAINS),
            "sample_count": 1,
            "samples": [sample],
        }
        ds_file.write_bytes((json.dumps(payload) + "\n").encode("utf-8"))
        loaded = train_heuristics.load_dataset(ds_file)
        assert train_heuristics.detect_dataset_feature_schema(loaded) == ver

    bad_file = tmp_path / "ds_bad.json"
    bad_file.write_bytes(
        json.dumps({"kind": "cil_heuristics_dataset", "feature_names": ["stmt_count"], "samples": []}).encode("utf-8")
    )
    with pytest.raises(ValueError):
        train_heuristics.load_dataset(bad_file)


def test_strict_5fold_cross_project_cv_zero_leakage_and_target_fallback() -> None:
    # Mix multi-file projects and v1 samples that only provide "target" (no project_id).
    samples: list[dict[str, Any]] = []
    for p_idx in range(5):
        for file_idx in range(3):
            s = _make_v2_sample(
                project_id="",
                target_id="",
                fn_name=f"fn_{p_idx}_{file_idx}",
                include_v2_features=False,
            )
            del s["project_id"]
            del s["target_id"]
            s["target"] = f"legacy_proj_{p_idx}"
            samples.append(s)

    folds = train_heuristics.cross_project_kfold_splits(samples, n_folds=5, seed=42)
    idx_folds = train_heuristics.cross_project_kfold_index_splits(samples, n_folds=5, seed=42)
    assert len(folds) == 5
    assert len(idx_folds) == 5

    seen_test_projects: set[str] = set()
    for (tr, te), (tr_i, te_i) in zip(folds, idx_folds, strict=True):
        tr_p = {train_heuristics._sample_project_key(s) for s in tr}
        te_p = {train_heuristics._sample_project_key(s) for s in te}
        assert tr_p and te_p
        assert tr_p.isdisjoint(te_p)
        assert [s["function_name"] for s in te] == [samples[i]["function_name"] for i in te_i]
        assert [s["function_name"] for s in tr] == [samples[i]["function_name"] for i in tr_i]
        seen_test_projects.update(te_p)

    assert seen_test_projects == {f"legacy_proj_{i}" for i in range(5)}


def test_cost_penalized_threshold_calibration_blocks_high_cost_fp_blowups() -> None:
    for dom, beta in train_heuristics.DEFAULT_DOMAIN_FBETA.items():
        assert beta <= 0.7, f"Expected precision-weighted beta <= 0.7 for {dom}, got {beta}"

    small_fn = _make_v2_sample(
        project_id="p_ok",
        target_id="t_ok",
        fn_name="small_kernel",
        overrides={"stmt_count": 30.0, "cyclomatic_complexity": 4.0, "loop_count": 1.0},
    )
    tinfl_like = _make_v2_sample(
        project_id="oscs_miniz",
        target_id="oscs_miniz",
        fn_name="tinfl_decompress",
        overrides={
            "stmt_count": 1127.0,
            "cyclomatic_complexity": 229.0,
            "loop_count": 54.0,
            "max_loop_nesting_depth": 8.0,
        },
        timeout_prone=True,
    )
    microstrain_main = _make_v2_sample(
        project_id="oscs_microstrain",
        target_id="oscs_microstrain",
        fn_name="main",
        overrides={
            "stmt_count": 1788.0,
            "cyclomatic_complexity": 285.0,
            "loop_count": 156.0,
            "callgraph_fan_out": 591.0,
        },
        timeout_prone=True,
    )

    assert not train_heuristics.is_high_cost_sample(small_fn)
    assert train_heuristics.is_high_cost_sample(tinfl_like)
    assert train_heuristics.is_high_cost_sample(microstrain_main)

    c_small = train_heuristics.compute_sample_fp_cost(small_fn, "gauges")
    c_tinfl = train_heuristics.compute_sample_fp_cost(tinfl_like, "gauges")
    c_micro = train_heuristics.compute_sample_fp_cost(microstrain_main, "gauges")
    assert c_tinfl > 10.0 * c_small
    assert c_micro > 10.0 * c_small

    # Scenario: 4 true positives have probs [0.85, 0.80, 0.75, 0.30],
    # 2 high-cost negatives sit at 0.35 and 0.32, and 200 small negatives sit at 0.05.
    # Unweighted recall-heavy calibration would drop below 0.30; cost-penalized
    # calibration must stay >= 0.70 and avoid both high-cost FPs.
    y_true = [1, 1, 1, 1, 0, 0] + [0] * 200
    y_prob = [0.85, 0.80, 0.75, 0.30, 0.35, 0.32] + [0.05] * 200
    fp_costs = [c_small] * 4 + [c_tinfl, c_micro] + [c_small] * 200

    thresh = train_heuristics.calibrate_probability_threshold(
        y_true,
        y_prob,
        beta=0.55,
        max_fpr=0.02,
        fp_costs=fp_costs,
        tp_gain=4.0,
        fp_penalty=1.0,
        min_threshold=0.20,
    )
    assert thresh >= 0.70
    preds = [1 if p >= thresh else 0 for p in y_prob]
    assert preds[4] == 0 and preds[5] == 0
    assert train_heuristics.compute_cost_penalized_utility(y_true, preds, fp_costs) > 0.0


def test_joint_40_feature_partitioning_heads_and_untrained_stubs() -> None:
    samples = _build_rich_v2_dataset(n_projects=6, with_graphs=False)

    # Verify exact 40-element joint conditioning vector ordering
    vec32 = train_heuristics._sample_feature_vector(samples[0], feature_dim=32)
    joint40 = train_heuristics.build_joint_feature_vector(
        vec32,
        {"sign": 1, "gauges": 1, "multidim": 1},
    )
    assert len(joint40) == 40
    # Indices 32..39: sign(32), equality(33), symbolic-locs(34), taint(35),
    # octagon(36), gauges(37), bitwise(38), multidim(39).
    assert joint40[32:] == [1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 1.0]

    # Out-of-fold domain bits have exact length and binary entries
    oof_bits = train_heuristics.compute_oof_domain_predictions(samples, n_folds=3, seed=42, n_estimators=6, max_depth=2)
    assert len(oof_bits) == len(samples)
    assert all(set(b.keys()) == set(CANDIDATE_DOMAINS) for b in oof_bits)

    # Train joint partitioning heads on rich dataset
    part_model = train_heuristics.train_joint_partitioning_heads(
        samples,
        oof_domain_bits=oof_bits,
        n_estimators=8,
        max_depth=3,
        min_positives=2,
    )
    assert part_model.slevel_head.is_trained
    assert part_model.unroll_head.is_trained
    assert part_model.split_head.is_trained
    assert len(part_model.slevel_head.heads) == 4
    assert len(part_model.unroll_head.heads) == 4

    # Cross-project CV logs domain cost metrics and partitioning metrics
    cv = train_heuristics.evaluate_cross_project(
        samples,
        n_folds=3,
        seed=42,
        n_estimators=8,
        max_depth=3,
        calibrate_thresholds=True,
    )
    assert cv["schema_version"] == "2.0"
    assert cv["high_cost_sample_count"] == 6
    assert cv["gbdt"]["total_high_cost_fp"] == 0
    assert cv["partitioning"]["labeled_sample_count"] == len(samples)
    assert cv["partitioning"]["slevel"]["accuracy"] >= 0.80
    assert cv["partitioning"]["unroll"]["accuracy"] >= 0.80
    assert cv["partitioning"]["split"]["f1"] >= 0.80

    # Insufficient positive samples -> clean untrained stubs
    sparse_samples = [
        _make_v2_sample(
            project_id=f"sp_{i}",
            target_id=f"sp_{i}",
            fn_name=f"f_{i}",
            partitioning_labels={"slevel_bucket": 0, "unroll_bucket": 0, "split_enabled": 0},
        )
        for i in range(4)
    ]
    untrained = train_heuristics.train_joint_partitioning_heads(sparse_samples, min_positives=2)
    assert not untrained.slevel_head.is_trained
    assert not untrained.unroll_head.is_trained
    assert not untrained.split_head.is_trained
    assert untrained.slevel_head.predict_bucket_value(joint40) is None
    assert untrained.unroll_head.predict_bucket_value(joint40) is None
    assert untrained.split_head.predict(joint40) == 0


def test_ocaml_codegen_contract_markers_splicing_and_hygiene(tmp_path: pathlib.Path) -> None:
    samples = _build_rich_v2_dataset(n_projects=5, with_graphs=False)
    heads = train_heuristics.train_gbdt_ensemble(samples, n_estimators=6, max_depth=2)
    part_trained = train_heuristics.train_joint_partitioning_heads(samples, n_folds=5, n_estimators=6, max_depth=2)

    ocaml_trained_a = train_heuristics.emit_ocaml_gbdt_section(
        heads,
        model_version="trained-v2-test",
        slevel_head=part_trained.slevel_head,
        unroll_head=part_trained.unroll_head,
        split_head=part_trained.split_head,
    )
    ocaml_trained_b = train_heuristics.emit_ocaml_gbdt_section(
        heads,
        model_version="trained-v2-test",
        slevel_head=part_trained.slevel_head,
        unroll_head=part_trained.unroll_head,
        split_head=part_trained.split_head,
    )
    assert ocaml_trained_a == ocaml_trained_b
    assert "\r\n" not in ocaml_trained_a
    assert ocaml_trained_a.startswith(train_heuristics.BEGIN_MARKER)
    assert ocaml_trained_a.strip().endswith(train_heuristics.END_MARKER)

    for required in (
        'let tier1_model_version : string = "trained-v2-test"',
        "let tier1_gbdt_heads : gbdt_head array =",
        "let tier1_slevel_head : part_bucket_head =",
        "let tier1_unroll_head : part_bucket_head =",
        "let tier1_split_head : binary_gbdt_head =",
        "pb_classes = [| 0; 8; 16; 32 |];",
        "bh_base_score =",
        "bh_learning_rate =",
        "bh_threshold =",
        "bh_trees =",
    ):
        assert required in ocaml_trained_a, f"Missing expected OCaml contract token {required!r}"

    # Verify priority_order for the 8 domain heads
    positions = [
        ocaml_trained_a.index(f"head_domain = {train_heuristics.OCAML_DOMAIN_CONSTRUCTOR[d]};")
        for d in train_heuristics.OCAML_PRIORITY_ORDER
    ]
    assert positions == sorted(positions)

    # Zero forbidden OCaml constructs
    for forbidden in ("Obj.magic", "assert false", " == ", "ref "):
        assert forbidden not in ocaml_trained_a

    # Untrained stub emission produces clean empty arrays [||]
    ocaml_stub = train_heuristics.emit_ocaml_gbdt_section(heads, model_version="stub-v2")
    assert "pb_heads = [||];" in ocaml_stub
    assert "bh_trees = [||];" in ocaml_stub

    # Splice cleanly into a copy of heuristic_model.ml preserving surrounding lines
    src_model = REPO_ROOT / "dropin-integration" / "eva_plugins" / "verified_heuristics" / "heuristic_model.ml"
    dst_model = tmp_path / "heuristic_model.ml"
    dst_model.write_bytes(src_model.read_bytes())
    train_heuristics.splice_ocaml_model(dst_model, ocaml_trained_a)
    raw = dst_model.read_bytes()
    assert b"\r\n" not in raw
    spliced = raw.decode("utf-8")
    assert 'let tier1_model_version : string = "trained-v2-test"' in spliced
    assert "let tier1_slevel_head : part_bucket_head =" in spliced
    assert "let predict_file" in spliced


def test_train_heuristics_cli_end_to_end(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    samples = _build_rich_v2_dataset(n_projects=5, with_graphs=False)
    ds_path = tmp_path / "dataset_v2.json"
    ds_payload = {
        "schema_version": "2.0",
        "kind": "cil_heuristics_dataset",
        "feature_names": list(train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V2),
        "candidate_domains": list(CANDIDATE_DOMAINS),
        "sample_count": len(samples),
        "samples": samples,
    }
    ds_path.write_bytes((json.dumps(ds_payload) + "\n").encode("utf-8"))

    report_path = tmp_path / "cv_report.json"
    ocaml_path = tmp_path / "model_block.ml"
    rc = train_heuristics.main(
        [
            "--dataset",
            str(ds_path),
            "--report-out",
            str(report_path),
            "--emit-ocaml",
            str(ocaml_path),
            "--n-estimators",
            "6",
            "--max-depth",
            "2",
            "--folds",
            "5",
            "--calibrate-thresholds",
        ]
    )
    assert rc == 0
    stdout_summary = json.loads(capsys.readouterr().out)
    assert stdout_summary["feature_schema_version"] == "2.0"
    assert stdout_summary["partitioning_trained"] == {"slevel": True, "unroll": True, "split": True}

    report = json.loads(report_path.read_text(encoding="utf-8"))
    assert report["n_folds"] == 5
    assert "partitioning" in report
    assert "let tier1_slevel_head : part_bucket_head =" in ocaml_path.read_text(encoding="utf-8")


def test_tier2_gnn_graph_parsing_truncation_and_fallback() -> None:
    # Native graph with > max_nodes preserves WTO heads
    big_nodes = [
        {"sid": i, "kind": "Loop" if i in (20, 21) else "Instr", "wto_depth": 2 if i in (20, 21) else 0, "derefs": 1}
        for i in range(30)
    ]
    big_edges = [[i, i + 1] for i in range(29)] + [[21, 20]]
    sample_native = _make_v2_sample(
        project_id="p_g",
        target_id="t_g",
        fn_name="big_fn",
        cfg_wto_graph={"nodes": big_nodes, "edges": big_edges, "wto_heads": [20, 21]},
    )
    parsed = ablate_tier2_gnn.parse_cfg_wto_graph(sample_native, max_nodes=10)
    assert parsed.is_native is True
    assert parsed.n_nodes == 10
    assert len(parsed.wto_head_indices) == 2

    # Fallback synthetic graph is deterministic and explicitly flagged is_native=False
    sample_no_graph = _make_v2_sample(
        project_id="p_fb",
        target_id="t_fb",
        fn_name="fb_fn",
        overrides={"loop_count": 2.0, "max_loop_nesting_depth": 2.0, "branch_count": 3.0, "ptr_deref_count": 6.0},
        cfg_wto_graph=None,
    )
    fb_a = ablate_tier2_gnn.parse_cfg_wto_graph(sample_no_graph)
    fb_b = ablate_tier2_gnn.parse_cfg_wto_graph(sample_no_graph)
    assert fb_a == fb_b
    assert fb_a.is_native is False
    assert fb_a.n_nodes >= 4
    assert len(fb_a.wto_head_indices) == 2


def test_tier2_gnn_ablation_end_to_end_and_gate3_verdict(
    tmp_path: pathlib.Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    samples = _build_rich_v2_dataset(n_projects=5, with_graphs=True)
    rep_a = ablate_tier2_gnn.run_tier2_ablation(
        samples,
        n_folds=5,
        seed=42,
        hidden_dim=8,
        epochs=6,
        n_estimators=6,
        max_depth=2,
    )
    rep_b = ablate_tier2_gnn.run_tier2_ablation(
        samples,
        n_folds=5,
        seed=42,
        hidden_dim=8,
        epochs=6,
        n_estimators=6,
        max_depth=2,
    )
    assert rep_a["metadata"]["uses_synthetic_fallback_graphs"] is False
    assert rep_a["metadata"]["native_graph_sample_count"] == len(samples)
    assert rep_a["metadata"]["n_folds"] == 5
    # Determinism of predictions & verdict (exclude wall-clock python perf_counter timings)
    assert rep_a["tier1_gbdt"] == rep_b["tier1_gbdt"]
    assert rep_a["tier2_gnn"] == rep_b["tier2_gnn"]
    assert rep_a["gate3_decision"]["verdict"] == rep_b["gate3_decision"]["verdict"]

    # Zero project leakage and exact fold alignment with train_heuristics
    expected_folds = train_heuristics.cross_project_kfold_splits(samples, n_folds=5, seed=42)
    for fold_rep, (exp_tr, exp_te) in zip(rep_a["folds"], expected_folds, strict=True):
        assert set(fold_rep["train_projects"]).isdisjoint(set(fold_rep["test_projects"]))
        assert fold_rep["test_projects"] == sorted({s["project_id"] for s in exp_te})
        assert fold_rep["train_projects"] == sorted({s["project_id"] for s in exp_tr})

    # Gate 3 automated verdict unit checks across all decision branches
    base_m = {
        "total_cost_penalized_utility": 20.0,
        "macro_cost_weighted_fbeta_active_domains": 0.60,
        "macro_f1_active_domains": 0.65,
    }
    better_m = {
        "total_cost_penalized_utility": 30.0,
        "macro_cost_weighted_fbeta_active_domains": 0.70,
        "macro_f1_active_domains": 0.72,
    }
    worse_m = {
        "total_cost_penalized_utility": 15.0,
        "macro_cost_weighted_fbeta_active_domains": 0.55,
        "macro_f1_active_domains": 0.60,
    }

    # All gates satisfied -> PROMOTE
    v_promote = ablate_tier2_gnn.evaluate_gate3_verdict(
        tier1_metrics=base_m,
        tier2_metrics=better_m,
        tier1_est_e2e_ms_per_file=20.0,
        tier2_est_e2e_ms_per_file=15.0,
        uses_synthetic_fallback_graphs=False,
    )
    assert v_promote["verdict"] == "PROMOTE"

    # Synthetic fallback graphs -> ARCHIVE_NO_GO even if utility and wall time are better
    v_fallback = ablate_tier2_gnn.evaluate_gate3_verdict(
        tier1_metrics=base_m,
        tier2_metrics=better_m,
        tier1_est_e2e_ms_per_file=20.0,
        tier2_est_e2e_ms_per_file=15.0,
        uses_synthetic_fallback_graphs=True,
    )
    assert v_fallback["verdict"] == "ARCHIVE_NO_GO"

    # Slower end-to-end wall time -> ARCHIVE_NO_GO
    v_slow = ablate_tier2_gnn.evaluate_gate3_verdict(
        tier1_metrics=base_m,
        tier2_metrics=better_m,
        tier1_est_e2e_ms_per_file=10.0,
        tier2_est_e2e_ms_per_file=18.0,
        uses_synthetic_fallback_graphs=False,
    )
    assert v_slow["verdict"] == "ARCHIVE_NO_GO"

    # Worse utility -> ARCHIVE_NO_GO
    v_worse = ablate_tier2_gnn.evaluate_gate3_verdict(
        tier1_metrics=base_m,
        tier2_metrics=worse_m,
        tier1_est_e2e_ms_per_file=20.0,
        tier2_est_e2e_ms_per_file=10.0,
        uses_synthetic_fallback_graphs=False,
    )
    assert v_worse["verdict"] == "ARCHIVE_NO_GO"

    # CLI execution writing LF JSON report
    ds_path = tmp_path / "gnn_ds.json"
    ds_path.write_bytes(
        json.dumps(
            {
                "schema_version": "2.0",
                "kind": "cil_heuristics_dataset",
                "feature_names": list(train_heuristics.CIL_FUNCTION_FEATURE_NAMES_V2),
                "candidate_domains": list(CANDIDATE_DOMAINS),
                "sample_count": len(samples),
                "samples": samples,
            }
        ).encode("utf-8")
    )
    out_report = tmp_path / "ablation.json"
    rc = ablate_tier2_gnn.main(
        [
            "--dataset",
            str(ds_path),
            "--out",
            str(out_report),
            "--folds",
            "5",
            "--hidden-dim",
            "6",
            "--epochs",
            "4",
            "--n-estimators",
            "6",
            "--max-depth",
            "2",
        ]
    )
    assert rc == 0
    assert b"\r\n" not in out_report.read_bytes()
    out_summary = json.loads(capsys.readouterr().out)
    assert out_summary["verdict"] in ("PROMOTE", "ARCHIVE_NO_GO")
    saved = json.loads(out_report.read_text(encoding="utf-8"))
    assert saved["kind"] == "cil_heuristics_tier2_gnn_ablation"


def test_trainer_and_gnn_stdlib_only_lf_and_no_emojis() -> None:
    allowed_local = {"domain_heuristics", "train_heuristics"}
    stdlib = set(sys.stdlib_module_names)

    for rel in (
        "realworld-benchmark/train_heuristics.py",
        "realworld-benchmark/ablate_tier2_gnn.py",
        "realworld-benchmark/tests/test_train_heuristics.py",
    ):
        path = REPO_ROOT / rel
        raw = path.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {rel}"
        text = raw.decode("utf-8")
        assert not EMOJI_RE.search(text), f"Emoji detected in {rel}"

        if path.name in ("train_heuristics.py", "ablate_tier2_gnn.py"):
            tree = ast.parse(text, filename=rel)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".", 1)[0]
                        assert top in stdlib or top in allowed_local, f"Non-stdlib import {top!r} in {rel}"
                elif isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".", 1)[0]
                    assert top in stdlib or top in allowed_local, f"Non-stdlib import {top!r} in {rel}"
