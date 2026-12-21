"""Offline differential labeler, cross-file CART decision-tree trainer, and A/B evaluator.

Stdlib-only CLI tool for training and evaluating `smt_cert.strategy_selector`
models strictly grouped by source `.c` target file (zero target leakage between
train and test folds).

Usage examples:
  python tools/train_strategy_selector.py --smt2-dir /tmp/vcs --dry-run-translate-only --out-report report.json
  python tools/train_strategy_selector.py --labels-in labels.json --out-model smt_cert/selector_model.json --only-promote-if-better --out-report ab_report.json
"""

from __future__ import annotations

import argparse
import inspect
import json
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path
from typing import Any

_PKG_ROOT = Path(__file__).resolve().parent.parent
if str(_PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(_PKG_ROOT))

from smt_cert.strategy_selector import (  # noqa: E402
    TIER1_STRATEGIES,
    StrategyDecision,
    evaluate_decision_tree,
)
from smt_cert.vc_features import extract_vc_features  # noqa: E402
from smt_cert.vc_to_rocq import (  # noqa: E402
    audit_rocq_assumptions,
    audit_rocq_source_hygiene,
    translate_smt2_vc_to_rocq,
)

_VC_WHY3_SUFFIX_RE = re.compile(r"_Why3_.*\.smt2$", re.IGNORECASE)
_VC_GOAL_KIND_RE = re.compile(
    r"_(?:assert|ensures|requires|loop|assigns|call|stmt|disjoint|complete|terminates|decreases|check|lemma|typed)_.*$"
)
_TIE_MS: float = 10.0
_MIN_PROMOTE_WALL_TIME_RATIO: float = 0.95
_STRATEGY_SIMPLICITY_RANK: dict[str, int] = {
    "rocq_lia": 0,
    "rocq_cdiv_nia": 1,
    "rocq_cbits": 2,
    "rocq_mem": 3,
    "rocq_flocq": 4,
    "default": 5,
}


def _write_json_lf(path: Path, payload: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")


def _infer_target_group(smt2_path: Path, root_dir: Path | None = None) -> str:
    """Infer a deterministic source `.c` target group name from an `.smt2` path."""
    if root_dir is not None:
        try:
            rel = smt2_path.resolve().relative_to(root_dir.resolve())
            parts = rel.parts
            if len(parts) >= 2 and parts[0] not in ("typed", "typed_ref", "typed_cast", "hoare", "bytes"):
                return parts[0]
        except ValueError:
            pass
    parent = smt2_path.parent.name
    if parent not in ("", ".", "typed", "typed_ref", "typed_cast", "hoare", "bytes", "vcs"):
        return parent
    stem = _VC_WHY3_SUFFIX_RE.sub("", smt2_path.name)
    if stem == smt2_path.name:
        stem = smt2_path.stem
    prefix = _VC_GOAL_KIND_RE.sub("", stem)
    return prefix or stem


def discover_vc_entries(
    *,
    smt2_dirs: list[Path] | None = None,
    manifest_path: Path | None = None,
) -> list[dict[str, str]]:
    """Discover `.smt2` VCs and group them strictly by source target file."""
    entries: list[dict[str, str]] = []
    seen_paths: set[str] = set()

    if manifest_path is not None:
        raw = json.loads(manifest_path.read_text(encoding="utf-8"))
        items = raw if isinstance(raw, list) else raw.get("vcs") or raw.get("targets") or []
        base_dir = manifest_path.resolve().parent
        for item in items:
            if not isinstance(item, dict):
                continue
            raw_p = item.get("smt2_path") or item.get("path")
            if not isinstance(raw_p, str) or not raw_p:
                continue
            p = Path(raw_p)
            if not p.is_absolute():
                p = (base_dir / p).resolve()
            if not p.is_file():
                continue
            key = str(p)
            if key in seen_paths:
                continue
            seen_paths.add(key)
            target = str(item.get("target_file") or item.get("target_group") or _infer_target_group(p))
            vc_name = str(item.get("vc_name") or p.stem)
            entries.append({"vc_name": vc_name, "smt2_path": key, "target_group": target})

    for d in smt2_dirs or []:
        if not d.is_dir():
            continue
        # Deduplicate CVC5 > Z3 > other per canonical VC under each directory
        by_key: dict[tuple[str, str], tuple[int, Path]] = {}
        for p in sorted(d.rglob("*.smt2")):
            if not p.is_file():
                continue
            target = _infer_target_group(p, d)
            canon = _VC_WHY3_SUFFIX_RE.sub("", p.name)
            if canon == p.name:
                canon = p.stem
            lower = p.name.lower()
            prio = 0 if "cvc5" in lower else (1 if "z3" in lower else 2)
            k = (target, canon)
            prev = by_key.get(k)
            if prev is None or (prio, p.as_posix()) < (prev[0], prev[1].as_posix()):
                by_key[k] = (prio, p)
        for (target, canon), (_, p) in sorted(by_key.items()):
            key = str(p.resolve())
            if key in seen_paths:
                continue
            seen_paths.add(key)
            entries.append({"vc_name": canon, "smt2_path": key, "target_group": target})

    entries.sort(key=lambda e: (e["target_group"], e["vc_name"], e["smt2_path"]))
    return entries


def _generate_benchmark_positive_vcs(out_dir: Path, wp_timeout_sec: int = 5) -> Path:
    """Emit `.smt2` VCs for `bench/positive/*.c` using offline `frama-c -wp`."""
    from mlw_sync import CANONICAL_MLW_DIR  # noqa: E402
    from smt_cert.wp_certify import _prepare_patched_wp_share  # noqa: E402

    bench_dir = _PKG_ROOT / "bench" / "positive"
    out_dir.mkdir(parents=True, exist_ok=True)
    wp_share = _prepare_patched_wp_share(CANONICAL_MLW_DIR, out_dir / "_wp_share_work")
    vcs_root = out_dir / "bench_positive_vcs"
    vcs_root.mkdir(parents=True, exist_ok=True)

    for c_path in sorted(bench_dir.glob("*.c")):
        b_out = vcs_root / c_path.stem
        b_out.mkdir(parents=True, exist_ok=True)
        cmd = [
            "frama-c",
            "-wp",
            "-wp-share",
            str(wp_share),
            "-wp-rte",
            "-wp-no-qed",
            "-wp-prover",
            "cvc5",
            "-wp-timeout",
            str(wp_timeout_sec),
            "-wp-cache",
            "none",
            "-wp-out",
            str(b_out),
            str(c_path),
        ]
        subprocess.run(cmd, capture_output=True, text=True, timeout=max(30, wp_timeout_sec * 10), check=False)
    return vcs_root


def _translate_with_optional_strategy(smt2_text: str, vc_name: str, strategy: str) -> Any:
    sig = inspect.signature(translate_smt2_vc_to_rocq)
    if "strategy" in sig.parameters:
        return translate_smt2_vc_to_rocq(smt2_text, vc_name, strategy=strategy)
    return translate_smt2_vc_to_rocq(smt2_text, vc_name)


def _derive_oracle_label(
    tier1_outcomes: dict[str, dict[str, Any]],
    tier2_outcomes: dict[str, dict[str, Any]],
) -> str:
    """Choose the best ground-truth class label for a VC from differential runs."""
    passing_t1: list[tuple[float, int, str]] = []
    for strat in TIER1_STRATEGIES:
        info = tier1_outcomes.get(strat)
        if info and info.get("ok"):
            elapsed = float(info.get("elapsed_ms", 0.0))
            simplicity_rank = _STRATEGY_SIMPLICITY_RANK.get(strat, len(_STRATEGY_SIMPLICITY_RANK))
            passing_t1.append((elapsed, simplicity_rank, strat))
    if passing_t1:
        fastest_ms = min(x[0] for x in passing_t1)
        near_fastest = [x for x in passing_t1 if x[0] <= fastest_ms + _TIE_MS]
        # Break ties deterministically by simplicity order
        # (`rocq_lia` < `rocq_cdiv_nia` < `rocq_cbits` < `rocq_mem` < `rocq_flocq` < `default`)
        near_fastest.sort(key=lambda x: (x[1], x[0], x[2]))
        return near_fastest[0][2]
    cvc5 = tier2_outcomes.get("cvc5_cpc_ethos")
    if cvc5 and cvc5.get("ok"):
        return "cvc5_cpc_ethos"
    return "abstain"


def label_vcs(
    entries: list[dict[str, str]],
    *,
    dry_run_translate_only: bool = False,
    coqc_timeout_sec: int = 10,
    smt_timeout_sec: int = 10,
    allow_z3_fallback: bool = False,
) -> list[dict[str, Any]]:
    """Extract features and run differential labeling (or fast translate-only audit)."""
    records: list[dict[str, Any]] = []

    int_mem_vo: Path | None = None
    float_math_vo: Path | None = None
    tmp_ctx: tempfile.TemporaryDirectory[str] | None = None
    work_dir: Path | None = None

    if not dry_run_translate_only:
        from smt_cert.wp_certify import (  # noqa: E402
            _certify_single_vc_tier2_smt,
            _resolve_wave1_rocq_libs,
            _run_cmd,
        )

        tmp_ctx = tempfile.TemporaryDirectory(prefix="train_selector_")
        work_dir = Path(tmp_ctx.name)
        int_mem_vo, float_math_vo, _ = _resolve_wave1_rocq_libs(_PKG_ROOT / "rocq", work_dir)

    try:
        for idx, entry in enumerate(entries):
            smt_path = Path(entry["smt2_path"])
            smt_text = smt_path.read_text(encoding="utf-8")
            vc_name = entry["vc_name"]
            target_group = entry["target_group"]

            feats = extract_vc_features(smt_text)
            feat_vec = feats.to_numeric_vector()

            tier1_outcomes: dict[str, dict[str, Any]] = {}
            tier2_outcomes: dict[str, dict[str, Any]] = {}

            if dry_run_translate_only:
                t0 = time.perf_counter()
                tr = _translate_with_optional_strategy(smt_text, vc_name, "default")
                t_ms = round((time.perf_counter() - t0) * 1000.0, 3)
                for strat in TIER1_STRATEGIES:
                    tier1_outcomes[strat] = {
                        "ok": bool(tr.ok),
                        "translated": bool(tr.ok),
                        "elapsed_ms": t_ms,
                        "stage": "translated" if tr.ok else "translation",
                        "error": "" if tr.ok else tr.error,
                    }
                tier2_outcomes["cvc5_cpc_ethos"] = {"ok": True, "elapsed_ms": 50.0}
                if allow_z3_fallback:
                    tier2_outcomes["z3_proof"] = {"ok": True, "elapsed_ms": 50.0}
            else:
                assert work_dir is not None and int_mem_vo is not None and float_math_vo is not None
                vc_work = work_dir / f"vc_{idx:05d}"
                vc_work.mkdir(parents=True, exist_ok=True)
                for strat in TIER1_STRATEGIES:
                    s_dir = vc_work / strat
                    s_dir.mkdir(parents=True, exist_ok=True)
                    t0 = time.perf_counter()
                    tr = _translate_with_optional_strategy(smt_text, f"{vc_name}_{strat}", strat)
                    if not tr.ok:
                        t_ms = round((time.perf_counter() - t0) * 1000.0, 3)
                        tier1_outcomes[strat] = {
                            "ok": False,
                            "translated": False,
                            "elapsed_ms": t_ms,
                            "stage": "translation",
                            "error": tr.error,
                        }
                        continue
                    hyg = audit_rocq_source_hygiene(tr.rocq_source)
                    if hyg:
                        t_ms = round((time.perf_counter() - t0) * 1000.0, 3)
                        tier1_outcomes[strat] = {
                            "ok": False,
                            "translated": True,
                            "elapsed_ms": t_ms,
                            "stage": "hygiene",
                            "error": f"hygiene:{hyg}",
                        }
                        continue
                    v_path = s_dir / f"{tr.theorem_name}.v"
                    v_path.write_text(tr.rocq_source, encoding="utf-8", newline="\n")
                    rc, out, err, _ = _run_cmd(
                        [
                            "coqc",
                            "-Q",
                            str(int_mem_vo),
                            "WpWhy3IntMem",
                            "-Q",
                            str(float_math_vo),
                            "WpWhy3FloatMath",
                            str(v_path),
                        ],
                        cwd=s_dir,
                        timeout_sec=coqc_timeout_sec,
                    )
                    t_ms = round((time.perf_counter() - t0) * 1000.0, 3)
                    if rc != 0:
                        tier1_outcomes[strat] = {
                            "ok": False,
                            "translated": True,
                            "elapsed_ms": t_ms,
                            "stage": "coqc",
                            "error": (err.strip() or out.strip())[-200:],
                        }
                        continue
                    assump = audit_rocq_assumptions(out, allow_reals_axioms=tr.uses_reals_or_floats)
                    tier1_outcomes[strat] = {
                        "ok": bool(assump["ok"]),
                        "translated": True,
                        "elapsed_ms": t_ms,
                        "stage": "verified" if assump["ok"] else "assumptions",
                        "error": "" if assump["ok"] else f"unexpected_axioms:{assump['unexpected_axioms']}",
                    }

                t2_dir = vc_work / "tier2"
                t2_dir.mkdir(parents=True, exist_ok=True)
                t2_res = _certify_single_vc_tier2_smt(
                    smt_text,
                    vc_name,
                    t2_dir,
                    None,
                    smt_timeout_sec,
                    allow_z3_fallback=allow_z3_fallback,
                )
                cvc5_info = t2_res["cvc5_alf"]
                z3_info = t2_res["z3_proof"]
                tier2_outcomes["cvc5_cpc_ethos"] = {
                    "ok": bool(cvc5_info.get("ok") and cvc5_info.get("ethos_passed")),
                    "elapsed_ms": round(float(cvc5_info.get("elapsed_seconds", 0.0)) * 1000.0, 3),
                }
                tier2_outcomes["z3_proof"] = {
                    "ok": bool(z3_info.get("ok")),
                    "elapsed_ms": round(float(z3_info.get("elapsed_seconds", 0.0)) * 1000.0, 3),
                }

            any_translated = any(bool(v.get("translated")) for v in tier1_outcomes.values())
            oracle_label = _derive_oracle_label(tier1_outcomes, tier2_outcomes)

            records.append(
                {
                    "vc_name": vc_name,
                    "smt2_path": str(smt_path),
                    "target_group": target_group,
                    "features": feats.to_dict(),
                    "feature_vector": feat_vec,
                    "any_tier1_translated": any_translated,
                    "tier1_outcomes": tier1_outcomes,
                    "tier2_outcomes": tier2_outcomes,
                    "oracle_label": oracle_label,
                }
            )
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()

    return records


def group_kfold_splits(records: list[dict[str, Any]], k: int = 5) -> list[tuple[list[int], list[int]]]:
    """Deterministic target-grouped k-fold split with zero target leakage across folds.

    Every record sharing the same ``target_group`` is assigned to the exact same fold.
    """
    groups: dict[str, list[int]] = {}
    for idx, rec in enumerate(records):
        grp = str(rec.get("target_group") or f"group_{idx}")
        groups.setdefault(grp, []).append(idx)

    n_groups = len(groups)
    if n_groups < 2:
        all_idx = list(range(len(records)))
        return [(all_idx, all_idx)]

    eff_k = max(2, min(int(k), n_groups))
    # Greedy balanced bin packing by group size desc, tie-broken by group name
    ordered_groups = sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    fold_bins: list[list[int]] = [[] for _ in range(eff_k)]
    for _, idxs in ordered_groups:
        target_fold = min(range(eff_k), key=lambda f: (len(fold_bins[f]), f))
        fold_bins[target_fold].extend(idxs)

    splits: list[tuple[list[int], list[int]]] = []
    for f_idx in range(eff_k):
        test_idxs = sorted(fold_bins[f_idx])
        test_set = set(test_idxs)
        train_idxs = [i for i in range(len(records)) if i not in test_set]
        if train_idxs and test_idxs:
            splits.append((train_idxs, test_idxs))
    return splits


def _gini_impurity(labels: list[str]) -> float:
    n = len(labels)
    if n == 0:
        return 0.0
    counts = Counter(labels)
    return 1.0 - sum((c / n) ** 2 for c in counts.values())


def _make_leaf(labels: list[str]) -> dict[str, Any]:
    if not labels:
        return {"type": "leaf", "label": "abstain", "confidence": 0.0, "samples": 0, "class_counts": {}}
    counts = Counter(labels)
    # Deterministic tie-break: highest count, then simplicity order, then label name
    best_label, best_count = min(
        counts.items(),
        key=lambda kv: (-kv[1], _STRATEGY_SIMPLICITY_RANK.get(kv[0], len(_STRATEGY_SIMPLICITY_RANK)), kv[0]),
    )
    return {
        "type": "leaf",
        "label": best_label,
        "confidence": round(best_count / len(labels), 6),
        "samples": len(labels),
        "class_counts": dict(sorted(counts.items())),
    }


def train_decision_tree(
    samples: list[tuple[dict[str, float], str]],
    *,
    max_depth: int = 4,
    min_samples_leaf: int = 5,
    feature_names: list[str] | None = None,
) -> dict[str, Any]:
    """Train a compact, deterministic stdlib-only CART/Gini decision tree."""
    filtered = [(fv, lbl) for fv, lbl in samples if lbl and lbl != "abstain"]
    if not filtered:
        return _make_leaf([])

    if feature_names is None:
        all_keys: set[str] = set()
        for fv, _ in filtered:
            all_keys.update(fv.keys())
        feat_list = sorted(all_keys)
    else:
        feat_list = list(feature_names)

    def _build(subset: list[tuple[dict[str, float], str]], depth: int) -> dict[str, Any]:
        labels = [lbl for _, lbl in subset]
        n = len(subset)
        parent_gini = _gini_impurity(labels)
        if depth >= max_depth or n < 2 * min_samples_leaf or parent_gini <= 1e-12:
            return _make_leaf(labels)

        best_gain = 0.0
        best_feat = ""
        best_thresh = 0.0
        best_left: list[tuple[dict[str, float], str]] = []
        best_right: list[tuple[dict[str, float], str]] = []

        for feat in feat_list:
            vals = sorted({float(fv.get(feat, 0.0)) for fv, _ in subset})
            if len(vals) < 2:
                continue
            for i in range(len(vals) - 1):
                thresh = 0.5 * (vals[i] + vals[i + 1])
                left = [item for item in subset if float(item[0].get(feat, 0.0)) <= thresh]
                if len(left) < min_samples_leaf or (n - len(left)) < min_samples_leaf:
                    continue
                right = [item for item in subset if float(item[0].get(feat, 0.0)) > thresh]
                g_left = _gini_impurity([lbl for _, lbl in left])
                g_right = _gini_impurity([lbl for _, lbl in right])
                weighted = (len(left) * g_left + len(right) * g_right) / n
                gain = parent_gini - weighted
                if gain > best_gain + 1e-12:
                    best_gain = gain
                    best_feat = feat
                    best_thresh = thresh
                    best_left = left
                    best_right = right

        if not best_feat:
            return _make_leaf(labels)

        return {
            "type": "split",
            "feature": best_feat,
            "threshold": round(best_thresh, 6),
            "left": _build(best_left, depth + 1),
            "right": _build(best_right, depth + 1),
        }

    return _build(filtered, 0)


def build_model_payload(
    tree: dict[str, Any],
    *,
    max_depth: int,
    min_samples_leaf: int,
    training_samples: int,
    training_groups: int,
    min_confidence: float = 0.55,
    min_skip_tier1_confidence: float = 0.98,
    corpus_summary: dict[str, Any] | None = None,
    held_out_ab_summary: dict[str, Any] | None = None,
) -> dict[str, Any]:
    return {
        "schema_version": "1.0.0",
        "model_type": "decision_tree_v1",
        "max_depth": max_depth,
        "min_samples_leaf": min_samples_leaf,
        "min_confidence": min_confidence,
        "min_skip_tier1_confidence": min_skip_tier1_confidence,
        "training_samples": training_samples,
        "training_groups": training_groups,
        "corpus_summary": dict(corpus_summary) if corpus_summary is not None else {},
        "held_out_ab_summary": dict(held_out_ab_summary) if held_out_ab_summary is not None else {},
        "tree": tree,
    }


def _decision_from_record_and_policy(
    record: dict[str, Any],
    *,
    policy: str,
    model_payload: dict[str, Any] | None = None,
    coqc_timeout_sec: int = 10,
    smt_timeout_sec: int = 10,
    allow_z3_fallback: bool = False,
) -> StrategyDecision:
    """Compute a `StrategyDecision` directly from a cached labeled record without re-reading disk."""
    from smt_cert.strategy_selector import (  # noqa: E402
        StrategyStep,
        _build_schedule_for_primary,
        _build_tier2_steps,
        _select_rules_primary,
    )
    from smt_cert.vc_features import VcFeatures  # noqa: E402

    fdict = record["features"]
    feats = VcFeatures(**fdict)

    if policy == "off":
        steps = tuple(
            [
                StrategyStep(strategy="default", tier=1, timeout_sec=max(1, int(coqc_timeout_sec))),
                *_build_tier2_steps(smt_timeout_sec, allow_z3_fallback),
            ]
        )
        return StrategyDecision(policy="off", steps=steps, selector_overhead_ms=0.0)

    overhead_ms = float(feats.extraction_ms)
    if feats.static_tier1_blocker:
        return StrategyDecision(
            policy=policy,
            steps=tuple(_build_tier2_steps(smt_timeout_sec, allow_z3_fallback)),
            tier1_skipped_reason=feats.static_tier1_blocker,
            selector_overhead_ms=overhead_ms,
            features=feats,
            model_used=False,
        )

    if policy == "learned" and model_payload is not None:
        pred = evaluate_decision_tree(model_payload, record["feature_vector"])
        if pred in ("skip_tier1", "cvc5_cpc_ethos"):
            return StrategyDecision(
                policy="learned",
                steps=tuple(_build_tier2_steps(smt_timeout_sec, allow_z3_fallback)),
                tier1_skipped_reason="learned_skip_tier1",
                selector_overhead_ms=overhead_ms,
                features=feats,
                model_used=True,
            )
        if pred in TIER1_STRATEGIES:
            return StrategyDecision(
                policy="learned",
                steps=_build_schedule_for_primary(pred, coqc_timeout_sec, smt_timeout_sec, allow_z3_fallback),
                tier1_skipped_reason="",
                selector_overhead_ms=overhead_ms,
                features=feats,
                model_used=True,
            )

    primary = _select_rules_primary(feats)
    return StrategyDecision(
        policy=policy,
        steps=_build_schedule_for_primary(primary, coqc_timeout_sec, smt_timeout_sec, allow_z3_fallback),
        tier1_skipped_reason="",
        selector_overhead_ms=overhead_ms,
        features=feats,
        model_used=False,
    )


def simulate_policy_on_record(record: dict[str, Any], decision: StrategyDecision) -> dict[str, Any]:
    """Simulate executing ``decision.steps`` against a record's differential ground truth."""
    wall_ms = float(decision.selector_overhead_ms)
    tier1_outcomes = record.get("tier1_outcomes", {})
    tier2_outcomes = record.get("tier2_outcomes", {})

    certified_tier = 0
    winning_strategy = ""
    skipped_tier1 = bool(decision.tier1_skipped_reason) and all(s.tier != 1 for s in decision.steps)
    any_tier1_pass = any(bool(v.get("ok")) for v in tier1_outcomes.values())
    any_tier1_translated = bool(record.get("any_tier1_translated", any_tier1_pass))
    false_positive_skip = bool(skipped_tier1 and (any_tier1_pass or any_tier1_translated))

    for step in decision.steps:
        budget_ms = float(step.timeout_sec) * 1000.0
        if step.tier == 1:
            info = tier1_outcomes.get(step.strategy, {})
            elapsed = float(info.get("elapsed_ms", budget_ms))
            if info.get("ok") and elapsed <= budget_ms:
                wall_ms += elapsed
                certified_tier = 1
                winning_strategy = step.strategy
                break
            wall_ms += min(elapsed, budget_ms)
        else:
            info = tier2_outcomes.get(step.strategy, {})
            elapsed = float(info.get("elapsed_ms", budget_ms))
            if info.get("ok") and elapsed <= budget_ms:
                wall_ms += elapsed
                certified_tier = 2
                winning_strategy = step.strategy
                break
            wall_ms += min(elapsed, budget_ms)

    return {
        "wall_ms": round(wall_ms, 3),
        "certified_tier": certified_tier,
        "winning_strategy": winning_strategy,
        "tier1_skipped_unsupported": skipped_tier1,
        "false_positive_skip": false_positive_skip,
    }


def _aggregate_sim_results(sims: list[dict[str, Any]]) -> dict[str, Any]:
    total = len(sims)
    t1 = sum(1 for s in sims if s["certified_tier"] == 1)
    t2 = sum(1 for s in sims if s["certified_tier"] == 2)
    wall_vals = [float(s["wall_ms"]) for s in sims]
    return {
        "vcs_total": total,
        "tier1_certified": t1,
        "tier2_certified": t2,
        "total_certified": t1 + t2,
        "uncertified": total - (t1 + t2),
        "tier1_rate_percent": round(100.0 * t1 / total, 2) if total else 0.0,
        "total_certified_percent": round(100.0 * (t1 + t2) / total, 2) if total else 0.0,
        "tier1_skipped_unsupported": sum(1 for s in sims if s["tier1_skipped_unsupported"]),
        "false_positive_skips": sum(1 for s in sims if s["false_positive_skip"]),
        "total_wall_ms": round(sum(wall_vals), 3),
        "median_wall_ms": round(statistics.median(wall_vals), 3) if wall_vals else 0.0,
    }


def evaluate_ab_policies(
    records: list[dict[str, Any]],
    *,
    k_folds: int = 5,
    max_depth: int = 4,
    min_samples_leaf: int = 5,
    coqc_timeout_sec: int = 10,
    smt_timeout_sec: int = 10,
    allow_z3_fallback: bool = False,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run strict cross-file k-fold A/B evaluation (`off` vs `rules` vs `learned`).

    Returns ``(report_dict, final_model_payload)``.
    """
    unique_groups = sorted({str(r.get("target_group", "")) for r in records})
    splits = group_kfold_splits(records, k=k_folds)

    off_sims: list[dict[str, Any]] = []
    rules_sims: list[dict[str, Any]] = []
    learned_sims: list[dict[str, Any]] = []
    fold_summaries: list[dict[str, Any]] = []

    for fold_idx, (train_idxs, test_idxs) in enumerate(splits):
        train_groups = {str(records[i].get("target_group", "")) for i in train_idxs}
        test_groups = {str(records[i].get("target_group", "")) for i in test_idxs}
        if len(unique_groups) >= 2 and (train_groups & test_groups):
            raise RuntimeError(f"Cross-file leakage detected in fold {fold_idx}: {train_groups & test_groups}")

        train_samples = [(records[i]["feature_vector"], str(records[i]["oracle_label"])) for i in train_idxs]
        fold_tree = train_decision_tree(
            train_samples,
            max_depth=max_depth,
            min_samples_leaf=min_samples_leaf,
        )
        fold_model = build_model_payload(
            fold_tree,
            max_depth=max_depth,
            min_samples_leaf=min_samples_leaf,
            training_samples=len(train_samples),
            training_groups=len(train_groups),
        )

        f_off: list[dict[str, Any]] = []
        f_rules: list[dict[str, Any]] = []
        f_learned: list[dict[str, Any]] = []
        for idx in test_idxs:
            rec = records[idx]
            d_off = _decision_from_record_and_policy(
                rec,
                policy="off",
                coqc_timeout_sec=coqc_timeout_sec,
                smt_timeout_sec=smt_timeout_sec,
                allow_z3_fallback=allow_z3_fallback,
            )
            d_rules = _decision_from_record_and_policy(
                rec,
                policy="rules",
                coqc_timeout_sec=coqc_timeout_sec,
                smt_timeout_sec=smt_timeout_sec,
                allow_z3_fallback=allow_z3_fallback,
            )
            d_learned = _decision_from_record_and_policy(
                rec,
                policy="learned",
                model_payload=fold_model,
                coqc_timeout_sec=coqc_timeout_sec,
                smt_timeout_sec=smt_timeout_sec,
                allow_z3_fallback=allow_z3_fallback,
            )
            f_off.append(simulate_policy_on_record(rec, d_off))
            f_rules.append(simulate_policy_on_record(rec, d_rules))
            f_learned.append(simulate_policy_on_record(rec, d_learned))

        off_sims.extend(f_off)
        rules_sims.extend(f_rules)
        learned_sims.extend(f_learned)
        fold_summaries.append(
            {
                "fold": fold_idx,
                "train_vcs": len(train_idxs),
                "test_vcs": len(test_idxs),
                "test_groups": sorted(test_groups),
                "off": _aggregate_sim_results(f_off),
                "rules": _aggregate_sim_results(f_rules),
                "learned": _aggregate_sim_results(f_learned),
            }
        )

    agg_off = _aggregate_sim_results(off_sims)
    agg_rules = _aggregate_sim_results(rules_sims)
    agg_learned = _aggregate_sim_results(learned_sims)

    promote_learned = (
        len(unique_groups) >= 2
        and agg_learned["total_certified"] >= max(agg_rules["total_certified"], agg_off["total_certified"])
        and agg_learned["tier1_certified"] >= max(agg_rules["tier1_certified"], agg_off["tier1_certified"])
        and agg_learned["false_positive_skips"] == 0
        and (
            agg_learned["tier1_certified"] > agg_rules["tier1_certified"]
            or (
                agg_rules["total_wall_ms"] > 0.0
                and agg_learned["total_wall_ms"] <= _MIN_PROMOTE_WALL_TIME_RATIO * agg_rules["total_wall_ms"]
            )
        )
    )

    oracle_label_counts = dict(sorted(Counter(str(r.get("oracle_label", "")) for r in records).items()))
    corpus_summary = {
        "vcs_total": len(records),
        "target_groups_total": len(unique_groups),
        "target_groups": unique_groups,
        "k_folds": len(splits),
        "oracle_label_counts": oracle_label_counts,
    }
    held_out_ab_summary = {
        "off": agg_off,
        "rules": agg_rules,
        "learned": agg_learned,
        "promote_learned": promote_learned,
        "wall_time_promotion_threshold": _MIN_PROMOTE_WALL_TIME_RATIO,
    }

    # Fit final model on all records
    all_samples = [(r["feature_vector"], str(r["oracle_label"])) for r in records]
    final_tree = train_decision_tree(
        all_samples,
        max_depth=max_depth,
        min_samples_leaf=min_samples_leaf,
    )
    final_model = build_model_payload(
        final_tree,
        max_depth=max_depth,
        min_samples_leaf=min_samples_leaf,
        training_samples=len(all_samples),
        training_groups=len(unique_groups),
        corpus_summary=corpus_summary,
        held_out_ab_summary=held_out_ab_summary,
    )

    extraction_times = [float(r["features"]["extraction_ms"]) for r in records]
    report = {
        "schema_version": "1.0.0",
        "vcs_total": len(records),
        "target_groups_total": len(unique_groups),
        "k_folds": len(splits),
        "max_depth": max_depth,
        "min_samples_leaf": min_samples_leaf,
        "feature_extraction_median_ms": round(statistics.median(extraction_times), 4) if extraction_times else 0.0,
        "held_out_ab": {
            "off": agg_off,
            "rules": agg_rules,
            "learned": agg_learned,
        },
        "folds": fold_summaries,
        "promote_learned": promote_learned,
    }
    return report, final_model


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Offline differential labeler and cross-file decision-tree trainer for WP strategy selection."
    )
    parser.add_argument("--smt2-dir", action="append", default=[], help="Directory of .smt2 VCs (repeatable).")
    parser.add_argument("--manifest", type=Path, default=None, help="JSON manifest mapping .smt2 VCs to target files.")
    parser.add_argument(
        "--benchmark-positive",
        action="store_true",
        help="Emit VCs from bench/positive/*.c via offline Frama-C WP before labeling.",
    )
    parser.add_argument("--labels-in", type=Path, default=None, help="Load cached differential labels JSON.")
    parser.add_argument("--labels-out", type=Path, default=None, help="Write differential labels JSON.")
    parser.add_argument("--out-model", type=Path, default=None, help="Output path for trained selector_model.json.")
    parser.add_argument("--out-report", type=Path, default=None, help="Output path for A/B evaluation JSON report.")
    parser.add_argument(
        "--only-promote-if-better",
        action="store_true",
        help="Write --out-model only when held-out learned evaluation strictly beats rules with zero regressions.",
    )
    parser.add_argument(
        "--dry-run-translate-only",
        action="store_true",
        help="Fast audit mode: extract features and run translate_smt2_vc_to_rocq without coqc/cvc5 subprocesses.",
    )
    parser.add_argument("--k-folds", type=int, default=5, help="Number of cross-file folds (default: 5).")
    parser.add_argument("--max-depth", type=int, default=4, help="Maximum CART tree depth (default: 4).")
    parser.add_argument("--min-samples-leaf", type=int, default=5, help="Minimum samples per leaf (default: 5).")
    parser.add_argument("--coqc-timeout", type=int, default=10, help="Tier-1 coqc timeout seconds (default: 10).")
    parser.add_argument("--smt-timeout", type=int, default=10, help="Tier-2 SMT timeout seconds (default: 10).")
    parser.add_argument("--allow-z3-fallback", action="store_true", help="Include z3_proof in Tier-2 schedule.")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    tmp_bench_dir: Path | None = None

    try:
        if args.labels_in is not None:
            raw_labels = json.loads(args.labels_in.read_text(encoding="utf-8"))
            records = raw_labels if isinstance(raw_labels, list) else raw_labels.get("records", [])
        else:
            smt2_dirs = [Path(d) for d in args.smt2_dir]
            if args.benchmark_positive:
                tmp_bench_dir = Path(tempfile.mkdtemp(prefix="bench_pos_vcs_"))
                smt2_dirs.append(_generate_benchmark_positive_vcs(tmp_bench_dir))
            entries = discover_vc_entries(smt2_dirs=smt2_dirs, manifest_path=args.manifest)
            if not entries:
                print(
                    "Error: no .smt2 VCs discovered (pass --smt2-dir, --manifest, --benchmark-positive, or --labels-in).",
                    file=sys.stderr,
                )
                return 2
            records = label_vcs(
                entries,
                dry_run_translate_only=args.dry_run_translate_only,
                coqc_timeout_sec=args.coqc_timeout,
                smt_timeout_sec=args.smt_timeout,
                allow_z3_fallback=args.allow_z3_fallback,
            )

        if args.labels_out is not None:
            _write_json_lf(args.labels_out, {"schema_version": "1.0.0", "records": records})

        report, model_payload = evaluate_ab_policies(
            records,
            k_folds=args.k_folds,
            max_depth=args.max_depth,
            min_samples_leaf=args.min_samples_leaf,
            coqc_timeout_sec=args.coqc_timeout,
            smt_timeout_sec=args.smt_timeout,
            allow_z3_fallback=args.allow_z3_fallback,
        )

        if args.out_report is not None:
            _write_json_lf(args.out_report, report)

        if args.out_model is not None:
            if not args.only_promote_if_better or report["promote_learned"]:
                _write_json_lf(args.out_model, model_payload)
                report["model_written"] = str(args.out_model)
            else:
                report["model_written"] = None

        ab = report["held_out_ab"]
        print(
            f"VCs={report['vcs_total']} groups={report['target_groups_total']} "
            f"off={ab['off']['total_wall_ms']}ms(t1={ab['off']['tier1_certified']}) "
            f"rules={ab['rules']['total_wall_ms']}ms(t1={ab['rules']['tier1_certified']},fp={ab['rules']['false_positive_skips']}) "
            f"learned={ab['learned']['total_wall_ms']}ms(t1={ab['learned']['tier1_certified']},fp={ab['learned']['false_positive_skips']}) "
            f"promote_learned={report['promote_learned']}"
        )
        return 0
    finally:
        if tmp_bench_dir is not None and tmp_bench_dir.exists():
            shutil.rmtree(tmp_bench_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
