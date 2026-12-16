#!/usr/bin/env python3
"""Offline cross-project GBDT and regularized linear baseline trainer with
deterministic static OCaml code generation for ``heuristic_model.ml``.

Uses Python 3 standard library only (zero internet or third-party runtime
dependencies) so training and model emission run identically in air-gapped
containers and host environments.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import random
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from domain_heuristics import (
    CANDIDATE_DOMAINS,
    CIL_FUNCTION_FEATURE_NAMES,
    load_training_dataset,
)

OCAML_DOMAIN_CONSTRUCTOR: dict[str, str] = {
    "sign": "Sign",
    "equality": "Equality",
    "symbolic-locs": "Symbolic_locs",
    "taint": "Taint",
    "octagon": "Octagon",
    "gauges": "Gauges",
    "bitwise": "Bitwise",
    "multidim": "Multidim",
}

OCAML_PRIORITY_ORDER: tuple[str, ...] = (
    "multidim",
    "gauges",
    "bitwise",
    "equality",
    "symbolic-locs",
    "octagon",
    "sign",
    "taint",
)

BEGIN_MARKER = "(* BEGIN GENERATED TIER1 GBDT MODEL *)"
END_MARKER = "(* END GENERATED TIER1 GBDT MODEL *)"


def _sigmoid(x: float) -> float:
    if x >= 35.0:
        return 1.0
    if x <= -35.0:
        return 0.0
    return 1.0 / (1.0 + math.exp(-x))


def _clamp(x: float, lo: float, hi: float) -> float:
    return max(lo, min(hi, x))


def _sample_project_key(sample: Mapping[str, Any]) -> str:
    proj = str(sample.get("project_id", "")).strip()
    if proj:
        return proj
    return str(sample.get("target_id", "")).strip() or "unknown_project"


def _sample_feature_vector(sample: Mapping[str, Any]) -> list[float]:
    if "feature_vector" in sample:
        vec = [float(v) for v in sample["feature_vector"]]
        if len(vec) != len(CIL_FUNCTION_FEATURE_NAMES):
            raise ValueError(f"Expected {len(CIL_FUNCTION_FEATURE_NAMES)} features, got {len(vec)}")
        return vec
    raw = sample.get("features", {})
    return [float(raw.get(name, 0.0)) for name in CIL_FUNCTION_FEATURE_NAMES]


# ---------------------------------------------------------------------------
# Strict Cross-Project Splits (zero leakage across same C project)
# ---------------------------------------------------------------------------


def group_samples_by_project(
    samples: Sequence[Mapping[str, Any]],
) -> dict[str, list[dict[str, Any]]]:
    """Group dataset samples by ``project_id`` (falling back to ``target_id``)."""
    groups: dict[str, list[dict[str, Any]]] = {}
    for s in samples:
        key = _sample_project_key(s)
        groups.setdefault(key, []).append(dict(s))
    return dict(sorted(groups.items()))


def cross_project_train_test_split(
    samples: Sequence[Mapping[str, Any]],
    *,
    test_fraction: float = 0.25,
    seed: int = 42,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Deterministically split samples by whole C project into train and test."""
    if not (0.0 < test_fraction < 1.0):
        raise ValueError("test_fraction must be strictly between 0 and 1")
    groups = group_samples_by_project(samples)
    projects = list(groups.keys())
    if len(projects) < 2:
        raise ValueError("Cross-project split requires at least 2 distinct projects")

    rng = random.Random(seed)
    shuffled = list(projects)
    rng.shuffle(shuffled)
    n_test = max(1, min(len(shuffled) - 1, int(round(len(shuffled) * test_fraction))))
    test_projects = set(shuffled[:n_test])

    train_samples: list[dict[str, Any]] = []
    test_samples: list[dict[str, Any]] = []
    for proj in projects:
        dest = test_samples if proj in test_projects else train_samples
        dest.extend(groups[proj])
    return train_samples, test_samples


def cross_project_kfold_splits(
    samples: Sequence[Mapping[str, Any]],
    *,
    n_folds: int = 5,
    seed: int = 42,
) -> list[tuple[list[dict[str, Any]], list[dict[str, Any]]]]:
    """Generate deterministic group-K-fold splits holding out entire C projects."""
    groups = group_samples_by_project(samples)
    projects = list(groups.keys())
    if len(projects) < 2:
        raise ValueError("Cross-project K-fold requires at least 2 distinct projects")
    k = max(2, min(n_folds, len(projects)))

    rng = random.Random(seed)
    shuffled = list(projects)
    rng.shuffle(shuffled)

    buckets: list[list[str]] = [[] for _ in range(k)]
    for i, proj in enumerate(shuffled):
        buckets[i % k].append(proj)

    folds: list[tuple[list[dict[str, Any]], list[dict[str, Any]]]] = []
    for fold_idx in range(k):
        test_projs = set(buckets[fold_idx])
        train_part: list[dict[str, Any]] = []
        test_part: list[dict[str, Any]] = []
        for proj in projects:
            dest = test_part if proj in test_projs else train_part
            dest.extend(groups[proj])
        folds.append((train_part, test_part))
    return folds


# ---------------------------------------------------------------------------
# Pure-Python Binary Logistic GBDT (Newton-regularized regression trees)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TreeLeaf:
    value: float


@dataclass(frozen=True)
class TreeSplit:
    feature_idx: int
    threshold: float
    left: TreeNode
    right: TreeNode


TreeNode = TreeLeaf | TreeSplit


def eval_tree(node: TreeNode, x: Sequence[float]) -> float:
    cur = node
    while isinstance(cur, TreeSplit):
        val = x[cur.feature_idx] if 0 <= cur.feature_idx < len(x) else 0.0
        cur = cur.left if val <= cur.threshold else cur.right
    return cur.value


@dataclass(frozen=True)
class GBDTHead:
    domain: str
    base_score: float
    learning_rate: float
    threshold: float
    trees: tuple[TreeNode, ...]

    def predict_proba(self, x: Sequence[float]) -> float:
        raw = self.base_score
        for tree in self.trees:
            raw += self.learning_rate * eval_tree(tree, x)
        return _sigmoid(raw)

    def predict(self, x: Sequence[float]) -> int:
        return 1 if self.predict_proba(x) >= self.threshold else 0


def _fit_regression_tree(
    xs: Sequence[Sequence[float]],
    grads: Sequence[float],
    hess: Sequence[float],
    indices: list[int],
    *,
    depth: int,
    max_depth: int,
    l2_reg: float,
    min_child_weight: float,
    min_split_gain: float,
) -> TreeNode:
    g_sum = sum(grads[i] for i in indices)
    h_sum = sum(hess[i] for i in indices)
    leaf_val = _clamp(-g_sum / (h_sum + l2_reg), -4.0, 4.0)

    if depth >= max_depth or len(indices) < 2 or h_sum <= min_child_weight:
        return TreeLeaf(round(leaf_val, 6))

    n_features = len(xs[0])
    parent_score = (g_sum * g_sum) / (h_sum + l2_reg)
    best_gain = min_split_gain
    best_feat = -1
    best_thresh = 0.0
    best_left: list[int] = []
    best_right: list[int] = []

    for f_idx in range(n_features):
        ordered = sorted(indices, key=lambda idx: xs[idx][f_idx])
        g_left = 0.0
        h_left = 0.0
        for pos in range(len(ordered) - 1):
            idx = ordered[pos]
            g_left += grads[idx]
            h_left += hess[idx]
            v_cur = xs[idx][f_idx]
            v_nxt = xs[ordered[pos + 1]][f_idx]
            if v_cur == v_nxt:
                continue
            g_right = g_sum - g_left
            h_right = h_sum - h_left
            if h_left < min_child_weight or h_right < min_child_weight:
                continue
            gain = 0.5 * (
                (g_left * g_left) / (h_left + l2_reg) + (g_right * g_right) / (h_right + l2_reg) - parent_score
            )
            if gain > best_gain + 1e-12:
                best_gain = gain
                best_feat = f_idx
                best_thresh = 0.5 * (v_cur + v_nxt)
                best_left = ordered[: pos + 1]
                best_right = ordered[pos + 1 :]

    if best_feat < 0 or not best_left or not best_right:
        return TreeLeaf(round(leaf_val, 6))

    left_node = _fit_regression_tree(
        xs,
        grads,
        hess,
        best_left,
        depth=depth + 1,
        max_depth=max_depth,
        l2_reg=l2_reg,
        min_child_weight=min_child_weight,
        min_split_gain=min_split_gain,
    )
    right_node = _fit_regression_tree(
        xs,
        grads,
        hess,
        best_right,
        depth=depth + 1,
        max_depth=max_depth,
        l2_reg=l2_reg,
        min_child_weight=min_child_weight,
        min_split_gain=min_split_gain,
    )
    return TreeSplit(best_feat, round(best_thresh, 6), left_node, right_node)


DEFAULT_DOMAIN_FPR_CAPS: dict[str, float] = {
    "sign": 0.05,
    "equality": 0.025,
    "symbolic-locs": 0.03,
    "taint": 0.02,
    "octagon": 0.06,
    "gauges": 0.06,
    "bitwise": 0.05,
    "multidim": 0.02,
}

DEFAULT_DOMAIN_FBETA: dict[str, float] = {
    "sign": 1.5,
    "equality": 1.5,
    "symbolic-locs": 1.5,
    "taint": 1.0,
    "octagon": 2.0,
    "gauges": 2.0,
    "bitwise": 1.5,
    "multidim": 1.5,
}


def compute_roc_auc(y_true: Sequence[int], y_prob: Sequence[float]) -> float | None:
    """Compute exact Mann-Whitney ROC-AUC; returns None if only one class is present."""
    pos = [p for y, p in zip(y_true, y_prob, strict=True) if y > 0]
    neg = [p for y, p in zip(y_true, y_prob, strict=True) if y <= 0]
    if not pos or not neg:
        return None
    wins = 0.0
    for pp in pos:
        for pn in neg:
            if pp > pn:
                wins += 1.0
            elif pp == pn:
                wins += 0.5
    return round(wins / float(len(pos) * len(neg)), 4)


def calibrate_probability_threshold(
    y_true: Sequence[int],
    y_prob: Sequence[float],
    *,
    beta: float = 1.5,
    max_fpr: float = 0.05,
) -> float:
    """Select the probability threshold maximizing F-beta subject to FPR <= max_fpr."""
    n_pos = sum(1 for y in y_true if y > 0)
    n_neg = len(y_true) - n_pos
    if n_pos == 0:
        return 0.5
    best_score = -1.0
    best_thresh = 0.5
    b2 = beta * beta
    for step in range(5, 96):
        thresh = step / 100.0
        tp = sum(1 for y, p in zip(y_true, y_prob, strict=True) if y > 0 and p >= thresh)
        fp = sum(1 for y, p in zip(y_true, y_prob, strict=True) if y <= 0 and p >= thresh)
        fn = n_pos - tp
        if n_neg > 0 and (fp / float(n_neg)) > max_fpr:
            continue
        prec = tp / float(tp + fp) if (tp + fp) > 0 else 0.0
        rec = tp / float(tp + fn) if (tp + fn) > 0 else 0.0
        fb = ((1.0 + b2) * prec * rec / (b2 * prec + rec)) if (b2 * prec + rec) > 0 else 0.0
        if fb > best_score + 1e-12:
            best_score = fb
            best_thresh = thresh
    return round(best_thresh, 4)


def train_gbdt_head(
    domain: str,
    xs: Sequence[Sequence[float]],
    ys: Sequence[int],
    *,
    n_estimators: int = 12,
    max_depth: int = 3,
    learning_rate: float = 0.25,
    l2_reg: float = 1.0,
    min_child_weight: float = 0.5,
    min_split_gain: float = 1e-4,
    threshold: float = 0.5,
    pos_weight_cap: float | None = None,
) -> GBDTHead:
    """Train one binary logistic GBDT head for ``domain``."""
    n = len(xs)
    if n == 0:
        return GBDTHead(domain, -3.0, learning_rate, threshold, (TreeLeaf(0.0),))

    pos = sum(1 for y in ys if y > 0)
    if pos == 0:
        return GBDTHead(domain, -4.0, learning_rate, threshold, (TreeLeaf(0.0),))
    if pos == n:
        return GBDTHead(domain, 4.0, learning_rate, threshold, (TreeLeaf(0.0),))

    neg = n - pos
    w_pos = (
        min(float(pos_weight_cap), neg / float(pos)) if (pos_weight_cap is not None and pos_weight_cap > 0.0) else 1.0
    )
    p0 = _clamp((pos * w_pos) / float(pos * w_pos + neg), 1e-4, 1.0 - 1e-4)
    base_score = round(math.log(p0 / (1.0 - p0)), 6)
    raw_scores = [base_score] * n
    all_idx = list(range(n))
    trees: list[TreeNode] = []

    for _ in range(max(1, n_estimators)):
        grads: list[float] = []
        hess: list[float] = []
        for i in range(n):
            p = _sigmoid(raw_scores[i])
            w = w_pos if ys[i] > 0 else 1.0
            grads.append(w * (p - float(ys[i])))
            hess.append(w * max(p * (1.0 - p), 1e-4))
        tree = _fit_regression_tree(
            xs,
            grads,
            hess,
            all_idx,
            depth=0,
            max_depth=max_depth,
            l2_reg=l2_reg,
            min_child_weight=min_child_weight,
            min_split_gain=min_split_gain,
        )
        trees.append(tree)
        for i in range(n):
            raw_scores[i] += learning_rate * eval_tree(tree, xs[i])

    return GBDTHead(
        domain=domain,
        base_score=base_score,
        learning_rate=round(learning_rate, 6),
        threshold=round(threshold, 6),
        trees=tuple(trees),
    )


def train_gbdt_ensemble(
    samples: Sequence[Mapping[str, Any]],
    *,
    domains: Sequence[str] = CANDIDATE_DOMAINS,
    n_estimators: int = 12,
    max_depth: int = 3,
    learning_rate: float = 0.25,
    l2_reg: float = 1.0,
    min_child_weight: float = 0.5,
    threshold: float = 0.5,
    pos_weight_cap: float | None = None,
    per_domain_thresholds: Mapping[str, float] | None = None,
) -> dict[str, GBDTHead]:
    """Train one pure-Python GBDT head per candidate Eva domain."""
    xs = [_sample_feature_vector(s) for s in samples]
    heads: dict[str, GBDTHead] = {}
    for dom in domains:
        ys = [int(s.get("labels", {}).get(dom, 0)) for s in samples]
        dom_thresh = (
            float(per_domain_thresholds[dom]) if (per_domain_thresholds and dom in per_domain_thresholds) else threshold
        )
        heads[dom] = train_gbdt_head(
            dom,
            xs,
            ys,
            n_estimators=n_estimators,
            max_depth=max_depth,
            learning_rate=learning_rate,
            l2_reg=l2_reg,
            min_child_weight=min_child_weight,
            threshold=dom_thresh,
            pos_weight_cap=pos_weight_cap,
        )
    return heads


# ---------------------------------------------------------------------------
# Regularized Logistic Linear Baseline (pure Python)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LinearHead:
    domain: str
    bias: float
    weights: tuple[float, ...]
    means: tuple[float, ...]
    stds: tuple[float, ...]
    threshold: float

    def predict_proba(self, x: Sequence[float]) -> float:
        z = self.bias
        for i, w in enumerate(self.weights):
            xi = (x[i] - self.means[i]) / self.stds[i]
            z += w * xi
        return _sigmoid(z)

    def predict(self, x: Sequence[float]) -> int:
        return 1 if self.predict_proba(x) >= self.threshold else 0


def train_linear_baseline(
    samples: Sequence[Mapping[str, Any]],
    *,
    domains: Sequence[str] = CANDIDATE_DOMAINS,
    lr: float = 0.25,
    l2_reg: float = 0.05,
    epochs: int = 120,
    threshold: float = 0.5,
    pos_weight_cap: float | None = None,
) -> dict[str, LinearHead]:
    """Train L2-regularized logistic linear heads over standardized CIL features."""
    xs = [_sample_feature_vector(s) for s in samples]
    n = len(xs)
    d_len = len(CIL_FUNCTION_FEATURE_NAMES)
    if n == 0:
        zeros = tuple(0.0 for _ in range(d_len))
        ones = tuple(1.0 for _ in range(d_len))
        return {dom: LinearHead(dom, -3.0, zeros, zeros, ones, threshold) for dom in domains}

    means = [sum(row[j] for row in xs) / float(n) for j in range(d_len)]
    stds: list[float] = []
    for j in range(d_len):
        var = sum((row[j] - means[j]) ** 2 for row in xs) / float(n)
        s = math.sqrt(var)
        stds.append(s if s > 1e-8 else 1.0)
    z_xs = [[(row[j] - means[j]) / stds[j] for j in range(d_len)] for row in xs]

    heads: dict[str, LinearHead] = {}
    for dom in domains:
        ys = [int(s.get("labels", {}).get(dom, 0)) for s in samples]
        pos = sum(1 for y in ys if y > 0)
        if pos == 0:
            heads[dom] = LinearHead(dom, -4.0, tuple(0.0 for _ in range(d_len)), tuple(means), tuple(stds), threshold)
            continue
        if pos == n:
            heads[dom] = LinearHead(dom, 4.0, tuple(0.0 for _ in range(d_len)), tuple(means), tuple(stds), threshold)
            continue

        neg = n - pos
        w_pos = (
            min(float(pos_weight_cap), neg / float(pos))
            if (pos_weight_cap is not None and pos_weight_cap > 0.0)
            else 1.0
        )
        w_sum = pos * w_pos + neg
        p0 = _clamp((pos * w_pos) / float(w_sum), 1e-4, 1.0 - 1e-4)
        weights = [0.0] * d_len
        bias = math.log(p0 / (1.0 - p0))
        inv_w = 1.0 / float(w_sum)
        for _ in range(max(1, epochs)):
            grad_w = [0.0] * d_len
            grad_b = 0.0
            for i in range(n):
                score = bias + sum(weights[j] * z_xs[i][j] for j in range(d_len))
                w = w_pos if ys[i] > 0 else 1.0
                err = w * (_sigmoid(score) - float(ys[i]))
                grad_b += err
                row = z_xs[i]
                for j in range(d_len):
                    grad_w[j] += err * row[j]
            bias -= lr * (grad_b * inv_w)
            for j in range(d_len):
                weights[j] -= lr * (grad_w[j] * inv_w + l2_reg * weights[j])

        heads[dom] = LinearHead(
            domain=dom,
            bias=round(bias, 6),
            weights=tuple(round(w, 6) for w in weights),
            means=tuple(round(m, 6) for m in means),
            stds=tuple(round(s, 6) for s in stds),
            threshold=round(threshold, 6),
        )
    return heads


# ---------------------------------------------------------------------------
# Multi-label Metrics & Cross-Project Evaluation
# ---------------------------------------------------------------------------


def evaluate_multilabel_predictions(
    y_true_by_domain: Mapping[str, Sequence[int]],
    y_pred_by_domain: Mapping[str, Sequence[int]],
    *,
    y_prob_by_domain: Mapping[str, Sequence[float]] | None = None,
) -> dict[str, Any]:
    """Compute per-domain, macro-F1, micro-F1, and optional ROC-AUC metrics."""
    per_domain: dict[str, dict[str, Any]] = {}
    tot_tp = tot_fp = tot_fn = tot_tn = 0
    f1_active: list[float] = []
    auc_active: list[float] = []

    for dom in sorted(y_true_by_domain.keys()):
        yt = list(y_true_by_domain[dom])
        yp = list(y_pred_by_domain[dom])
        tp = sum(1 for a, b in zip(yt, yp, strict=True) if a == 1 and b == 1)
        fp = sum(1 for a, b in zip(yt, yp, strict=True) if a == 0 and b == 1)
        fn = sum(1 for a, b in zip(yt, yp, strict=True) if a == 1 and b == 0)
        tn = sum(1 for a, b in zip(yt, yp, strict=True) if a == 0 and b == 0)
        tot_tp += tp
        tot_fp += fp
        tot_fn += fn
        tot_tn += tn
        prec = tp / float(tp + fp) if (tp + fp) > 0 else 0.0
        rec = tp / float(tp + fn) if (tp + fn) > 0 else 0.0
        f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
        acc = (tp + tn) / float(len(yt)) if yt else 1.0
        support = tp + fn
        if support > 0:
            f1_active.append(f1)
        dom_auc: float | None = None
        if y_prob_by_domain is not None and dom in y_prob_by_domain:
            dom_auc = compute_roc_auc(yt, y_prob_by_domain[dom])
            if dom_auc is not None:
                auc_active.append(dom_auc)
        entry: dict[str, Any] = {
            "tp": tp,
            "fp": fp,
            "fn": fn,
            "tn": tn,
            "support": support,
            "precision": round(prec, 4),
            "recall": round(rec, 4),
            "f1": round(f1, 4),
            "accuracy": round(acc, 4),
        }
        if y_prob_by_domain is not None:
            entry["roc_auc"] = dom_auc
        per_domain[dom] = entry

    micro_prec = tot_tp / float(tot_tp + tot_fp) if (tot_tp + tot_fp) > 0 else 0.0
    micro_rec = tot_tp / float(tot_tp + tot_fn) if (tot_tp + tot_fn) > 0 else 0.0
    micro_f1 = (2.0 * micro_prec * micro_rec / (micro_prec + micro_rec)) if (micro_prec + micro_rec) > 0 else 0.0
    macro_f1 = sum(f1_active) / float(len(f1_active)) if f1_active else 0.0
    out: dict[str, Any] = {
        "micro_precision": round(micro_prec, 4),
        "micro_recall": round(micro_rec, 4),
        "micro_f1": round(micro_f1, 4),
        "macro_f1_active_domains": round(macro_f1, 4),
        "per_domain": per_domain,
    }
    if y_prob_by_domain is not None:
        out["macro_roc_auc_active_domains"] = round(sum(auc_active) / float(len(auc_active)), 4) if auc_active else None
    return out


def evaluate_cross_project(
    samples: Sequence[Mapping[str, Any]],
    *,
    domains: Sequence[str] = CANDIDATE_DOMAINS,
    n_folds: int = 5,
    seed: int = 42,
    n_estimators: int = 12,
    max_depth: int = 3,
    learning_rate: float = 0.25,
    l2_reg: float = 1.0,
    min_child_weight: float = 0.5,
    pos_weight_cap: float | None = None,
    calibrate_thresholds: bool = False,
) -> dict[str, Any]:
    """Run strict cross-project K-fold CV comparing GBDT vs regularized linear."""
    folds = cross_project_kfold_splits(samples, n_folds=n_folds, seed=seed)
    y_true: dict[str, list[int]] = {d: [] for d in domains}
    y_prob_gbdt: dict[str, list[float]] = {d: [] for d in domains}
    y_prob_lin: dict[str, list[float]] = {d: [] for d in domains}
    y_pred_gbdt: dict[str, list[int]] = {d: [] for d in domains}
    y_pred_lin: dict[str, list[int]] = {d: [] for d in domains}
    fold_summaries: list[dict[str, Any]] = []

    for fold_idx, (train_part, test_part) in enumerate(folds):
        train_projs = sorted({_sample_project_key(s) for s in train_part})
        test_projs = sorted({_sample_project_key(s) for s in test_part})
        assert set(train_projs).isdisjoint(set(test_projs)), "Project leakage detected!"

        gbdt = train_gbdt_ensemble(
            train_part,
            domains=domains,
            n_estimators=n_estimators,
            max_depth=max_depth,
            learning_rate=learning_rate,
            l2_reg=l2_reg,
            min_child_weight=min_child_weight,
            pos_weight_cap=pos_weight_cap,
        )
        linear = train_linear_baseline(train_part, domains=domains, pos_weight_cap=pos_weight_cap)

        for s in test_part:
            vec = _sample_feature_vector(s)
            lbls = s.get("labels", {})
            for dom in domains:
                y_true[dom].append(int(lbls.get(dom, 0)))
                pg = gbdt[dom].predict_proba(vec)
                pl = linear[dom].predict_proba(vec)
                y_prob_gbdt[dom].append(pg)
                y_prob_lin[dom].append(pl)
                y_pred_gbdt[dom].append(1 if pg >= gbdt[dom].threshold else 0)
                y_pred_lin[dom].append(1 if pl >= linear[dom].threshold else 0)

        fold_summaries.append(
            {
                "fold": fold_idx,
                "train_projects": train_projs,
                "test_projects": test_projs,
                "train_samples": len(train_part),
                "test_samples": len(test_part),
            }
        )

    calibrated_gbdt_thresholds: dict[str, float] = {}
    calibrated_lin_thresholds: dict[str, float] = {}
    if calibrate_thresholds:
        for dom in domains:
            beta = DEFAULT_DOMAIN_FBETA.get(dom, 1.5)
            max_fpr = DEFAULT_DOMAIN_FPR_CAPS.get(dom, 0.05)
            th_g = calibrate_probability_threshold(y_true[dom], y_prob_gbdt[dom], beta=beta, max_fpr=max_fpr)
            th_l = calibrate_probability_threshold(y_true[dom], y_prob_lin[dom], beta=beta, max_fpr=max_fpr)
            calibrated_gbdt_thresholds[dom] = th_g
            calibrated_lin_thresholds[dom] = th_l
            y_pred_gbdt[dom] = [1 if p >= th_g else 0 for p in y_prob_gbdt[dom]]
            y_pred_lin[dom] = [1 if p >= th_l else 0 for p in y_prob_lin[dom]]

    report: dict[str, Any] = {
        "schema_version": "1.0",
        "kind": "cil_heuristics_cv_report",
        "n_folds": len(folds),
        "seed": seed,
        "pos_weight_cap": pos_weight_cap,
        "calibrate_thresholds": calibrate_thresholds,
        "folds": fold_summaries,
        "gbdt": evaluate_multilabel_predictions(y_true, y_pred_gbdt, y_prob_by_domain=y_prob_gbdt),
        "linear_baseline": evaluate_multilabel_predictions(y_true, y_pred_lin, y_prob_by_domain=y_prob_lin),
    }
    if calibrate_thresholds:
        report["calibrated_gbdt_thresholds"] = calibrated_gbdt_thresholds
        report["calibrated_linear_thresholds"] = calibrated_lin_thresholds
    return report


# ---------------------------------------------------------------------------
# Deterministic Static OCaml Code Generator for heuristic_model.ml
# ---------------------------------------------------------------------------


def _ocaml_float(val: float) -> str:
    if not math.isfinite(val):
        val = 0.0
    if abs(val) < 1e-9:
        val = 0.0
    s = f"{val:.6f}".rstrip("0")
    if s.endswith("."):
        s += "0"
    if s == "-0.0":
        s = "0.0"
    return f"({s})" if s.startswith("-") else s


def _emit_ocaml_tree(node: TreeNode, indent: int) -> str:
    pad = " " * indent
    if isinstance(node, TreeLeaf):
        return f"{pad}Leaf {_ocaml_float(node.value)}"
    left_s = _emit_ocaml_tree(node.left, indent + 2)
    right_s = _emit_ocaml_tree(node.right, indent + 2)
    return f"{pad}Split ({node.feature_idx}, {_ocaml_float(node.threshold)},\n{left_s},\n{right_s})"


def emit_ocaml_gbdt_section(
    heads: Mapping[str, GBDTHead],
    *,
    model_version: str = "trained-v1",
) -> str:
    """Emit the deterministic pure-OCaml Tier 1 GBDT block for ``heuristic_model.ml``."""
    ordered_doms = [d for d in OCAML_PRIORITY_ORDER if d in heads] + [
        d for d in sorted(heads.keys()) if d not in OCAML_PRIORITY_ORDER
    ]
    lines: list[str] = [
        BEGIN_MARKER,
        "(* Auto-generated by realworld-benchmark/train_heuristics.py.",
        "   Zero external runtime dependencies; feature indices match",
        "   Cil_features.function_feature_names. *)",
        f'let tier1_model_version : string = "{model_version}"',
        "",
        "let tier1_gbdt_heads : gbdt_head array =",
        "  [|",
    ]
    for dom in ordered_doms:
        head = heads[dom]
        ctor = OCAML_DOMAIN_CONSTRUCTOR[dom]
        lines.extend(
            [
                "    {",
                f"      head_domain = {ctor};",
                f"      head_base_score = {_ocaml_float(head.base_score)};",
                f"      head_learning_rate = {_ocaml_float(head.learning_rate)};",
                f"      head_threshold = {_ocaml_float(head.threshold)};",
                "      head_trees =",
                "        [|",
            ]
        )
        for tree in head.trees:
            lines.append(_emit_ocaml_tree(tree, 10) + ";")
        lines.extend(
            [
                "        |];",
                "    };",
            ]
        )
    lines.extend(["  |]", END_MARKER])
    return "\n".join(lines) + "\n"


def splice_ocaml_model(
    heuristic_model_path: str | pathlib.Path,
    generated_section: str,
) -> pathlib.Path:
    """Replace the tagged Tier 1 GBDT section inside ``heuristic_model.ml``."""
    path = pathlib.Path(heuristic_model_path)
    src = path.read_text(encoding="utf-8")
    start = src.find(BEGIN_MARKER)
    end = src.find(END_MARKER)
    if start < 0 or end < 0 or end <= start:
        raise ValueError(f"Missing {BEGIN_MARKER} .. {END_MARKER} markers in {path}")
    end_after = end + len(END_MARKER)
    if end_after < len(src) and src[end_after] == "\n":
        end_after += 1
    updated = src[:start] + generated_section + src[end_after:]
    path.write_bytes(updated.replace("\r\n", "\n").encode("utf-8"))
    return path


def _dataset_version_tag(samples: Sequence[Mapping[str, Any]]) -> str:
    h = hashlib.sha256()
    for s in samples:
        h.update(str(s.get("target_id", "")).encode("utf-8"))
        h.update(b":")
        h.update(str(s.get("function_name", "")).encode("utf-8"))
        h.update(b"\n")
    return f"trained-{len(samples)}fn-{h.hexdigest()[:8]}"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Offline cross-project trainer and OCaml GBDT emitter for verified Eva heuristics."
    )
    parser.add_argument("--dataset", required=True, help="Input JSON dataset from export_training_dataset().")
    parser.add_argument("--report-out", default="", help="Optional JSON path for cross-project CV metrics.")
    parser.add_argument("--emit-ocaml", default="", help="Optional path to write standalone OCaml GBDT block.")
    parser.add_argument(
        "--splice-model",
        default="",
        help="Optional heuristic_model.ml path whose tagged Tier 1 section will be updated in place.",
    )
    parser.add_argument("--n-estimators", type=int, default=12)
    parser.add_argument("--max-depth", type=int, default=3)
    parser.add_argument("--learning-rate", type=float, default=0.25)
    parser.add_argument("--l2-reg", type=float, default=1.0)
    parser.add_argument("--min-child-weight", type=float, default=0.5)
    parser.add_argument("--pos-weight-cap", type=float, default=None)
    parser.add_argument("--calibrate-thresholds", action="store_true")
    parser.add_argument("--folds", type=int, default=5)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args(argv)

    dataset = load_training_dataset(args.dataset)
    samples = dataset["samples"]
    projects = group_samples_by_project(samples)

    cv_report: dict[str, Any] | None = None
    cal_thresholds: dict[str, float] | None = None
    if len(projects) >= 2:
        cv_report = evaluate_cross_project(
            samples,
            n_folds=args.folds,
            seed=args.seed,
            n_estimators=args.n_estimators,
            max_depth=args.max_depth,
            learning_rate=args.learning_rate,
            l2_reg=args.l2_reg,
            min_child_weight=args.min_child_weight,
            pos_weight_cap=args.pos_weight_cap,
            calibrate_thresholds=args.calibrate_thresholds,
        )
        if args.calibrate_thresholds:
            cal_thresholds = dict(cv_report.get("calibrated_gbdt_thresholds", {}))
        if args.report_out:
            out_p = pathlib.Path(args.report_out)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_bytes((json.dumps(cv_report, indent=2) + "\n").encode("utf-8"))

    heads = train_gbdt_ensemble(
        samples,
        n_estimators=args.n_estimators,
        max_depth=args.max_depth,
        learning_rate=args.learning_rate,
        l2_reg=args.l2_reg,
        min_child_weight=args.min_child_weight,
        pos_weight_cap=args.pos_weight_cap,
        per_domain_thresholds=cal_thresholds,
    )
    ocaml_block = emit_ocaml_gbdt_section(heads, model_version=_dataset_version_tag(samples))

    if args.emit_ocaml:
        emit_p = pathlib.Path(args.emit_ocaml)
        emit_p.parent.mkdir(parents=True, exist_ok=True)
        emit_p.write_bytes(ocaml_block.replace("\r\n", "\n").encode("utf-8"))

    if args.splice_model:
        splice_ocaml_model(args.splice_model, ocaml_block)

    summary = {
        "samples": len(samples),
        "projects": len(projects),
        "cv_gbdt_micro_f1": cv_report["gbdt"]["micro_f1"] if cv_report else None,
        "cv_gbdt_macro_auc": cv_report["gbdt"].get("macro_roc_auc_active_domains") if cv_report else None,
        "cv_linear_micro_f1": cv_report["linear_baseline"]["micro_f1"] if cv_report else None,
        "cv_linear_macro_auc": cv_report["linear_baseline"].get("macro_roc_auc_active_domains") if cv_report else None,
        "calibrated_thresholds": cal_thresholds,
    }
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
