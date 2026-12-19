#!/usr/bin/env python3
"""Offline cross-project GBDT and regularized linear baseline trainer with
cost-penalized threshold calibration, joint domain-conditioned partitioning
heads, and deterministic static OCaml code generation for ``heuristic_model.ml``.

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

from domain_heuristics import CANDIDATE_DOMAINS

CIL_FUNCTION_FEATURE_NAMES_V1: tuple[str, ...] = (
    "stmt_count",
    "cyclomatic_complexity",
    "loop_count",
    "max_loop_nesting_depth",
    "array_subscripts_1d",
    "array_subscripts_multid",
    "struct_union_copies",
    "ptr_arith_count",
    "ptr_deref_count",
    "ptr_density",
    "affine_iv_candidates",
    "bitwise_op_count",
    "bitwise_density",
    "float_op_count",
    "global_read_count",
    "global_write_count",
    "callgraph_fan_in",
    "callgraph_fan_out",
    "is_recursive",
    "has_indirect_call",
    "scalar_eq_assign_count",
    "relational_cond_count",
    "signed_int_op_count",
    "const_bounded_loops",
)

CIL_FUNCTION_FEATURE_NAMES_V2: tuple[str, ...] = (
    *CIL_FUNCTION_FEATURE_NAMES_V1,
    "max_loop_stmt_count",
    "max_loop_inner_branches",
    "unbounded_loop_count",
    "branch_count",
    "post_merge_deref_branches",
    "callgraph_depth_from_entry",
    "callgraph_transitive_callees",
    "estimated_cost_score",
)

PARTITIONING_BUCKET_VALUES: tuple[int, ...] = (0, 8, 16, 32)

# Exact order matching OCaml Heuristic_model.all_domains:
# [ Sign; Equality; Symbolic_locs; Taint; Octagon; Gauges; Bitwise; Multidim ]
JOINT_DOMAIN_CONDITION_ORDER: tuple[str, ...] = (
    "sign",
    "equality",
    "symbolic-locs",
    "taint",
    "octagon",
    "gauges",
    "bitwise",
    "multidim",
)

JOINT_FEATURE_DIM: int = len(CIL_FUNCTION_FEATURE_NAMES_V2) + len(JOINT_DOMAIN_CONDITION_ORDER)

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

# Tightened Phase 2 precision-weighted threshold calibration defaults.
# All beta <= 0.7 to prevent high-FP blowups (such as Phase 1 gauges=0.29 /
# equality=0.19 causing oscs_miniz timeout and oscs_microstrain slowdown).
DEFAULT_DOMAIN_FPR_CAPS: dict[str, float] = {
    "sign": 0.03,
    "equality": 0.015,
    "symbolic-locs": 0.025,
    "taint": 0.01,
    "octagon": 0.02,
    "gauges": 0.015,
    "bitwise": 0.03,
    "multidim": 0.01,
}

DEFAULT_DOMAIN_FBETA: dict[str, float] = {
    "sign": 0.7,
    "equality": 0.55,
    "symbolic-locs": 0.65,
    "taint": 0.5,
    "octagon": 0.6,
    "gauges": 0.55,
    "bitwise": 0.7,
    "multidim": 0.5,
}

DEFAULT_DOMAIN_MIN_THRESHOLD: dict[str, float] = {
    "sign": 0.35,
    "equality": 0.40,
    "symbolic-locs": 0.35,
    "taint": 0.50,
    "octagon": 0.40,
    "gauges": 0.45,
    "bitwise": 0.35,
    "multidim": 0.45,
}

DOMAIN_FP_COST_MULTIPLIER: dict[str, float] = {
    "sign": 1.0,
    "equality": 1.6,
    "symbolic-locs": 1.2,
    "taint": 1.2,
    "octagon": 1.8,
    "gauges": 2.0,
    "bitwise": 1.0,
    "multidim": 2.5,
}

_FEAT_IDX: dict[str, int] = {name: i for i, name in enumerate(CIL_FUNCTION_FEATURE_NAMES_V2)}

# Common complexity, control-flow, and callgraph gating features allowed for
# every domain (so trees can gate expensive domains off complex/unreachable
# functions without memorizing unrelated arithmetic features).
COMMON_GATING_FEATURES: tuple[str, ...] = (
    "stmt_count",
    "cyclomatic_complexity",
    "loop_count",
    "max_loop_nesting_depth",
    "callgraph_fan_in",
    "callgraph_fan_out",
    "is_recursive",
    "has_indirect_call",
    "max_loop_stmt_count",
    "max_loop_inner_branches",
    "unbounded_loop_count",
    "branch_count",
    "callgraph_depth_from_entry",
    "callgraph_transitive_callees",
    "estimated_cost_score",
)

# Explicit per-domain semantic feature allowlists preventing corpus-artifact
# memorization (e.g. multidim splitting on float_op_count or gauges splitting
# on bitwise_op_count).
DOMAIN_ALLOWED_FEATURES: dict[str, tuple[str, ...]] = {
    "multidim": (
        *COMMON_GATING_FEATURES,
        "array_subscripts_1d",
        "array_subscripts_multid",
        "struct_union_copies",
        "ptr_arith_count",
        "ptr_deref_count",
        "ptr_density",
        "affine_iv_candidates",
        "const_bounded_loops",
        "global_read_count",
        "global_write_count",
    ),
    "gauges": (
        *COMMON_GATING_FEATURES,
        "affine_iv_candidates",
        "const_bounded_loops",
        "array_subscripts_1d",
        "array_subscripts_multid",
        "ptr_arith_count",
        "ptr_deref_count",
        "ptr_density",
        "signed_int_op_count",
        "relational_cond_count",
    ),
    "bitwise": (
        *COMMON_GATING_FEATURES,
        "bitwise_op_count",
        "bitwise_density",
        "array_subscripts_1d",
        "ptr_deref_count",
        "scalar_eq_assign_count",
        "relational_cond_count",
    ),
    "equality": (
        *COMMON_GATING_FEATURES,
        "scalar_eq_assign_count",
        "relational_cond_count",
        "ptr_deref_count",
        "ptr_density",
        "array_subscripts_1d",
        "global_read_count",
        "global_write_count",
        "post_merge_deref_branches",
    ),
    "symbolic-locs": (
        *COMMON_GATING_FEATURES,
        "ptr_arith_count",
        "ptr_deref_count",
        "ptr_density",
        "array_subscripts_1d",
        "array_subscripts_multid",
        "struct_union_copies",
        "global_read_count",
        "global_write_count",
        "post_merge_deref_branches",
        "scalar_eq_assign_count",
    ),
    "octagon": (
        *COMMON_GATING_FEATURES,
        "relational_cond_count",
        "signed_int_op_count",
        "affine_iv_candidates",
        "const_bounded_loops",
        "scalar_eq_assign_count",
        "array_subscripts_1d",
        "ptr_arith_count",
    ),
    "sign": (
        *COMMON_GATING_FEATURES,
        "signed_int_op_count",
        "relational_cond_count",
        "scalar_eq_assign_count",
        "affine_iv_candidates",
        "array_subscripts_1d",
        "const_bounded_loops",
    ),
    "taint": (
        *COMMON_GATING_FEATURES,
        "global_read_count",
        "global_write_count",
        "ptr_deref_count",
        "ptr_density",
        "post_merge_deref_branches",
        "array_subscripts_1d",
        "scalar_eq_assign_count",
    ),
}


def allowed_feature_indices_for_domain(domain: str, n_features: int = 32) -> tuple[int, ...]:
    """Return sorted allowed feature indices for ``domain`` (or all features if unknown)."""
    names = DOMAIN_ALLOWED_FEATURES.get(domain)
    if names is None:
        return tuple(range(n_features))
    return tuple(sorted({_FEAT_IDX[name] for name in names if name in _FEAT_IDX and _FEAT_IDX[name] < n_features}))


def collect_tree_feature_indices(node: TreeNode) -> set[int]:
    """Return the set of all feature indices referenced by splits in ``node``."""
    out: set[int] = set()
    stack: list[TreeNode] = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, TreeSplit):
            out.add(cur.feature_idx)
            stack.append(cur.left)
            stack.append(cur.right)
    return out


def collect_head_feature_indices(head: GBDTHead) -> set[int]:
    """Return all feature indices referenced across all trees in ``head``."""
    out: set[int] = set()
    for tree in head.trees:
        out.update(collect_tree_feature_indices(tree))
    return out


def _sigmoid(x: float) -> float:
    if x >= 35.0:
        return 1.0
    if x <= -35.0:
        return 0.0
    return 1.0 / (1.0 + math.exp(-x))


def _clamp(x: float, lo: float, hi: float) -> float:
    return max(lo, min(hi, x))


def compute_estimated_cost_score(
    stmt_count: float,
    max_loop_nesting_depth: float,
    loop_count: float,
    cyclomatic_complexity: float,
) -> float:
    """Deterministic static complexity/cost proxy matching ``cil_features.ml``."""
    return stmt_count * (1.0 + 0.5 * max_loop_nesting_depth) + 10.0 * loop_count + 2.0 * cyclomatic_complexity


def _sample_project_key(sample: Mapping[str, Any]) -> str:
    for key in ("project_id", "target", "target_id"):
        val = str(sample.get(key, "")).strip()
        if val:
            return val
    return "unknown_project"


def _derive_v2_tail(
    base24: Sequence[float],
    sample: Mapping[str, Any],
) -> list[float]:
    """Derive indices 24..31 deterministically from v2 features or v1 metadata."""
    raw_feats = sample.get("features", {})
    loops = sample.get("loops", ())
    branches = sample.get("branches", ())

    stmt_count = float(base24[0])
    cyc = float(base24[1])
    loop_count = float(base24[2])
    max_depth = float(base24[3])
    const_bounded = float(base24[23])

    if "max_loop_stmt_count" in raw_feats:
        max_loop_stmts = float(raw_feats["max_loop_stmt_count"])
    elif isinstance(loops, Sequence) and loops:
        max_loop_stmts = float(
            max(
                (float(lp.get("stmt_count", lp.get("lp_stmt_count", 0.0))) for lp in loops if isinstance(lp, Mapping)),
                default=0.0,
            )
        )
    else:
        max_loop_stmts = 0.0

    if "max_loop_inner_branches" in raw_feats:
        max_loop_inner_br = float(raw_feats["max_loop_inner_branches"])
    elif isinstance(loops, Sequence) and loops:
        max_loop_inner_br = float(
            max(
                (
                    float(lp.get("inner_branch_count", lp.get("lp_inner_branch_count", 0.0)))
                    for lp in loops
                    if isinstance(lp, Mapping)
                ),
                default=0.0,
            )
        )
    else:
        max_loop_inner_br = 0.0

    if "unbounded_loop_count" in raw_feats:
        unbounded_loops = float(raw_feats["unbounded_loop_count"])
    elif isinstance(loops, Sequence) and loops:
        unbounded_loops = float(
            sum(
                1
                for lp in loops
                if isinstance(lp, Mapping)
                and bool(lp.get("is_natural", lp.get("lp_is_natural", True)))
                and not bool(lp.get("static_bound_detectable", lp.get("lp_static_bound_detectable", False)))
            )
        )
    else:
        unbounded_loops = max(0.0, loop_count - const_bounded)

    if "branch_count" in raw_feats:
        branch_count = float(raw_feats["branch_count"])
    elif isinstance(branches, Sequence):
        branch_count = float(len(branches))
    else:
        branch_count = 0.0

    if "post_merge_deref_branches" in raw_feats:
        post_merge_deref_br = float(raw_feats["post_merge_deref_branches"])
    elif isinstance(branches, Sequence) and branches:
        post_merge_deref_br = float(
            sum(
                1
                for br in branches
                if isinstance(br, Mapping)
                and float(br.get("post_merge_derefs", br.get("br_post_merge_derefs", 0.0))) >= 2.0
            )
        )
    else:
        post_merge_deref_br = 0.0

    cg_depth = float(raw_feats.get("callgraph_depth_from_entry", 0.0))
    cg_trans = float(raw_feats.get("callgraph_transitive_callees", 0.0))

    if "estimated_cost_score" in raw_feats:
        cost_score = float(raw_feats["estimated_cost_score"])
    else:
        cost_score = compute_estimated_cost_score(stmt_count, max_depth, loop_count, cyc)

    return [
        max_loop_stmts,
        max_loop_inner_br,
        unbounded_loops,
        branch_count,
        post_merge_deref_br,
        cg_depth,
        cg_trans,
        cost_score,
    ]


def _sample_feature_vector(sample: Mapping[str, Any], *, feature_dim: int = 32) -> list[float]:
    """Extract a canonical 32-feature (v2) or 24-feature (v1) vector from a sample."""
    if feature_dim not in (24, 32):
        raise ValueError(f"Unsupported feature_dim: {feature_dim}")

    if "feature_vector" in sample:
        vec = [float(v) for v in sample["feature_vector"]]
        n = len(vec)
        if n == 32:
            return vec if feature_dim == 32 else vec[:24]
        if n == 24:
            if feature_dim == 24:
                return vec
            return vec + _derive_v2_tail(vec, sample)
        raise ValueError(f"Expected 24 or 32 features, got {n}")

    raw = sample.get("features", {})
    base24 = [float(raw.get(name, 0.0)) for name in CIL_FUNCTION_FEATURE_NAMES_V1]
    if feature_dim == 24:
        return base24
    return base24 + _derive_v2_tail(base24, sample)


def detect_dataset_feature_schema(dataset: Mapping[str, Any]) -> str:
    """Return ``'2.0'`` or ``'1.0'`` based on ``feature_names`` / ``schema_version``."""
    fnames = tuple(dataset.get("feature_names", ()))
    if fnames == CIL_FUNCTION_FEATURE_NAMES_V2:
        return "2.0"
    if fnames == CIL_FUNCTION_FEATURE_NAMES_V1:
        return "1.0"
    ver = str(dataset.get("schema_version", "1.0"))
    return "2.0" if ver.startswith("2.") else "1.0"


def load_dataset(path: str | pathlib.Path) -> dict[str, Any]:
    """Load and validate either a v1 (24-feature) or v2 (32-feature) dataset JSON."""
    data: dict[str, Any] = json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    if data.get("kind") != "cil_heuristics_dataset":
        raise ValueError(f"Unexpected dataset kind: {data.get('kind')!r}")
    fnames = tuple(data.get("feature_names", ()))
    if fnames not in (CIL_FUNCTION_FEATURE_NAMES_V1, CIL_FUNCTION_FEATURE_NAMES_V2):
        raise ValueError(
            f"Dataset feature_names ({len(fnames)} entries) match neither v1 (24) nor v2 (32) canonical schema"
        )
    return data


def build_joint_feature_vector(
    cil_vec32: Sequence[float],
    domain_bits: Mapping[str, int] | Sequence[int | float],
) -> list[float]:
    """Build the 40-element joint vector ``[32 CIL features; 8 domain bits]``.

    The trailing 8 bits follow ``JOINT_DOMAIN_CONDITION_ORDER`` (identical to
    OCaml ``Heuristic_model.all_domains``:
    ``sign, equality, symbolic-locs, taint, octagon, gauges, bitwise, multidim``).
    """
    if len(cil_vec32) != len(CIL_FUNCTION_FEATURE_NAMES_V2):
        raise ValueError(f"Expected {len(CIL_FUNCTION_FEATURE_NAMES_V2)} CIL features, got {len(cil_vec32)}")
    if isinstance(domain_bits, Mapping):
        bits = [1.0 if int(domain_bits.get(dom, 0)) > 0 else 0.0 for dom in JOINT_DOMAIN_CONDITION_ORDER]
    else:
        if len(domain_bits) != len(JOINT_DOMAIN_CONDITION_ORDER):
            raise ValueError(f"Expected {len(JOINT_DOMAIN_CONDITION_ORDER)} domain bits, got {len(domain_bits)}")
        bits = [1.0 if float(b) > 0.0 else 0.0 for b in domain_bits]
    return [float(v) for v in cil_vec32] + bits


def normalize_bucket_index(raw_val: Any, *, classes: Sequence[int] = PARTITIONING_BUCKET_VALUES) -> int:
    """Map either a bucket index ``0..3`` or raw value ``{0, 8, 16, 32}`` to ``0..len(classes)-1``."""
    val = int(raw_val)
    n_classes = len(classes)
    if 0 <= val < n_classes:
        return val
    for idx, cls_val in enumerate(classes):
        if val == cls_val:
            return idx
    if val <= 0:
        return 0
    best_idx = 0
    best_dist = abs(val - classes[0])
    for idx in range(1, n_classes):
        dist = abs(val - classes[idx])
        if dist < best_dist:
            best_dist = dist
            best_idx = idx
    return best_idx


# ---------------------------------------------------------------------------
# High-Cost / Timeout-Prone Function Cost Model
# ---------------------------------------------------------------------------


def is_high_cost_sample(sample_or_vec: Mapping[str, Any] | Sequence[float]) -> bool:
    """Identify complex or timeout-prone functions (e.g. tinfl_decompress, microstrain::main).

    Evaluates per-function complexity features (and explicit ``timeout_prone``
    annotations) rather than whole-target wall time so tiny helper functions inside
    large targets are not falsely penalized as timeout risks.
    """
    if isinstance(sample_or_vec, Mapping):
        if bool(sample_or_vec.get("timeout_prone", False)):
            return True
        vec = _sample_feature_vector(sample_or_vec, feature_dim=32)
    else:
        vec = [float(v) for v in sample_or_vec]
    stmt_count = vec[0] if len(vec) > 0 else 0.0
    cyc = vec[1] if len(vec) > 1 else 0.0
    loop_count = vec[2] if len(vec) > 2 else 0.0
    max_depth = vec[3] if len(vec) > 3 else 0.0
    fan_out = vec[17] if len(vec) > 17 else 0.0
    cost_score = (
        vec[31]
        if len(vec) > 31 and vec[31] > 0.0
        else compute_estimated_cost_score(stmt_count, max_depth, loop_count, cyc)
    )
    return (
        cost_score >= 400.0
        or stmt_count >= 250.0
        or loop_count >= 15.0
        or cyc >= 45.0
        or max_depth >= 4.0
        or fan_out >= 30.0
    )


def compute_sample_fp_cost(
    sample_or_vec: Mapping[str, Any] | Sequence[float],
    domain: str = "gauges",
) -> float:
    """Compute false-positive cost weight for threshold calibration and utility accounting.

    Normal low-complexity functions incur cost ~0.5..1.5, whereas high-cost or
    timeout-prone functions (such as ``tinfl_decompress`` or ``microstrain::main``)
    incur 10x..25x higher FP cost weighted by domain expense.
    """
    timeout_prone = False
    if isinstance(sample_or_vec, Mapping):
        timeout_prone = bool(sample_or_vec.get("timeout_prone", False))
        vec = _sample_feature_vector(sample_or_vec, feature_dim=32)
    else:
        vec = [float(v) for v in sample_or_vec]

    stmt_count = vec[0] if len(vec) > 0 else 0.0
    cyc = vec[1] if len(vec) > 1 else 0.0
    loop_count = vec[2] if len(vec) > 2 else 0.0
    max_depth = vec[3] if len(vec) > 3 else 0.0
    cost_score = (
        vec[31]
        if len(vec) > 31 and vec[31] > 0.0
        else compute_estimated_cost_score(stmt_count, max_depth, loop_count, cyc)
    )

    weight = 0.5 + 0.3 * math.log1p(max(0.0, cost_score) / 100.0)
    if is_high_cost_sample(sample_or_vec):
        high_mult = 5.0 + min(10.0, max(0.0, cost_score) / 400.0)
        if timeout_prone:
            high_mult *= 1.5
        weight *= high_mult

    weight *= DOMAIN_FP_COST_MULTIPLIER.get(domain, 1.0)
    return round(min(weight, 40.0), 4)


def compute_cost_penalized_utility(
    y_true: Sequence[int],
    y_pred: Sequence[int],
    fp_costs: Sequence[float] | None = None,
    *,
    tp_gain: float = 6.0,
    fp_penalty: float = 1.0,
) -> float:
    """Compute ``tp_gain * TP - fp_penalty * sum(fp_cost for FP)``."""
    costs = list(fp_costs) if fp_costs is not None else [1.0] * len(y_true)
    tp = 0
    weighted_fp = 0.0
    for yt, yp, c in zip(y_true, y_pred, costs, strict=True):
        if yt > 0 and yp > 0:
            tp += 1
        elif yt <= 0 and yp > 0:
            weighted_fp += float(c)
    return round(tp_gain * float(tp) - fp_penalty * weighted_fp, 4)


# ---------------------------------------------------------------------------
# Strict Cross-Project Splits (zero leakage across same C project)
# ---------------------------------------------------------------------------


def group_samples_by_project(
    samples: Sequence[Mapping[str, Any]],
) -> dict[str, list[dict[str, Any]]]:
    """Group dataset samples by ``project_id`` (falling back to ``target`` / ``target_id``)."""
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


def cross_project_kfold_index_splits(
    samples: Sequence[Mapping[str, Any]],
    *,
    n_folds: int = 5,
    seed: int = 42,
) -> list[tuple[list[int], list[int]]]:
    """Generate deterministic group-K-fold index splits matching ``cross_project_kfold_splits``."""
    groups: dict[str, list[int]] = {}
    for idx, s in enumerate(samples):
        groups.setdefault(_sample_project_key(s), []).append(idx)
    projects = sorted(groups.keys())
    if len(projects) < 2:
        raise ValueError("Cross-project K-fold requires at least 2 distinct projects")
    k = max(2, min(n_folds, len(projects)))

    rng = random.Random(seed)
    shuffled = list(projects)
    rng.shuffle(shuffled)

    buckets: list[list[str]] = [[] for _ in range(k)]
    for i, proj in enumerate(shuffled):
        buckets[i % k].append(proj)

    folds: list[tuple[list[int], list[int]]] = []
    for fold_idx in range(k):
        test_projs = set(buckets[fold_idx])
        train_idx: list[int] = []
        test_idx: list[int] = []
        for proj in projects:
            dest = test_idx if proj in test_projs else train_idx
            dest.extend(groups[proj])
        folds.append((train_idx, test_idx))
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


@dataclass(frozen=True)
class BinaryGBDTHead:
    """Domain-agnostic binary GBDT head matching OCaml ``binary_gbdt_head``."""

    base_score: float
    learning_rate: float
    threshold: float
    trees: tuple[TreeNode, ...]

    @property
    def is_trained(self) -> bool:
        return len(self.trees) > 0

    def predict_logit(self, x: Sequence[float]) -> float:
        raw = self.base_score
        for tree in self.trees:
            raw += self.learning_rate * eval_tree(tree, x)
        return raw

    def predict_proba(self, x: Sequence[float]) -> float:
        return _sigmoid(self.predict_logit(x))

    def predict(self, x: Sequence[float]) -> int:
        if not self.is_trained:
            return 0
        return 1 if self.predict_proba(x) >= self.threshold else 0


@dataclass(frozen=True)
class PartBucketHead:
    """One-vs-rest bucket head matching OCaml ``part_bucket_head``."""

    classes: tuple[int, ...] = PARTITIONING_BUCKET_VALUES
    heads: tuple[BinaryGBDTHead, ...] = ()

    @property
    def is_trained(self) -> bool:
        return len(self.heads) == len(self.classes) and len(self.heads) > 0

    def predict_proba_by_class(self, x: Sequence[float]) -> list[float]:
        if not self.is_trained:
            return []
        return [h.predict_proba(x) for h in self.heads]

    def predict_bucket_index(self, x: Sequence[float]) -> int | None:
        if not self.is_trained:
            return None
        probs = [h.predict_proba(x) for h in self.heads]
        meeting = [(probs[i], -i, i) for i, h in enumerate(self.heads) if probs[i] >= h.threshold]
        if meeting:
            meeting.sort(reverse=True)
            return meeting[0][2]
        best_idx = 0
        best_p = probs[0]
        for i in range(1, len(probs)):
            if probs[i] > best_p + 1e-12:
                best_p = probs[i]
                best_idx = i
        return best_idx

    def predict_bucket_value(self, x: Sequence[float]) -> int | None:
        idx = self.predict_bucket_index(x)
        if idx is None:
            return None
        return self.classes[idx]


@dataclass(frozen=True)
class JointPartitioningModel:
    """Container for the three joint domain-conditioned Tier 1 partitioning heads."""

    slevel_head: PartBucketHead
    unroll_head: PartBucketHead
    split_head: BinaryGBDTHead


def default_untrained_partitioning_model(learning_rate: float = 0.15) -> JointPartitioningModel:
    """Return clean empty/stub partitioning heads so OCaml falls back to Tier 0."""
    return JointPartitioningModel(
        slevel_head=PartBucketHead(classes=PARTITIONING_BUCKET_VALUES, heads=()),
        unroll_head=PartBucketHead(classes=PARTITIONING_BUCKET_VALUES, heads=()),
        split_head=BinaryGBDTHead(
            base_score=-4.0,
            learning_rate=round(learning_rate, 6),
            threshold=0.5,
            trees=(),
        ),
    )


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
    allowed_features: Sequence[int] | None = None,
) -> TreeNode:
    g_sum = sum(grads[i] for i in indices)
    h_sum = sum(hess[i] for i in indices)
    leaf_val = _clamp(-g_sum / (h_sum + l2_reg), -4.0, 4.0)

    if depth >= max_depth or len(indices) < 2 or h_sum <= min_child_weight:
        return TreeLeaf(round(leaf_val, 6))

    n_features = len(xs[0])
    feat_indices = (
        [f for f in allowed_features if 0 <= f < n_features]
        if allowed_features is not None
        else list(range(n_features))
    )
    parent_score = (g_sum * g_sum) / (h_sum + l2_reg)
    best_gain = min_split_gain
    best_feat = -1
    best_thresh = 0.0
    best_left: list[int] = []
    best_right: list[int] = []

    for f_idx in feat_indices:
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
        allowed_features=feat_indices,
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
        allowed_features=feat_indices,
    )
    return TreeSplit(best_feat, round(best_thresh, 6), left_node, right_node)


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
    beta: float = 0.6,
    max_fpr: float = 0.02,
    fp_costs: Sequence[float] | None = None,
    tp_gain: float = 6.0,
    fp_penalty: float = 1.0,
    min_threshold: float = 0.35,
) -> float:
    """Select the probability threshold maximizing cost-penalized utility and F-beta.

    Sweeps from high threshold (0.95) down to ``min_threshold`` so ties always
    prefer the stricter threshold, enforces ``FPR <= max_fpr``, weights false
    positives by ``fp_costs``, and rejects thresholds whose net cost-penalized
    utility ``tp_gain * TP - fp_penalty * weighted_FP`` is non-positive.
    """
    n_pos = sum(1 for y in y_true if y > 0)
    n_neg = len(y_true) - n_pos
    if n_pos == 0:
        return 0.5

    costs = [float(c) for c in fp_costs] if fp_costs is not None else [1.0] * len(y_true)
    if len(costs) != len(y_true):
        raise ValueError("fp_costs length must match y_true length")

    low_step = max(5, min(95, int(round(min_threshold * 100.0))))
    b2 = beta * beta
    best_pos_util_score = -1.0
    best_pos_util_thresh: float | None = None
    best_fallback_score = -1.0
    best_fallback_thresh: float | None = None

    for step in range(95, low_step - 1, -1):
        thresh = step / 100.0
        tp = 0
        fp = 0
        weighted_fp = 0.0
        for y, p, c in zip(y_true, y_prob, costs, strict=True):
            if p >= thresh:
                if y > 0:
                    tp += 1
                else:
                    fp += 1
                    weighted_fp += c
        if n_neg > 0 and (fp / float(n_neg)) > max_fpr + 1e-12:
            continue
        if tp == 0:
            continue
        w_prec = float(tp) / (float(tp) + weighted_fp) if (tp + weighted_fp) > 0.0 else 0.0
        rec = float(tp) / float(n_pos)
        denom = b2 * w_prec + rec
        w_fbeta = ((1.0 + b2) * w_prec * rec / denom) if denom > 0.0 else 0.0
        utility = tp_gain * float(tp) - fp_penalty * weighted_fp
        if utility > 0.0:
            combined = utility * w_fbeta
            if combined > best_pos_util_score + 1e-12:
                best_pos_util_score = combined
                best_pos_util_thresh = thresh
        elif w_fbeta > best_fallback_score + 1e-12:
            best_fallback_score = w_fbeta
            best_fallback_thresh = thresh

    if best_pos_util_thresh is not None:
        return round(best_pos_util_thresh, 4)
    if best_fallback_thresh is not None:
        return round(best_fallback_thresh, 4)
    return 0.85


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
    sample_neg_weights: Sequence[float] | None = None,
    allowed_features: Sequence[int] | None = None,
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

    neg_ws = [float(w) for w in sample_neg_weights] if sample_neg_weights is not None else [1.0] * n
    if len(neg_ws) != n:
        raise ValueError("sample_neg_weights length must match xs length")

    n_features = len(xs[0])
    resolved_allowed = (
        tuple(allowed_features)
        if allowed_features is not None
        else (allowed_feature_indices_for_domain(domain, n_features) if domain in DOMAIN_ALLOWED_FEATURES else None)
    )

    neg_weight_sum = sum(neg_ws[i] for i in range(n) if ys[i] <= 0)
    w_pos = (
        min(float(pos_weight_cap), neg_weight_sum / float(pos))
        if (pos_weight_cap is not None and pos_weight_cap > 0.0)
        else 1.0
    )
    p0 = _clamp((pos * w_pos) / float(pos * w_pos + neg_weight_sum), 1e-4, 1.0 - 1e-4)
    base_score = round(math.log(p0 / (1.0 - p0)), 6)
    raw_scores = [base_score] * n
    all_idx = list(range(n))
    trees: list[TreeNode] = []

    for _ in range(max(1, n_estimators)):
        grads: list[float] = []
        hess: list[float] = []
        for i in range(n):
            p = _sigmoid(raw_scores[i])
            w = w_pos if ys[i] > 0 else neg_ws[i]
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
            allowed_features=resolved_allowed,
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
    cost_weight_negatives: bool = False,
) -> dict[str, GBDTHead]:
    """Train one pure-Python GBDT head per candidate Eva domain."""
    xs = [_sample_feature_vector(s, feature_dim=32) for s in samples]
    heads: dict[str, GBDTHead] = {}
    for dom in domains:
        ys = [int(s.get("labels", {}).get(dom, 0)) for s in samples]
        dom_thresh = (
            float(per_domain_thresholds[dom]) if (per_domain_thresholds and dom in per_domain_thresholds) else threshold
        )
        neg_ws: list[float] | None = None
        if cost_weight_negatives:
            # Mild log-scaled training weight on high-cost negative samples so tree
            # splits separate complex timeout-prone functions from true positives.
            neg_ws = [1.0 + math.log1p(compute_sample_fp_cost(s, dom)) for s in samples]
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
            sample_neg_weights=neg_ws,
        )
    return heads


# ---------------------------------------------------------------------------
# Joint Domain-Conditioned Partitioning Heads (40-element vector)
# ---------------------------------------------------------------------------


def compute_oof_domain_predictions(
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
    per_domain_thresholds: Mapping[str, float] | None = None,
) -> list[dict[str, int]]:
    """Compute leakage-free out-of-fold predicted domain bits per sample.

    Uses strict cross-project K-fold grouping when >= 2 projects exist. When
    fewer than 2 projects exist, returns zero bits to prevent target leakage.
    """
    n = len(samples)
    oof: list[dict[str, int]] = [{d: 0 for d in domains} for _ in range(n)]
    groups = group_samples_by_project(samples)
    if len(groups) < 2:
        return oof

    idx_folds = cross_project_kfold_index_splits(samples, n_folds=n_folds, seed=seed)
    for train_idx, test_idx in idx_folds:
        train_part = [samples[i] for i in train_idx]
        gbdt = train_gbdt_ensemble(
            train_part,
            domains=domains,
            n_estimators=n_estimators,
            max_depth=max_depth,
            learning_rate=learning_rate,
            l2_reg=l2_reg,
            min_child_weight=min_child_weight,
            pos_weight_cap=pos_weight_cap,
            per_domain_thresholds=per_domain_thresholds,
        )
        for i in test_idx:
            vec = _sample_feature_vector(samples[i], feature_dim=32)
            oof[i] = {dom: gbdt[dom].predict(vec) for dom in domains}
    return oof


def train_part_bucket_head(
    xs_joint: Sequence[Sequence[float]],
    bucket_indices: Sequence[int],
    *,
    classes: Sequence[int] = PARTITIONING_BUCKET_VALUES,
    n_estimators: int = 10,
    max_depth: int = 3,
    learning_rate: float = 0.2,
    l2_reg: float = 1.5,
    min_child_weight: float = 1.0,
    pos_weight_cap: float | None = 4.0,
    min_positives: int = 2,
) -> PartBucketHead:
    """Train one-vs-rest binary GBDT heads for partitioning bucket selection."""
    cls_tuple = tuple(int(c) for c in classes)
    nonzero_pos = sum(1 for b in bucket_indices if b > 0)
    if len(xs_joint) < min_positives or nonzero_pos < min_positives:
        return PartBucketHead(classes=cls_tuple, heads=())

    heads: list[BinaryGBDTHead] = []
    for c_idx, cls_val in enumerate(cls_tuple):
        ys = [1 if b == c_idx else 0 for b in bucket_indices]
        trained = train_gbdt_head(
            f"bucket_{cls_val}",
            xs_joint,
            ys,
            n_estimators=n_estimators,
            max_depth=max_depth,
            learning_rate=learning_rate,
            l2_reg=l2_reg,
            min_child_weight=min_child_weight,
            threshold=0.5,
            pos_weight_cap=pos_weight_cap,
        )
        heads.append(
            BinaryGBDTHead(
                base_score=trained.base_score,
                learning_rate=trained.learning_rate,
                threshold=trained.threshold,
                trees=trained.trees,
            )
        )
    return PartBucketHead(classes=cls_tuple, heads=tuple(heads))


def train_split_head(
    xs_joint: Sequence[Sequence[float]],
    split_labels: Sequence[int],
    *,
    n_estimators: int = 10,
    max_depth: int = 3,
    learning_rate: float = 0.2,
    l2_reg: float = 1.5,
    min_child_weight: float = 1.0,
    pos_weight_cap: float | None = 4.0,
    min_positives: int = 2,
) -> BinaryGBDTHead:
    """Train the binary conditional-split GBDT head over 40-element joint vectors."""
    pos = sum(1 for y in split_labels if y > 0)
    if len(xs_joint) < min_positives or pos < min_positives:
        return BinaryGBDTHead(
            base_score=-4.0,
            learning_rate=round(learning_rate, 6),
            threshold=0.5,
            trees=(),
        )
    trained = train_gbdt_head(
        "split",
        xs_joint,
        split_labels,
        n_estimators=n_estimators,
        max_depth=max_depth,
        learning_rate=learning_rate,
        l2_reg=l2_reg,
        min_child_weight=min_child_weight,
        threshold=0.5,
        pos_weight_cap=pos_weight_cap,
    )
    return BinaryGBDTHead(
        base_score=trained.base_score,
        learning_rate=trained.learning_rate,
        threshold=trained.threshold,
        trees=trained.trees,
    )


def train_joint_partitioning_heads(
    samples: Sequence[Mapping[str, Any]],
    *,
    oof_domain_bits: Sequence[Mapping[str, int]] | None = None,
    n_folds: int = 5,
    seed: int = 42,
    n_estimators: int = 10,
    max_depth: int = 3,
    learning_rate: float = 0.2,
    l2_reg: float = 1.5,
    min_child_weight: float = 1.0,
    pos_weight_cap: float | None = 4.0,
    per_domain_thresholds: Mapping[str, float] | None = None,
    min_positives: int = 2,
) -> JointPartitioningModel:
    """Train ``slevel``, ``unroll``, and ``split`` heads conditioned on OOF domain bits."""
    labeled_indices = [
        i
        for i, s in enumerate(samples)
        if isinstance(s.get("partitioning_labels"), Mapping) and bool(s.get("partitioning_labels"))
    ]
    if not labeled_indices:
        return default_untrained_partitioning_model(learning_rate=learning_rate)

    if oof_domain_bits is None:
        dom_bits = compute_oof_domain_predictions(
            samples,
            n_folds=n_folds,
            seed=seed,
            n_estimators=n_estimators,
            max_depth=max_depth,
            learning_rate=learning_rate,
            l2_reg=l2_reg,
            min_child_weight=min_child_weight,
            pos_weight_cap=pos_weight_cap,
            per_domain_thresholds=per_domain_thresholds,
        )
    else:
        if len(oof_domain_bits) != len(samples):
            raise ValueError("oof_domain_bits length must match samples length")
        dom_bits = [dict(b) for b in oof_domain_bits]

    xs_joint: list[list[float]] = []
    slevel_ys: list[int] = []
    unroll_ys: list[int] = []
    split_ys: list[int] = []

    for idx in labeled_indices:
        s = samples[idx]
        pl = s["partitioning_labels"]
        vec32 = _sample_feature_vector(s, feature_dim=32)
        xs_joint.append(build_joint_feature_vector(vec32, dom_bits[idx]))
        slevel_ys.append(normalize_bucket_index(pl.get("slevel_bucket", 0)))
        unroll_ys.append(normalize_bucket_index(pl.get("unroll_bucket", 0)))
        split_ys.append(1 if int(pl.get("split_enabled", 0)) > 0 else 0)

    slevel_head = train_part_bucket_head(
        xs_joint,
        slevel_ys,
        classes=PARTITIONING_BUCKET_VALUES,
        n_estimators=n_estimators,
        max_depth=max_depth,
        learning_rate=learning_rate,
        l2_reg=l2_reg,
        min_child_weight=min_child_weight,
        pos_weight_cap=pos_weight_cap,
        min_positives=min_positives,
    )
    unroll_head = train_part_bucket_head(
        xs_joint,
        unroll_ys,
        classes=PARTITIONING_BUCKET_VALUES,
        n_estimators=n_estimators,
        max_depth=max_depth,
        learning_rate=learning_rate,
        l2_reg=l2_reg,
        min_child_weight=min_child_weight,
        pos_weight_cap=pos_weight_cap,
        min_positives=min_positives,
    )
    split_head = train_split_head(
        xs_joint,
        split_ys,
        n_estimators=n_estimators,
        max_depth=max_depth,
        learning_rate=learning_rate,
        l2_reg=l2_reg,
        min_child_weight=min_child_weight,
        pos_weight_cap=pos_weight_cap,
        min_positives=min_positives,
    )
    return JointPartitioningModel(
        slevel_head=slevel_head,
        unroll_head=unroll_head,
        split_head=split_head,
    )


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
    per_domain_thresholds: Mapping[str, float] | None = None,
) -> dict[str, LinearHead]:
    """Train L2-regularized logistic linear heads over standardized 32-feature CIL vectors."""
    xs = [_sample_feature_vector(s, feature_dim=32) for s in samples]
    n = len(xs)
    d_len = len(CIL_FUNCTION_FEATURE_NAMES_V2)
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
        dom_thresh = (
            float(per_domain_thresholds[dom]) if (per_domain_thresholds and dom in per_domain_thresholds) else threshold
        )
        allowed = allowed_feature_indices_for_domain(dom, d_len)
        ys = [int(s.get("labels", {}).get(dom, 0)) for s in samples]
        pos = sum(1 for y in ys if y > 0)
        if pos == 0:
            heads[dom] = LinearHead(dom, -4.0, tuple(0.0 for _ in range(d_len)), tuple(means), tuple(stds), dom_thresh)
            continue
        if pos == n:
            heads[dom] = LinearHead(dom, 4.0, tuple(0.0 for _ in range(d_len)), tuple(means), tuple(stds), dom_thresh)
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
                row = z_xs[i]
                score = bias + sum(weights[j] * row[j] for j in allowed)
                w = w_pos if ys[i] > 0 else 1.0
                err = w * (_sigmoid(score) - float(ys[i]))
                grad_b += err
                for j in allowed:
                    grad_w[j] += err * row[j]
            bias -= lr * (grad_b * inv_w)
            for j in allowed:
                weights[j] -= lr * (grad_w[j] * inv_w + l2_reg * weights[j])

        heads[dom] = LinearHead(
            domain=dom,
            bias=round(bias, 6),
            weights=tuple(round(w, 6) for w in weights),
            means=tuple(round(m, 6) for m in means),
            stds=tuple(round(s, 6) for s in stds),
            threshold=round(dom_thresh, 6),
        )
    return heads


# ---------------------------------------------------------------------------
# Multi-label & Partitioning Metrics + Cross-Project Evaluation
# ---------------------------------------------------------------------------


def evaluate_multilabel_predictions(
    y_true_by_domain: Mapping[str, Sequence[int]],
    y_pred_by_domain: Mapping[str, Sequence[int]],
    *,
    y_prob_by_domain: Mapping[str, Sequence[float]] | None = None,
    fp_costs_by_domain: Mapping[str, Sequence[float]] | None = None,
    high_cost_flags: Sequence[bool] | None = None,
    tp_gain: float = 6.0,
    fp_penalty: float = 1.0,
) -> dict[str, Any]:
    """Compute per-domain, macro/micro F1, ROC-AUC, high-cost FP counts, and cost-penalized utility."""
    per_domain: dict[str, dict[str, Any]] = {}
    tot_tp = tot_fp = tot_fn = tot_tn = 0
    tot_high_cost_fp = 0
    tot_weighted_fp_cost = 0.0
    tot_utility = 0.0
    f1_active: list[float] = []
    auc_active: list[float] = []
    cost_fbeta_active: list[float] = []

    for dom in sorted(y_true_by_domain.keys()):
        yt = list(y_true_by_domain[dom])
        yp = list(y_pred_by_domain[dom])
        costs = (
            [float(c) for c in fp_costs_by_domain[dom]]
            if (fp_costs_by_domain is not None and dom in fp_costs_by_domain)
            else [1.0] * len(yt)
        )
        hc_flags = list(high_cost_flags) if high_cost_flags is not None else [False] * len(yt)

        tp = fp = fn = tn = 0
        high_cost_fp = 0
        weighted_fp_cost = 0.0
        for a, b, c, is_hc in zip(yt, yp, costs, hc_flags, strict=True):
            if a == 1 and b == 1:
                tp += 1
            elif a == 0 and b == 1:
                fp += 1
                weighted_fp_cost += c
                if is_hc:
                    high_cost_fp += 1
            elif a == 1 and b == 0:
                fn += 1
            else:
                tn += 1

        tot_tp += tp
        tot_fp += fp
        tot_fn += fn
        tot_tn += tn
        tot_high_cost_fp += high_cost_fp
        tot_weighted_fp_cost += weighted_fp_cost

        prec = tp / float(tp + fp) if (tp + fp) > 0 else 0.0
        rec = tp / float(tp + fn) if (tp + fn) > 0 else 0.0
        f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
        acc = (tp + tn) / float(len(yt)) if yt else 1.0
        support = tp + fn

        beta = DEFAULT_DOMAIN_FBETA.get(dom, 0.6)
        b2 = beta * beta
        w_prec = float(tp) / (float(tp) + weighted_fp_cost) if (tp + weighted_fp_cost) > 0.0 else 0.0
        c_denom = b2 * w_prec + rec
        cost_fbeta = ((1.0 + b2) * w_prec * rec / c_denom) if c_denom > 0.0 else 0.0
        utility = tp_gain * float(tp) - fp_penalty * weighted_fp_cost
        tot_utility += utility

        if support > 0:
            f1_active.append(f1)
            cost_fbeta_active.append(cost_fbeta)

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
            "high_cost_fp": high_cost_fp,
            "weighted_fp_cost": round(weighted_fp_cost, 4),
            "cost_weighted_fbeta": round(cost_fbeta, 4),
            "cost_penalized_utility": round(utility, 4),
        }
        if y_prob_by_domain is not None:
            entry["roc_auc"] = dom_auc
        per_domain[dom] = entry

    micro_prec = tot_tp / float(tot_tp + tot_fp) if (tot_tp + tot_fp) > 0 else 0.0
    micro_rec = tot_tp / float(tot_tp + tot_fn) if (tot_tp + tot_fn) > 0 else 0.0
    micro_f1 = (2.0 * micro_prec * micro_rec / (micro_prec + micro_rec)) if (micro_prec + micro_rec) > 0 else 0.0
    macro_f1 = sum(f1_active) / float(len(f1_active)) if f1_active else 0.0
    macro_cost_fbeta = sum(cost_fbeta_active) / float(len(cost_fbeta_active)) if cost_fbeta_active else 0.0
    out: dict[str, Any] = {
        "micro_precision": round(micro_prec, 4),
        "micro_recall": round(micro_rec, 4),
        "micro_f1": round(micro_f1, 4),
        "macro_f1_active_domains": round(macro_f1, 4),
        "macro_cost_weighted_fbeta_active_domains": round(macro_cost_fbeta, 4),
        "total_fp": tot_fp,
        "total_high_cost_fp": tot_high_cost_fp,
        "total_weighted_fp_cost": round(tot_weighted_fp_cost, 4),
        "total_cost_penalized_utility": round(tot_utility, 4),
        "per_domain": per_domain,
    }
    if y_prob_by_domain is not None:
        out["macro_roc_auc_active_domains"] = round(sum(auc_active) / float(len(auc_active)), 4) if auc_active else None
    return out


def evaluate_bucket_predictions(
    y_true_idx: Sequence[int],
    y_pred_idx: Sequence[int],
    *,
    classes: Sequence[int] = PARTITIONING_BUCKET_VALUES,
) -> dict[str, Any]:
    """Compute multiclass accuracy and macro-F1 over partitioning buckets."""
    n = len(y_true_idx)
    if n == 0:
        return {
            "sample_count": 0,
            "support_nonzero": 0,
            "accuracy": None,
            "macro_f1": None,
            "per_bucket": {},
        }
    correct = sum(1 for yt, yp in zip(y_true_idx, y_pred_idx, strict=True) if yt == yp)
    per_bucket: dict[str, dict[str, Any]] = {}
    f1s: list[float] = []
    for c_idx, c_val in enumerate(classes):
        tp = sum(1 for yt, yp in zip(y_true_idx, y_pred_idx, strict=True) if yt == c_idx and yp == c_idx)
        fp = sum(1 for yt, yp in zip(y_true_idx, y_pred_idx, strict=True) if yt != c_idx and yp == c_idx)
        fn = sum(1 for yt, yp in zip(y_true_idx, y_pred_idx, strict=True) if yt == c_idx and yp != c_idx)
        support = tp + fn
        prec = tp / float(tp + fp) if (tp + fp) > 0 else 0.0
        rec = tp / float(tp + fn) if (tp + fn) > 0 else 0.0
        f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
        if support > 0:
            f1s.append(f1)
        per_bucket[str(c_val)] = {
            "tp": tp,
            "fp": fp,
            "fn": fn,
            "support": support,
            "precision": round(prec, 4),
            "recall": round(rec, 4),
            "f1": round(f1, 4),
        }
    return {
        "sample_count": n,
        "support_nonzero": sum(1 for yt in y_true_idx if yt > 0),
        "accuracy": round(correct / float(n), 4),
        "macro_f1": round(sum(f1s) / float(len(f1s)), 4) if f1s else 0.0,
        "per_bucket": per_bucket,
    }


def _evaluate_binary_partitioning(y_true: Sequence[int], y_pred: Sequence[int]) -> dict[str, Any]:
    n = len(y_true)
    if n == 0:
        return {
            "sample_count": 0,
            "tp": 0,
            "fp": 0,
            "fn": 0,
            "tn": 0,
            "support": 0,
            "precision": None,
            "recall": None,
            "f1": None,
            "accuracy": None,
        }
    tp = sum(1 for a, b in zip(y_true, y_pred, strict=True) if a == 1 and b == 1)
    fp = sum(1 for a, b in zip(y_true, y_pred, strict=True) if a == 0 and b == 1)
    fn = sum(1 for a, b in zip(y_true, y_pred, strict=True) if a == 1 and b == 0)
    tn = sum(1 for a, b in zip(y_true, y_pred, strict=True) if a == 0 and b == 0)
    prec = tp / float(tp + fp) if (tp + fp) > 0 else 0.0
    rec = tp / float(tp + fn) if (tp + fn) > 0 else 0.0
    f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
    return {
        "sample_count": n,
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "tn": tn,
        "support": tp + fn,
        "precision": round(prec, 4),
        "recall": round(rec, 4),
        "f1": round(f1, 4),
        "accuracy": round((tp + tn) / float(n), 4),
    }


def calibrate_thresholds_nested_inner(
    train_samples: Sequence[Mapping[str, Any]],
    *,
    domains: Sequence[str] = CANDIDATE_DOMAINS,
    inner_folds: int = 3,
    seed: int = 42,
    n_estimators: int = 12,
    max_depth: int = 3,
    learning_rate: float = 0.25,
    l2_reg: float = 1.0,
    min_child_weight: float = 0.5,
    pos_weight_cap: float | None = None,
    cost_weight_negatives: bool = False,
    tp_gain: float = 6.0,
    fp_penalty: float = 1.0,
) -> tuple[dict[str, float], dict[str, float]]:
    """Calibrate per-domain thresholds strictly inside ``train_samples`` via inner cross-project CV.

    Never touches any held-out test fold labels or predictions.
    """
    default_th = {d: 0.5 for d in domains}
    train_groups = group_samples_by_project(train_samples)
    if len(train_groups) < 2:
        return dict(default_th), dict(default_th)

    k_inner = max(2, min(inner_folds, len(train_groups)))
    in_folds = cross_project_kfold_splits(train_samples, n_folds=k_inner, seed=seed)
    inner_y_true: dict[str, list[int]] = {d: [] for d in domains}
    inner_prob_g: dict[str, list[float]] = {d: [] for d in domains}
    inner_prob_l: dict[str, list[float]] = {d: [] for d in domains}
    inner_costs: dict[str, list[float]] = {d: [] for d in domains}

    for in_train, in_val in in_folds:
        gbdt_in = train_gbdt_ensemble(
            in_train,
            domains=domains,
            n_estimators=n_estimators,
            max_depth=max_depth,
            learning_rate=learning_rate,
            l2_reg=l2_reg,
            min_child_weight=min_child_weight,
            pos_weight_cap=pos_weight_cap,
            cost_weight_negatives=cost_weight_negatives,
        )
        lin_in = train_linear_baseline(in_train, domains=domains, pos_weight_cap=pos_weight_cap)
        for s in in_val:
            vec = _sample_feature_vector(s, feature_dim=32)
            lbls = s.get("labels", {})
            for dom in domains:
                inner_y_true[dom].append(int(lbls.get(dom, 0)))
                inner_costs[dom].append(compute_sample_fp_cost(s, dom))
                inner_prob_g[dom].append(gbdt_in[dom].predict_proba(vec))
                inner_prob_l[dom].append(lin_in[dom].predict_proba(vec))

    gbdt_th: dict[str, float] = {}
    lin_th: dict[str, float] = {}
    for dom in domains:
        beta = DEFAULT_DOMAIN_FBETA.get(dom, 0.6)
        max_fpr = DEFAULT_DOMAIN_FPR_CAPS.get(dom, 0.02)
        min_th = DEFAULT_DOMAIN_MIN_THRESHOLD.get(dom, 0.35)
        gbdt_th[dom] = calibrate_probability_threshold(
            inner_y_true[dom],
            inner_prob_g[dom],
            beta=beta,
            max_fpr=max_fpr,
            fp_costs=inner_costs[dom],
            tp_gain=tp_gain,
            fp_penalty=fp_penalty,
            min_threshold=min_th,
        )
        lin_th[dom] = calibrate_probability_threshold(
            inner_y_true[dom],
            inner_prob_l[dom],
            beta=beta,
            max_fpr=max_fpr,
            fp_costs=inner_costs[dom],
            tp_gain=tp_gain,
            fp_penalty=fp_penalty,
            min_threshold=min_th,
        )
    return gbdt_th, lin_th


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
    cost_weight_negatives: bool = False,
    tp_gain: float = 6.0,
    fp_penalty: float = 1.0,
    min_partitioning_positives: int = 2,
    emit_fold_models_dir: str | pathlib.Path | None = None,
) -> dict[str, Any]:
    """Run strictly out-of-sample cross-project K-fold CV with nested threshold calibration.

    When ``calibrate_thresholds`` is True, thresholds for each outer fold are
    calibrated strictly inside that fold's ``train_part`` via nested inner
    cross-project CV — never using outer test-fold labels.
    """
    folds = cross_project_kfold_splits(samples, n_folds=n_folds, seed=seed)
    y_true: dict[str, list[int]] = {d: [] for d in domains}
    y_prob_gbdt: dict[str, list[float]] = {d: [] for d in domains}
    y_prob_lin: dict[str, list[float]] = {d: [] for d in domains}
    y_pred_gbdt: dict[str, list[int]] = {d: [] for d in domains}
    y_pred_lin: dict[str, list[int]] = {d: [] for d in domains}
    fp_costs_by_dom: dict[str, list[float]] = {d: [] for d in domains}
    high_cost_flags: list[bool] = []
    fold_summaries: list[dict[str, Any]] = []
    fold_gbdt_thresholds_all: list[dict[str, float]] = []
    fold_lin_thresholds_all: list[dict[str, float]] = []
    fold_manifest_entries: list[dict[str, Any]] = []

    fold_out_dir: pathlib.Path | None = None
    if emit_fold_models_dir:
        fold_out_dir = pathlib.Path(emit_fold_models_dir)
        fold_out_dir.mkdir(parents=True, exist_ok=True)

    # Joint partitioning CV accumulators (leakage-free: inner OOF domain bits on train,
    # fold-predicted domain bits on test).
    part_slevel_true: list[int] = []
    part_slevel_pred: list[int] = []
    part_unroll_true: list[int] = []
    part_unroll_pred: list[int] = []
    part_split_true: list[int] = []
    part_split_pred: list[int] = []
    slevel_trained_folds = 0
    unroll_trained_folds = 0
    split_trained_folds = 0

    for fold_idx, (train_part, test_part) in enumerate(folds):
        train_projs = sorted({_sample_project_key(s) for s in train_part})
        test_projs = sorted({_sample_project_key(s) for s in test_part})
        if not set(train_projs).isdisjoint(set(test_projs)):
            raise AssertionError("Project leakage detected across cross-project folds")

        fold_gbdt_th: dict[str, float] | None = None
        fold_lin_th: dict[str, float] | None = None
        if calibrate_thresholds:
            fold_gbdt_th, fold_lin_th = calibrate_thresholds_nested_inner(
                train_part,
                domains=domains,
                inner_folds=min(3, len(train_projs)),
                seed=seed + 100 + fold_idx,
                n_estimators=n_estimators,
                max_depth=max_depth,
                learning_rate=learning_rate,
                l2_reg=l2_reg,
                min_child_weight=min_child_weight,
                pos_weight_cap=pos_weight_cap,
                cost_weight_negatives=cost_weight_negatives,
                tp_gain=tp_gain,
                fp_penalty=fp_penalty,
            )
            fold_gbdt_thresholds_all.append(dict(fold_gbdt_th))
            fold_lin_thresholds_all.append(dict(fold_lin_th))

        gbdt = train_gbdt_ensemble(
            train_part,
            domains=domains,
            n_estimators=n_estimators,
            max_depth=max_depth,
            learning_rate=learning_rate,
            l2_reg=l2_reg,
            min_child_weight=min_child_weight,
            pos_weight_cap=pos_weight_cap,
            per_domain_thresholds=fold_gbdt_th,
            cost_weight_negatives=cost_weight_negatives,
        )
        linear = train_linear_baseline(
            train_part,
            domains=domains,
            pos_weight_cap=pos_weight_cap,
            per_domain_thresholds=fold_lin_th,
        )

        has_part_train = any(
            isinstance(s.get("partitioning_labels"), Mapping) and bool(s.get("partitioning_labels")) for s in train_part
        )
        part_model: JointPartitioningModel | None = None
        if has_part_train:
            inner_folds = min(3, len(train_projs))
            part_model = train_joint_partitioning_heads(
                train_part,
                n_folds=max(2, inner_folds),
                seed=seed + fold_idx + 1,
                n_estimators=min(10, n_estimators),
                max_depth=max_depth,
                learning_rate=learning_rate,
                l2_reg=max(l2_reg, 1.0),
                min_child_weight=max(min_child_weight, 0.5),
                pos_weight_cap=pos_weight_cap,
                per_domain_thresholds=fold_gbdt_th,
                min_positives=min_partitioning_positives,
            )
            if part_model.slevel_head.is_trained:
                slevel_trained_folds += 1
            if part_model.unroll_head.is_trained:
                unroll_trained_folds += 1
            if part_model.split_head.is_trained:
                split_trained_folds += 1

        if fold_out_dir is not None:
            fold_ver = f"oos-fold{fold_idx}-{_dataset_version_tag(train_part)}"
            pm = part_model if part_model is not None else default_untrained_partitioning_model(learning_rate)
            fold_ml = emit_ocaml_gbdt_section(
                gbdt,
                model_version=fold_ver,
                slevel_head=pm.slevel_head,
                unroll_head=pm.unroll_head,
                split_head=pm.split_head,
            )
            model_file = fold_out_dir / f"fold_{fold_idx}_model.ml"
            model_file.write_bytes(fold_ml.replace("\r\n", "\n").encode("utf-8"))
            test_targets = sorted({str(s.get("target_id", "")) for s in test_part if str(s.get("target_id", ""))})
            fold_manifest_entries.append(
                {
                    "fold": fold_idx,
                    "model_version": fold_ver,
                    "model_file": model_file.name,
                    "train_projects": train_projs,
                    "test_projects": test_projs,
                    "test_targets": test_targets,
                    "thresholds": dict(fold_gbdt_th) if fold_gbdt_th else {d: 0.5 for d in domains},
                }
            )

        for s in test_part:
            vec = _sample_feature_vector(s, feature_dim=32)
            lbls = s.get("labels", {})
            high_cost_flags.append(is_high_cost_sample(s))
            pred_bits: dict[str, int] = {}
            for dom in domains:
                y_true[dom].append(int(lbls.get(dom, 0)))
                fp_costs_by_dom[dom].append(compute_sample_fp_cost(s, dom))
                pg = gbdt[dom].predict_proba(vec)
                pl = linear[dom].predict_proba(vec)
                y_prob_gbdt[dom].append(pg)
                y_prob_lin[dom].append(pl)
                pred_g = 1 if pg >= gbdt[dom].threshold else 0
                pred_bits[dom] = pred_g
                y_pred_gbdt[dom].append(pred_g)
                y_pred_lin[dom].append(1 if pl >= linear[dom].threshold else 0)

            pl_map = s.get("partitioning_labels")
            if isinstance(pl_map, Mapping) and pl_map:
                joint_vec = build_joint_feature_vector(vec, pred_bits)
                part_slevel_true.append(normalize_bucket_index(pl_map.get("slevel_bucket", 0)))
                part_unroll_true.append(normalize_bucket_index(pl_map.get("unroll_bucket", 0)))
                part_split_true.append(1 if int(pl_map.get("split_enabled", 0)) > 0 else 0)
                if part_model is not None:
                    sl_p = part_model.slevel_head.predict_bucket_index(joint_vec)
                    un_p = part_model.unroll_head.predict_bucket_index(joint_vec)
                    sp_p = part_model.split_head.predict(joint_vec)
                    part_slevel_pred.append(0 if sl_p is None else sl_p)
                    part_unroll_pred.append(0 if un_p is None else un_p)
                    part_split_pred.append(sp_p)
                else:
                    part_slevel_pred.append(0)
                    part_unroll_pred.append(0)
                    part_split_pred.append(0)

        fold_entry: dict[str, Any] = {
            "fold": fold_idx,
            "train_projects": train_projs,
            "test_projects": test_projs,
            "train_samples": len(train_part),
            "test_samples": len(test_part),
        }
        if fold_gbdt_th is not None:
            fold_entry["fold_gbdt_thresholds"] = dict(fold_gbdt_th)
        fold_summaries.append(fold_entry)

    if fold_out_dir is not None:
        manifest_obj = {
            "schema_version": "2.0",
            "kind": "oos_fold_models_manifest",
            "n_folds": len(folds),
            "seed": seed,
            "folds": fold_manifest_entries,
        }
        (fold_out_dir / "fold_manifest.json").write_bytes((json.dumps(manifest_obj, indent=2) + "\n").encode("utf-8"))

    # Aggregate median nested-inner thresholds across folds for reporting (never
    # re-evaluated on outer y_true; outer predictions already used each fold's
    # own strictly train-only calibrated threshold).
    calibrated_gbdt_thresholds: dict[str, float] = {}
    calibrated_lin_thresholds: dict[str, float] = {}
    if calibrate_thresholds and fold_gbdt_thresholds_all:
        for dom in domains:
            g_vals = sorted(ft[dom] for ft in fold_gbdt_thresholds_all)
            l_vals = sorted(ft[dom] for ft in fold_lin_thresholds_all)
            mid = len(g_vals) // 2
            calibrated_gbdt_thresholds[dom] = round(
                g_vals[mid] if len(g_vals) % 2 == 1 else 0.5 * (g_vals[mid - 1] + g_vals[mid]), 4
            )
            calibrated_lin_thresholds[dom] = round(
                l_vals[mid] if len(l_vals) % 2 == 1 else 0.5 * (l_vals[mid - 1] + l_vals[mid]), 4
            )

    partitioning_report: dict[str, Any] = {
        "labeled_sample_count": len(part_slevel_true),
        "slevel": {
            "trained_folds": slevel_trained_folds,
            **evaluate_bucket_predictions(part_slevel_true, part_slevel_pred),
        },
        "unroll": {
            "trained_folds": unroll_trained_folds,
            **evaluate_bucket_predictions(part_unroll_true, part_unroll_pred),
        },
        "split": {
            "trained_folds": split_trained_folds,
            **_evaluate_binary_partitioning(part_split_true, part_split_pred),
        },
    }

    report: dict[str, Any] = {
        "schema_version": "2.0",
        "kind": "cil_heuristics_cv_report",
        "n_folds": len(folds),
        "seed": seed,
        "pos_weight_cap": pos_weight_cap,
        "calibrate_thresholds": calibrate_thresholds,
        "threshold_calibration_mode": "nested_inner_cv_leak_free" if calibrate_thresholds else "fixed_0.5",
        "cost_weight_negatives": cost_weight_negatives,
        "domain_allowed_features": {d: list(DOMAIN_ALLOWED_FEATURES.get(d, ())) for d in domains},
        "high_cost_sample_count": sum(1 for flag in high_cost_flags if flag),
        "folds": fold_summaries,
        "gbdt": evaluate_multilabel_predictions(
            y_true,
            y_pred_gbdt,
            y_prob_by_domain=y_prob_gbdt,
            fp_costs_by_domain=fp_costs_by_dom,
            high_cost_flags=high_cost_flags,
            tp_gain=tp_gain,
            fp_penalty=fp_penalty,
        ),
        "linear_baseline": evaluate_multilabel_predictions(
            y_true,
            y_pred_lin,
            y_prob_by_domain=y_prob_lin,
            fp_costs_by_domain=fp_costs_by_dom,
            high_cost_flags=high_cost_flags,
            tp_gain=tp_gain,
            fp_penalty=fp_penalty,
        ),
        "partitioning": partitioning_report,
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


def _emit_ocaml_binary_head_record(head: BinaryGBDTHead, indent: int) -> list[str]:
    pad = " " * indent
    inner = " " * (indent + 2)
    lines: list[str] = [
        f"{pad}{{",
        f"{inner}bh_base_score = {_ocaml_float(head.base_score)};",
        f"{inner}bh_learning_rate = {_ocaml_float(head.learning_rate)};",
        f"{inner}bh_threshold = {_ocaml_float(head.threshold)};",
    ]
    if not head.trees:
        lines.append(f"{inner}bh_trees = [||];")
    else:
        lines.append(f"{inner}bh_trees =")
        lines.append(f"{inner}  [|")
        for tree in head.trees:
            lines.append(_emit_ocaml_tree(tree, indent + 6) + ";")
        lines.append(f"{inner}  |];")
    lines.append(f"{pad}}}")
    return lines


def _emit_ocaml_part_bucket_binding(name: str, head: PartBucketHead) -> list[str]:
    cls_str = "; ".join(str(int(c)) for c in head.classes)
    lines: list[str] = [
        f"let {name} : part_bucket_head =",
        "  {",
        f"    pb_classes = [| {cls_str} |];",
    ]
    if not head.is_trained:
        lines.append("    pb_heads = [||];")
    else:
        lines.append("    pb_heads =")
        lines.append("      [|")
        for bhead in head.heads:
            rec_lines = _emit_ocaml_binary_head_record(bhead, 8)
            rec_lines[-1] = rec_lines[-1] + ";"
            lines.extend(rec_lines)
        lines.append("      |];")
    lines.append("  }")
    return lines


def emit_ocaml_gbdt_section(
    heads: Mapping[str, GBDTHead],
    *,
    model_version: str = "trained-v2",
    slevel_head: PartBucketHead | None = None,
    unroll_head: PartBucketHead | None = None,
    split_head: BinaryGBDTHead | None = None,
) -> str:
    """Emit the deterministic pure-OCaml Tier 1 GBDT + joint partitioning block."""
    default_part = default_untrained_partitioning_model()
    sl_head = slevel_head if slevel_head is not None else default_part.slevel_head
    un_head = unroll_head if unroll_head is not None else default_part.unroll_head
    sp_head = split_head if split_head is not None else default_part.split_head

    ordered_doms = [d for d in OCAML_PRIORITY_ORDER if d in heads] + [
        d for d in sorted(heads.keys()) if d not in OCAML_PRIORITY_ORDER
    ]
    lines: list[str] = [
        BEGIN_MARKER,
        "(* Auto-generated by realworld-benchmark/train_heuristics.py.",
        "   Zero external runtime dependencies; feature indices 0..31 match",
        "   Cil_features.function_feature_names and indices 32..39 match",
        "   predicted domain bits in all_domains order. *)",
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
    lines.append("  |]")
    lines.append("")
    lines.extend(_emit_ocaml_part_bucket_binding("tier1_slevel_head", sl_head))
    lines.append("")
    lines.extend(_emit_ocaml_part_bucket_binding("tier1_unroll_head", un_head))
    lines.append("")
    lines.append("let tier1_split_head : binary_gbdt_head =")
    lines.extend(_emit_ocaml_binary_head_record(sp_head, 2))
    lines.append(END_MARKER)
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
        h.update(_sample_project_key(s).encode("utf-8"))
        h.update(b":")
        h.update(str(s.get("target_id", "")).encode("utf-8"))
        h.update(b":")
        h.update(str(s.get("function_name", "")).encode("utf-8"))
        h.update(b"\n")
    return f"trained-{len(samples)}fn-{h.hexdigest()[:8]}"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Offline cross-project trainer and OCaml GBDT + joint partitioning emitter."
    )
    parser.add_argument("--dataset", required=True, help="Input JSON dataset (v1 24-feature or v2 32-feature).")
    parser.add_argument("--report-out", default="", help="Optional JSON path for cross-project CV metrics.")
    parser.add_argument("--emit-ocaml", default="", help="Optional path to write standalone OCaml GBDT block.")
    parser.add_argument(
        "--splice-model",
        default="",
        help="Optional heuristic_model.ml path whose tagged Tier 1 section will be updated in place.",
    )
    parser.add_argument(
        "--emit-fold-models-dir",
        default="",
        help="Optional directory to emit strictly out-of-sample per-fold OCaml models and fold_manifest.json.",
    )
    parser.add_argument("--n-estimators", type=int, default=12)
    parser.add_argument("--max-depth", type=int, default=3)
    parser.add_argument("--learning-rate", type=float, default=0.25)
    parser.add_argument("--l2-reg", type=float, default=1.0)
    parser.add_argument("--min-child-weight", type=float, default=0.5)
    parser.add_argument("--pos-weight-cap", type=float, default=None)
    parser.add_argument("--calibrate-thresholds", action="store_true")
    parser.add_argument("--cost-weight-negatives", action="store_true")
    parser.add_argument("--tp-gain", type=float, default=6.0)
    parser.add_argument("--fp-penalty", type=float, default=1.0)
    parser.add_argument("--min-partitioning-positives", type=int, default=2)
    parser.add_argument("--folds", type=int, default=5)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args(argv)

    dataset = load_dataset(args.dataset)
    samples = dataset["samples"]
    feature_schema = detect_dataset_feature_schema(dataset)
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
            cost_weight_negatives=args.cost_weight_negatives,
            tp_gain=args.tp_gain,
            fp_penalty=args.fp_penalty,
            min_partitioning_positives=args.min_partitioning_positives,
            emit_fold_models_dir=args.emit_fold_models_dir or None,
        )
        cv_report["feature_schema_version"] = feature_schema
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
        cost_weight_negatives=args.cost_weight_negatives,
    )
    features_used_by_domain = {
        dom: [CIL_FUNCTION_FEATURE_NAMES_V2[i] for i in sorted(collect_head_feature_indices(heads[dom]))]
        for dom in sorted(heads.keys())
    }
    if cv_report is not None:
        cv_report["full_model_features_used"] = features_used_by_domain
        if args.report_out:
            out_p = pathlib.Path(args.report_out)
            out_p.write_bytes((json.dumps(cv_report, indent=2) + "\n").encode("utf-8"))
    part_model = train_joint_partitioning_heads(
        samples,
        n_folds=args.folds,
        seed=args.seed,
        n_estimators=min(10, args.n_estimators),
        max_depth=args.max_depth,
        learning_rate=args.learning_rate,
        l2_reg=max(args.l2_reg, 1.0),
        min_child_weight=max(args.min_child_weight, 0.5),
        pos_weight_cap=args.pos_weight_cap,
        per_domain_thresholds=cal_thresholds,
        min_positives=args.min_partitioning_positives,
    )
    ocaml_block = emit_ocaml_gbdt_section(
        heads,
        model_version=_dataset_version_tag(samples),
        slevel_head=part_model.slevel_head,
        unroll_head=part_model.unroll_head,
        split_head=part_model.split_head,
    )

    if args.emit_ocaml:
        emit_p = pathlib.Path(args.emit_ocaml)
        emit_p.parent.mkdir(parents=True, exist_ok=True)
        emit_p.write_bytes(ocaml_block.replace("\r\n", "\n").encode("utf-8"))

    if args.splice_model:
        splice_ocaml_model(args.splice_model, ocaml_block)

    summary = {
        "feature_schema_version": feature_schema,
        "samples": len(samples),
        "projects": len(projects),
        "cv_gbdt_micro_f1": cv_report["gbdt"]["micro_f1"] if cv_report else None,
        "cv_gbdt_macro_auc": cv_report["gbdt"].get("macro_roc_auc_active_domains") if cv_report else None,
        "cv_gbdt_total_fp": cv_report["gbdt"]["total_fp"] if cv_report else None,
        "cv_gbdt_high_cost_fp": cv_report["gbdt"]["total_high_cost_fp"] if cv_report else None,
        "cv_gbdt_cost_utility": cv_report["gbdt"]["total_cost_penalized_utility"] if cv_report else None,
        "cv_linear_micro_f1": cv_report["linear_baseline"]["micro_f1"] if cv_report else None,
        "cv_linear_macro_auc": cv_report["linear_baseline"].get("macro_roc_auc_active_domains") if cv_report else None,
        "calibrated_thresholds": cal_thresholds,
        "full_model_features_used": features_used_by_domain,
        "oos_per_domain_cv": cv_report["gbdt"]["per_domain"] if cv_report else None,
        "partitioning_trained": {
            "slevel": part_model.slevel_head.is_trained,
            "unroll": part_model.unroll_head.is_trained,
            "split": part_model.split_head.is_trained,
        },
    }
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
