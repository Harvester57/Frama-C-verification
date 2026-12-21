"""Deterministic, stdlib-only certification strategy selector for Frama-C WP VCs.

Supports three explicit policies:
- ``off``: legacy static schedule (`default` Tier-1 -> `cvc5_cpc_ethos` Tier-2).
- ``rules``: zero-false-positive static Tier-1 blocker short-circuit plus domain-routed
  specialized Tier-1 tactics (`rocq_lia`, `rocq_cdiv_nia`, `rocq_cbits`, `rocq_flocq`,
  `rocq_mem`) with adaptive budget escalation to `default` and Tier-2 fallback.
- ``learned``: evaluates a pure-Python shallow CART decision-tree JSON model over
  `VcFeatures.to_numeric_vector()`, honoring static blockers first and falling back
  cleanly to `rules` if the model is missing, invalid, or abstains.
"""

from __future__ import annotations

import json
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .vc_features import VcFeatures, extract_vc_features

TIER1_STRATEGIES: tuple[str, ...] = (
    "rocq_lia",
    "rocq_cdiv_nia",
    "rocq_cbits",
    "rocq_flocq",
    "rocq_mem",
    "default",
)
TIER2_STRATEGIES: tuple[str, ...] = ("cvc5_cpc_ethos", "z3_proof")
VALID_POLICIES: tuple[str, ...] = ("off", "rules", "learned")

DEFAULT_MODEL_PATH: Path = Path(__file__).resolve().parent / "selector_model.json"

_DEFAULT_MIN_CONFIDENCE: float = 0.55
_DEFAULT_MIN_SKIP_TIER1_CONFIDENCE: float = 0.98
_MAX_TREE_DEPTH: int = 32

# In-process model cache keyed by resolved path -> (mtime_ns, size, parsed_model | None)
_MODEL_CACHE: dict[str, tuple[int, int, dict[str, Any] | None]] = {}


@dataclass(frozen=True)
class StrategyStep:
    """One scheduled certification attempt (Tier 1 Rocq tactic or Tier 2 SMT checker)."""

    strategy: str
    tier: int
    timeout_sec: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "strategy": self.strategy,
            "tier": self.tier,
            "timeout_sec": self.timeout_sec,
        }


@dataclass(frozen=True)
class StrategyDecision:
    """Ordered strategy schedule and telemetry produced by ``select_strategy``."""

    policy: str
    steps: tuple[StrategyStep, ...]
    tier1_skipped_reason: str = ""
    selector_overhead_ms: float = 0.0
    features: VcFeatures | None = None
    model_used: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "policy": self.policy,
            "steps": [step.to_dict() for step in self.steps],
            "tier1_skipped_reason": self.tier1_skipped_reason,
            "selector_overhead_ms": self.selector_overhead_ms,
            "features": self.features.to_dict() if self.features is not None else None,
            "model_used": self.model_used,
        }


def _build_tier2_steps(smt_timeout_sec: int, allow_z3_fallback: bool) -> list[StrategyStep]:
    smt_budget = max(1, int(smt_timeout_sec))
    steps = [StrategyStep(strategy="cvc5_cpc_ethos", tier=2, timeout_sec=smt_budget)]
    if allow_z3_fallback:
        steps.append(StrategyStep(strategy="z3_proof", tier=2, timeout_sec=smt_budget))
    return steps


def _build_schedule_for_primary(
    primary: str,
    coqc_timeout_sec: int,
    smt_timeout_sec: int,
    allow_z3_fallback: bool,
) -> tuple[StrategyStep, ...]:
    coqc_budget = max(1, int(coqc_timeout_sec))
    steps: list[StrategyStep] = []
    if primary == "default" or coqc_budget < 8:
        steps.append(StrategyStep(strategy="default", tier=1, timeout_sec=coqc_budget))
    else:
        min_primary = 5 if primary == "rocq_flocq" else 4
        primary_budget = min(coqc_budget, max(min_primary, coqc_budget // 2))
        steps.append(StrategyStep(strategy=primary, tier=1, timeout_sec=primary_budget))
        steps.append(StrategyStep(strategy="default", tier=1, timeout_sec=coqc_budget))
    steps.extend(_build_tier2_steps(smt_timeout_sec, allow_z3_fallback))
    return tuple(steps)


def _select_rules_primary(features: VcFeatures) -> str:
    has_mem = (
        features.has_memory
        or features.has_mem_shift
        or features.has_map_get_set
        or features.has_separated
    )
    has_float_math = features.has_cfloat or features.has_cmath
    has_div_nia = features.has_cdiv or features.has_nonlinear_mul
    has_bits = features.has_cbits
    has_quant = features.forall_count > 0 or features.exists_count > 0

    # Mixed-domain VCs (memory combined with float/math, division/NIA, or bitwise,
    # or multiple specialized domains together) require `default` because each
    # specialized Tier-1 tactic omits helper lemmas/solvers for other domains.
    if has_mem and (has_float_math or has_div_nia or has_bits):
        return "default"
    if (int(has_float_math) + int(has_div_nia) + int(has_bits)) > 1:
        return "default"

    if has_float_math:
        return "default" if has_quant else "rocq_flocq"
    if has_bits:
        return "default" if has_quant else "rocq_cbits"
    if has_div_nia:
        return "default" if has_quant else "rocq_cdiv_nia"
    if has_mem or has_quant:
        if not has_quant and features.sexpr_node_count <= 100:
            return "rocq_mem"
        return "default"
    return "rocq_lia"


def _load_model_json(model_path: Path) -> dict[str, Any] | None:
    try:
        resolved = model_path.resolve()
        st = resolved.stat()
    except OSError:
        return None
    key = str(resolved)
    cached = _MODEL_CACHE.get(key)
    if cached is not None and cached[0] == st.st_mtime_ns and cached[1] == st.st_size:
        return cached[2]
    try:
        raw = json.loads(resolved.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        _MODEL_CACHE[key] = (st.st_mtime_ns, st.st_size, None)
        return None
    parsed = raw if isinstance(raw, dict) else None
    _MODEL_CACHE[key] = (st.st_mtime_ns, st.st_size, parsed)
    return parsed


def evaluate_decision_tree(tree: dict[str, Any], feat_vec: dict[str, float]) -> str:
    """Evaluate a serialized shallow decision tree on ``feat_vec``.

    Accepts either a full model envelope containing ``"tree"`` or a bare tree node.
    Returns a strategy label, ``"skip_tier1"``, or ``"abstain"`` on invalid/low-confidence leaves.
    """
    if not isinstance(tree, dict):
        return "abstain"

    min_conf = _DEFAULT_MIN_CONFIDENCE
    min_skip_conf = _DEFAULT_MIN_SKIP_TIER1_CONFIDENCE
    node: Any = tree
    if "tree" in tree:
        node = tree.get("tree")
        try:
            if "min_confidence" in tree:
                min_conf = float(tree["min_confidence"])
            if "min_skip_tier1_confidence" in tree:
                min_skip_conf = float(tree["min_skip_tier1_confidence"])
        except (TypeError, ValueError):
            return "abstain"

    depth = 0
    while isinstance(node, dict) and depth <= _MAX_TREE_DEPTH:
        depth += 1
        node_type = node.get("type")
        is_leaf = node_type == "leaf" or (node_type is None and "label" in node and "feature" not in node)
        if is_leaf:
            label = node.get("label")
            if not isinstance(label, str) or not label:
                return "abstain"
            if label == "abstain":
                return "abstain"
            conf_raw = node.get("confidence", 1.0)
            try:
                conf = float(conf_raw)
            except (TypeError, ValueError):
                return "abstain"
            if conf < min_conf:
                return "abstain"
            if label in ("skip_tier1", "cvc5_cpc_ethos") and conf < min_skip_conf:
                return "abstain"
            return label

        is_split = node_type == "split" or (node_type is None and "feature" in node and "threshold" in node)
        if not is_split:
            return "abstain"

        feat_name = node.get("feature")
        thresh_raw = node.get("threshold")
        left = node.get("left")
        right = node.get("right")
        if not isinstance(feat_name, str) or not isinstance(left, dict) or not isinstance(right, dict):
            return "abstain"
        try:
            threshold = float(thresh_raw)
            val = float(feat_vec.get(feat_name, 0.0))
        except (TypeError, ValueError):
            return "abstain"
        node = left if val <= threshold else right

    return "abstain"


def select_strategy(
    smt2_text: str,
    *,
    policy: str = "rules",
    coqc_timeout_sec: int = 10,
    smt_timeout_sec: int = 10,
    allow_z3_fallback: bool = False,
    model_path: Path | None = None,
) -> StrategyDecision:
    """Select an ordered Tier-1 / Tier-2 certification schedule for one SMT-LIB2 VC."""
    if policy not in VALID_POLICIES:
        raise ValueError(f"Invalid strategy policy {policy!r}; expected one of {VALID_POLICIES}")

    t0 = time.perf_counter()

    if policy == "off":
        steps = tuple(
            [
                StrategyStep(strategy="default", tier=1, timeout_sec=max(1, int(coqc_timeout_sec))),
                *_build_tier2_steps(smt_timeout_sec, allow_z3_fallback),
            ]
        )
        overhead_ms = round((time.perf_counter() - t0) * 1000.0, 4)
        return StrategyDecision(
            policy="off",
            steps=steps,
            tier1_skipped_reason="",
            selector_overhead_ms=overhead_ms,
            features=None,
            model_used=False,
        )

    features = extract_vc_features(smt2_text)

    if features.static_tier1_blocker:
        steps = tuple(_build_tier2_steps(smt_timeout_sec, allow_z3_fallback))
        overhead_ms = round((time.perf_counter() - t0) * 1000.0, 4)
        return StrategyDecision(
            policy=policy,
            steps=steps,
            tier1_skipped_reason=features.static_tier1_blocker,
            selector_overhead_ms=overhead_ms,
            features=features,
            model_used=False,
        )

    if policy == "learned":
        target_path = model_path if model_path is not None else DEFAULT_MODEL_PATH
        model = _load_model_json(target_path)
        if model is not None:
            pred = evaluate_decision_tree(model, features.to_numeric_vector())
            if pred in ("skip_tier1", "cvc5_cpc_ethos"):
                steps = tuple(_build_tier2_steps(smt_timeout_sec, allow_z3_fallback))
                overhead_ms = round((time.perf_counter() - t0) * 1000.0, 4)
                return StrategyDecision(
                    policy="learned",
                    steps=steps,
                    tier1_skipped_reason="learned_skip_tier1",
                    selector_overhead_ms=overhead_ms,
                    features=features,
                    model_used=True,
                )
            if pred in TIER1_STRATEGIES:
                steps = _build_schedule_for_primary(
                    pred, coqc_timeout_sec, smt_timeout_sec, allow_z3_fallback
                )
                overhead_ms = round((time.perf_counter() - t0) * 1000.0, 4)
                return StrategyDecision(
                    policy="learned",
                    steps=steps,
                    tier1_skipped_reason="",
                    selector_overhead_ms=overhead_ms,
                    features=features,
                    model_used=True,
                )

        # Clean fallback to deterministic rules when model is absent, invalid, or abstains
        primary = _select_rules_primary(features)
        steps = _build_schedule_for_primary(
            primary, coqc_timeout_sec, smt_timeout_sec, allow_z3_fallback
        )
        overhead_ms = round((time.perf_counter() - t0) * 1000.0, 4)
        return StrategyDecision(
            policy="learned",
            steps=steps,
            tier1_skipped_reason="",
            selector_overhead_ms=overhead_ms,
            features=features,
            model_used=False,
        )

    # policy == "rules"
    primary = _select_rules_primary(features)
    steps = _build_schedule_for_primary(primary, coqc_timeout_sec, smt_timeout_sec, allow_z3_fallback)
    overhead_ms = round((time.perf_counter() - t0) * 1000.0, 4)
    return StrategyDecision(
        policy="rules",
        steps=steps,
        tier1_skipped_reason="",
        selector_overhead_ms=overhead_ms,
        features=features,
        model_used=False,
    )
