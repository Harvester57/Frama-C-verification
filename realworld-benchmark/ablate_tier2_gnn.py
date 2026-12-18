#!/usr/bin/env python3
"""Tier 2 compact 2-layer CFG+WTO message-passing GNN ablation vs Tier 1 GBDT.

Implements a deterministic, self-contained, Python stdlib-only 2-layer
GraphSAGE-style message-passing GNN over exported native CIL ``cfg_wto_graph``
structures (with a clearly flagged deterministic fallback graph builder when a
sample lacks ``cfg_wto_graph``). Evaluates Tier 2 vs Tier 1 on the exact same
5-fold cross-project splits from ``train_heuristics.py`` and emits an automated
Section 3.3 / Gate 3 Go/No-Go verdict (``PROMOTE`` vs ``ARCHIVE_NO_GO``).
"""

from __future__ import annotations

import argparse
import json
import math
import pathlib
import random
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from domain_heuristics import CANDIDATE_DOMAINS
from train_heuristics import (
    CIL_FUNCTION_FEATURE_NAMES_V2,
    DEFAULT_DOMAIN_FBETA,
    DEFAULT_DOMAIN_FPR_CAPS,
    DEFAULT_DOMAIN_MIN_THRESHOLD,
    GBDTHead,
    TreeSplit,
    _clamp,
    _sample_feature_vector,
    _sample_project_key,
    _sigmoid,
    calibrate_probability_threshold,
    compute_sample_fp_cost,
    cross_project_kfold_index_splits,
    detect_dataset_feature_schema,
    evaluate_multilabel_predictions,
    is_high_cost_sample,
    load_dataset,
    train_gbdt_ensemble,
)

CFG_NODE_KINDS: tuple[str, ...] = (
    "Instr",
    "If",
    "Switch",
    "Loop",
    "Block",
    "Return",
    "Goto",
    "Other",
)

_KIND_TO_INDEX: dict[str, int] = {k.lower(): i for i, k in enumerate(CFG_NODE_KINDS)}

# 8 kind one-hot + is_wto_head + log1p(wto_depth) + log1p(derefs) + log1p(degree)
NODE_FEATURE_DIM: int = len(CFG_NODE_KINDS) + 4
CIL_FEATURE_DIM: int = len(CIL_FUNCTION_FEATURE_NAMES_V2)


def _kind_index(raw_kind: Any) -> int:
    key = str(raw_kind or "Other").strip().lower()
    if key in _KIND_TO_INDEX:
        return _KIND_TO_INDEX[key]
    if "loop" in key or "while" in key or "for" in key:
        return _KIND_TO_INDEX["loop"]
    if "if" in key or "cond" in key:
        return _KIND_TO_INDEX["if"]
    if "switch" in key:
        return _KIND_TO_INDEX["switch"]
    if "ret" in key:
        return _KIND_TO_INDEX["return"]
    if "goto" in key or "break" in key or "continue" in key:
        return _KIND_TO_INDEX["goto"]
    if "block" in key:
        return _KIND_TO_INDEX["block"]
    if "instr" in key or "set" in key or "call" in key:
        return _KIND_TO_INDEX["instr"]
    return _KIND_TO_INDEX["other"]


# ---------------------------------------------------------------------------
# CFG+WTO Graph Parsing & Deterministic Fallback Builder
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ParsedCFGGraph:
    """Compact adjacency and node-feature representation of a function CFG+WTO."""

    n_nodes: int
    n_edges: int
    node_feats: tuple[tuple[float, ...], ...]
    neighbors: tuple[tuple[int, ...], ...]
    wto_head_indices: tuple[int, ...]
    is_native: bool


def build_fallback_cfg_wto_graph(sample: Mapping[str, Any]) -> dict[str, Any]:
    """Deterministically synthesize a compact CFG+WTO graph when native dump is absent.

    Used strictly as a clearly flagged fallback on v1 datasets or samples missing
    ``cfg_wto_graph``. Native Wave 2 evaluation should supply real CIL graphs via
    ``-verified-heuristic-dump-graph``.
    """
    vec = _sample_feature_vector(sample, feature_dim=32)
    loops = sample.get("loops", ())
    branches = sample.get("branches", ())

    nodes: list[dict[str, Any]] = [{"sid": 0, "kind": "Block", "wto_depth": 0, "derefs": 0}]
    edges: list[list[int]] = []
    wto_heads: list[int] = []
    next_sid = 1
    prev_sid = 0

    ptr_derefs_total = max(0, int(round(vec[8])))
    loop_entries: list[Mapping[str, Any]] = (
        [lp for lp in loops if isinstance(lp, Mapping)][:12] if isinstance(loops, Sequence) else []
    )
    if loop_entries:
        per_loop_derefs = max(0, ptr_derefs_total // max(1, len(loop_entries)))
        for lp in loop_entries:
            depth = max(1, int(lp.get("nesting_depth", lp.get("lp_nesting_depth", 1))))
            head_sid = next_sid
            next_sid += 1
            body_sid = next_sid
            next_sid += 1
            nodes.append({"sid": head_sid, "kind": "Loop", "wto_depth": depth, "derefs": 0})
            nodes.append({"sid": body_sid, "kind": "Instr", "wto_depth": depth, "derefs": per_loop_derefs})
            wto_heads.append(head_sid)
            edges.append([prev_sid, head_sid])
            edges.append([head_sid, body_sid])
            edges.append([body_sid, head_sid])
            prev_sid = head_sid
    else:
        n_loops = min(8, max(0, int(round(vec[2]))))
        max_depth = max(1, int(round(vec[3]))) if n_loops > 0 else 0
        per_loop_derefs = max(0, ptr_derefs_total // max(1, n_loops)) if n_loops > 0 else 0
        for i in range(n_loops):
            depth = min(max_depth, 1 + (i % max(1, max_depth)))
            head_sid = next_sid
            next_sid += 1
            body_sid = next_sid
            next_sid += 1
            nodes.append({"sid": head_sid, "kind": "Loop", "wto_depth": depth, "derefs": 0})
            nodes.append({"sid": body_sid, "kind": "Instr", "wto_depth": depth, "derefs": per_loop_derefs})
            wto_heads.append(head_sid)
            edges.append([prev_sid, head_sid])
            edges.append([head_sid, body_sid])
            edges.append([body_sid, head_sid])
            prev_sid = head_sid

    branch_entries: list[Mapping[str, Any]] = (
        [br for br in branches if isinstance(br, Mapping)][:12] if isinstance(branches, Sequence) else []
    )
    if branch_entries:
        for br in branch_entries:
            is_sw = bool(br.get("is_switch", br.get("br_is_switch", False)))
            post_derefs = max(0, int(br.get("post_merge_derefs", br.get("br_post_merge_derefs", 0))))
            depth = max(0, int(br.get("enclosing_loop_depth", br.get("br_enclosing_loop_depth", 0))))
            br_sid = next_sid
            next_sid += 1
            merge_sid = next_sid
            next_sid += 1
            nodes.append({"sid": br_sid, "kind": "Switch" if is_sw else "If", "wto_depth": depth, "derefs": 0})
            nodes.append({"sid": merge_sid, "kind": "Instr", "wto_depth": depth, "derefs": post_derefs})
            edges.append([prev_sid, br_sid])
            edges.append([br_sid, merge_sid])
            prev_sid = merge_sid
    else:
        n_br = min(8, max(0, int(round(vec[27]))))
        for _ in range(n_br):
            br_sid = next_sid
            next_sid += 1
            nodes.append({"sid": br_sid, "kind": "If", "wto_depth": 0, "derefs": 0})
            edges.append([prev_sid, br_sid])
            prev_sid = br_sid

    ret_sid = next_sid
    nodes.append(
        {
            "sid": ret_sid,
            "kind": "Return",
            "wto_depth": 0,
            "derefs": ptr_derefs_total if (not loop_entries and not branch_entries) else 0,
        }
    )
    edges.append([prev_sid, ret_sid])

    return {
        "nodes": nodes,
        "edges": edges,
        "wto_heads": wto_heads,
    }


def parse_cfg_wto_graph(
    sample: Mapping[str, Any],
    *,
    max_nodes: int = 128,
) -> ParsedCFGGraph:
    """Parse ``sample['cfg_wto_graph']`` (or deterministic fallback) into tensors."""
    raw = sample.get("cfg_wto_graph")
    if isinstance(raw, Mapping) and isinstance(raw.get("nodes"), Sequence) and len(raw["nodes"]) > 0:
        is_native = True
        graph_dict: Mapping[str, Any] = raw
    else:
        is_native = False
        graph_dict = build_fallback_cfg_wto_graph(sample)

    raw_nodes: list[Mapping[str, Any]] = [n for n in graph_dict.get("nodes", ()) if isinstance(n, Mapping)]
    if not raw_nodes:
        raw_nodes = [{"sid": 0, "kind": "Block", "wto_depth": 0, "derefs": 0}]

    wto_head_sids: set[int] = {int(s) for s in graph_dict.get("wto_heads", ())}

    if len(raw_nodes) > max_nodes:
        # Preserve WTO heads and high-depth/high-deref nodes deterministically.
        ranked = sorted(
            enumerate(raw_nodes),
            key=lambda item: (
                0 if int(item[1].get("sid", item[0])) in wto_head_sids else 1,
                -int(item[1].get("wto_depth", 0)),
                -int(item[1].get("derefs", 0)),
                item[0],
            ),
        )
        keep_positions = sorted(pos for pos, _ in ranked[:max_nodes])
        raw_nodes = [raw_nodes[pos] for pos in keep_positions]

    sid_to_idx: dict[int, int] = {}
    for idx, node in enumerate(raw_nodes):
        sid = int(node.get("sid", idx))
        if sid not in sid_to_idx:
            sid_to_idx[sid] = idx

    n_nodes = len(raw_nodes)
    adj_sets: list[set[int]] = [set() for _ in range(n_nodes)]
    in_deg = [0] * n_nodes
    out_deg = [0] * n_nodes
    n_edges = 0

    for edge in graph_dict.get("edges", ()):
        if not isinstance(edge, Sequence) or len(edge) < 2:
            continue
        u = sid_to_idx.get(int(edge[0]))
        v = sid_to_idx.get(int(edge[1]))
        if u is None or v is None:
            continue
        out_deg[u] += 1
        in_deg[v] += 1
        adj_sets[u].add(v)
        adj_sets[v].add(u)
        n_edges += 1

    neighbors: list[tuple[int, ...]] = []
    for i in range(n_nodes):
        nbrs = sorted(adj_sets[i])
        if not nbrs:
            nbrs = [i]
        neighbors.append(tuple(nbrs))

    node_feats: list[tuple[float, ...]] = []
    wto_head_indices: list[int] = []
    for idx, node in enumerate(raw_nodes):
        sid = int(node.get("sid", idx))
        k_idx = _kind_index(node.get("kind", "Other"))
        is_head = 1.0 if sid in wto_head_sids else 0.0
        if is_head > 0.5:
            wto_head_indices.append(idx)
        depth = max(0.0, float(node.get("wto_depth", 0.0)))
        derefs = max(0.0, float(node.get("derefs", 0.0)))
        deg = float(in_deg[idx] + out_deg[idx])
        feat = [0.0] * NODE_FEATURE_DIM
        feat[k_idx] = 1.0
        feat[8] = is_head
        feat[9] = math.log1p(depth)
        feat[10] = math.log1p(derefs)
        feat[11] = math.log1p(deg)
        node_feats.append(tuple(feat))

    return ParsedCFGGraph(
        n_nodes=n_nodes,
        n_edges=n_edges,
        node_feats=tuple(node_feats),
        neighbors=tuple(neighbors),
        wto_head_indices=tuple(wto_head_indices),
        is_native=is_native,
    )


# ---------------------------------------------------------------------------
# Compact 2-Layer GraphSAGE Message-Passing GNN (Pure Python stdlib-only)
# ---------------------------------------------------------------------------


def _init_matrix(rows: int, cols: int, rng: random.Random) -> list[list[float]]:
    scale = math.sqrt(2.0 / float(max(1, rows + cols)))
    return [[rng.uniform(-scale, scale) for _ in range(cols)] for _ in range(rows)]


class CompactGraphSAGEModel:
    """Deterministic 2-layer GraphSAGE message-passing GNN with WTO-head readout.

    Architecture:
      - Layer 1: ``h1[v] = ReLU(W1_self * h0[v] + W1_nbr * mean(h0[N(v)]) + b1)``
      - Layer 2: ``h2[v] = ReLU(W2_self * h1[v] + W2_nbr * mean(h1[N(v)]) + b2)``
      - Readout: ``[mean(h2), max(h2), mean(h2[wto_heads])]`` (``3 * H`` dims)
        optionally concatenated with standardized 32-feature CIL vector.
      - Shared encoder with 8 binary logistic output heads (one per Eva domain).
    """

    def __init__(
        self,
        *,
        domains: Sequence[str] = CANDIDATE_DOMAINS,
        hidden_dim: int = 12,
        fuse_cil_features: bool = True,
        seed: int = 42,
    ) -> None:
        self.domains: tuple[str, ...] = tuple(domains)
        self.hidden_dim: int = max(4, int(hidden_dim))
        self.fuse_cil_features: bool = bool(fuse_cil_features)
        self.readout_dim: int = 3 * self.hidden_dim + (CIL_FEATURE_DIM if self.fuse_cil_features else 0)

        rng = random.Random(seed)
        h = self.hidden_dim
        self.w1_self: list[list[float]] = _init_matrix(h, NODE_FEATURE_DIM, rng)
        self.w1_nbr: list[list[float]] = _init_matrix(h, NODE_FEATURE_DIM, rng)
        self.b1: list[float] = [0.0] * h

        self.w2_self: list[list[float]] = _init_matrix(h, h, rng)
        self.w2_nbr: list[list[float]] = _init_matrix(h, h, rng)
        self.b2: list[float] = [0.0] * h

        n_dom = len(self.domains)
        self.w_out: list[list[float]] = _init_matrix(n_dom, self.readout_dim, rng)
        self.b_out: list[float] = [-2.0] * n_dom
        self.active_domain_mask: list[bool] = [True] * n_dom
        self.thresholds: dict[str, float] = {d: 0.5 for d in self.domains}

        self.cil_means: list[float] = [0.0] * CIL_FEATURE_DIM
        self.cil_stds: list[float] = [1.0] * CIL_FEATURE_DIM

    def _standardize_cil(self, cil_vec: Sequence[float]) -> list[float]:
        return [_clamp((cil_vec[j] - self.cil_means[j]) / self.cil_stds[j], -8.0, 8.0) for j in range(CIL_FEATURE_DIM)]

    def _forward_with_cache(
        self,
        graph: ParsedCFGGraph,
        z_cil: Sequence[float],
    ) -> tuple[
        list[float],
        list[float],
        list[list[float]],
        list[list[float]],
        list[list[float]],
        list[list[float]],
        list[int],
    ]:
        n = graph.n_nodes
        h_dim = self.hidden_dim
        h0 = graph.node_feats
        nbrs = graph.neighbors

        # Layer 1
        m1: list[list[float]] = []
        h1: list[list[float]] = []
        w1s = self.w1_self
        w1n = self.w1_nbr
        b1 = self.b1
        for v in range(n):
            vn = nbrs[v]
            inv_d = 1.0 / float(len(vn))
            mv = [0.0] * NODE_FEATURE_DIM
            for u in vn:
                hu = h0[u]
                for j in range(NODE_FEATURE_DIM):
                    mv[j] += hu[j]
            for j in range(NODE_FEATURE_DIM):
                mv[j] *= inv_d
            m1.append(mv)

            hv0 = h0[v]
            out_v = [0.0] * h_dim
            for o in range(h_dim):
                ws = w1s[o]
                wn = w1n[o]
                acc = b1[o]
                for j in range(NODE_FEATURE_DIM):
                    acc += ws[j] * hv0[j] + wn[j] * mv[j]
                out_v[o] = acc if acc > 0.0 else 0.0
            h1.append(out_v)

        # Layer 2
        m2: list[list[float]] = []
        h2: list[list[float]] = []
        w2s = self.w2_self
        w2n = self.w2_nbr
        b2 = self.b2
        for v in range(n):
            vn = nbrs[v]
            inv_d = 1.0 / float(len(vn))
            mv2 = [0.0] * h_dim
            for u in vn:
                hu1 = h1[u]
                for j in range(h_dim):
                    mv2[j] += hu1[j]
            for j in range(h_dim):
                mv2[j] *= inv_d
            m2.append(mv2)

            hv1 = h1[v]
            out_v2 = [0.0] * h_dim
            for o in range(h_dim):
                ws2 = w2s[o]
                wn2 = w2n[o]
                acc = b2[o]
                for j in range(h_dim):
                    acc += ws2[j] * hv1[j] + wn2[j] * mv2[j]
                out_v2[o] = acc if acc > 0.0 else 0.0
            h2.append(out_v2)

        # Readout: mean pool + max pool + WTO-head mean pool (+ optional CIL features)
        inv_n = 1.0 / float(max(1, n))
        g_mean = [0.0] * h_dim
        g_max = list(h2[0])
        max_arg = [0] * h_dim
        for v in range(n):
            row = h2[v]
            for j in range(h_dim):
                val = row[j]
                g_mean[j] += val
                if val > g_max[j]:
                    g_max[j] = val
                    max_arg[j] = v
        for j in range(h_dim):
            g_mean[j] *= inv_n

        g_wto = [0.0] * h_dim
        wto_idxs = graph.wto_head_indices
        if wto_idxs:
            inv_w = 1.0 / float(len(wto_idxs))
            for idx in wto_idxs:
                row = h2[idx]
                for j in range(h_dim):
                    g_wto[j] += row[j]
            for j in range(h_dim):
                g_wto[j] *= inv_w

        readout = g_mean + g_max + g_wto
        if self.fuse_cil_features:
            readout.extend(z_cil)

        probs: list[float] = []
        for k in range(len(self.domains)):
            if not self.active_domain_mask[k]:
                probs.append(_sigmoid(self.b_out[k]))
                continue
            wk = self.w_out[k]
            z = self.b_out[k]
            for j in range(self.readout_dim):
                z += wk[j] * readout[j]
            probs.append(_sigmoid(z))

        return probs, readout, m1, h1, m2, h2, max_arg

    def predict_proba_dict(
        self,
        graph: ParsedCFGGraph,
        cil_vec: Sequence[float],
    ) -> dict[str, float]:
        z_cil = self._standardize_cil(cil_vec) if self.fuse_cil_features else ()
        probs, _, _, _, _, _, _ = self._forward_with_cache(graph, z_cil)
        return {dom: probs[i] for i, dom in enumerate(self.domains)}

    def estimate_macs(self, graph: ParsedCFGGraph) -> int:
        """Exact multiply-accumulate operation count for one forward inference pass."""
        h = self.hidden_dim
        l1_macs = graph.n_nodes * (2 * NODE_FEATURE_DIM * h) + 2 * graph.n_edges * NODE_FEATURE_DIM
        l2_macs = graph.n_nodes * (2 * h * h) + 2 * graph.n_edges * h
        head_macs = len(self.domains) * self.readout_dim
        return l1_macs + l2_macs + head_macs

    def fit(
        self,
        graphs: Sequence[ParsedCFGGraph],
        cil_vecs: Sequence[Sequence[float]],
        labels_by_domain: Mapping[str, Sequence[int]],
        *,
        epochs: int = 12,
        lr: float = 0.05,
        l2_reg: float = 1e-3,
        pos_weight_cap: float | None = 8.0,
        neg_weights_by_domain: Mapping[str, Sequence[float]] | None = None,
        seed: int = 42,
    ) -> None:
        """Train shared 2-layer GraphSAGE encoder + multi-label heads via backprop SGD."""
        n = len(graphs)
        if n == 0:
            return

        # Standardize CIL features on training split only (zero leakage).
        for j in range(CIL_FEATURE_DIM):
            mean_j = sum(row[j] for row in cil_vecs) / float(n)
            var_j = sum((row[j] - mean_j) ** 2 for row in cil_vecs) / float(n)
            std_j = math.sqrt(var_j)
            self.cil_means[j] = mean_j
            self.cil_stds[j] = std_j if std_j > 1e-8 else 1.0
        z_cils = [self._standardize_cil(row) for row in cil_vecs]

        n_dom = len(self.domains)
        pos_weights: list[float] = [1.0] * n_dom
        ys_matrix: list[list[int]] = []
        neg_w_matrix: list[list[float]] = []

        for k, dom in enumerate(self.domains):
            ys = [int(y) for y in labels_by_domain[dom]]
            ys_matrix.append(ys)
            nws = (
                [float(w) for w in neg_weights_by_domain[dom]]
                if (neg_weights_by_domain is not None and dom in neg_weights_by_domain)
                else [1.0] * n
            )
            neg_w_matrix.append(nws)
            pos = sum(1 for y in ys if y > 0)
            if pos == 0:
                self.active_domain_mask[k] = False
                self.b_out[k] = -4.0
                self.w_out[k] = [0.0] * self.readout_dim
            elif pos == n:
                self.active_domain_mask[k] = False
                self.b_out[k] = 4.0
                self.w_out[k] = [0.0] * self.readout_dim
            else:
                self.active_domain_mask[k] = True
                neg_w_sum = sum(nws[i] for i in range(n) if ys[i] <= 0)
                w_pos = (
                    min(float(pos_weight_cap), neg_w_sum / float(pos))
                    if (pos_weight_cap is not None and pos_weight_cap > 0.0)
                    else 1.0
                )
                pos_weights[k] = w_pos
                p0 = _clamp((pos * w_pos) / float(pos * w_pos + neg_w_sum), 1e-4, 1.0 - 1e-4)
                self.b_out[k] = math.log(p0 / (1.0 - p0))

        active_ks = [k for k in range(n_dom) if self.active_domain_mask[k]]
        if not active_ks:
            return

        rng = random.Random(seed)
        h_dim = self.hidden_dim
        order = list(range(n))
        batch_size = min(32, max(4, n // 16))

        for epoch in range(max(1, epochs)):
            rng.shuffle(order)
            cur_lr = lr / (1.0 + 0.08 * float(epoch))

            for start in range(0, n, batch_size):
                batch_ids = order[start : start + batch_size]
                inv_bs = 1.0 / float(len(batch_ids))

                gw1s = [[0.0] * NODE_FEATURE_DIM for _ in range(h_dim)]
                gw1n = [[0.0] * NODE_FEATURE_DIM for _ in range(h_dim)]
                gb1 = [0.0] * h_dim
                gw2s = [[0.0] * h_dim for _ in range(h_dim)]
                gw2n = [[0.0] * h_dim for _ in range(h_dim)]
                gb2 = [0.0] * h_dim
                gw_out = [[0.0] * self.readout_dim for _ in range(n_dom)]
                gb_out = [0.0] * n_dom

                for idx in batch_ids:
                    g = graphs[idx]
                    probs, readout, m1, h1, m2, h2, max_arg = self._forward_with_cache(g, z_cils[idx])

                    # Output layer gradients -> readout gradient
                    d_readout = [0.0] * self.readout_dim
                    for k in active_ks:
                        yk = ys_matrix[k][idx]
                        wk_sample = pos_weights[k] if yk > 0 else neg_w_matrix[k][idx]
                        err = _clamp(wk_sample * (probs[k] - float(yk)), -5.0, 5.0)
                        gb_out[k] += err
                        wo_k = self.w_out[k]
                        gwo_k = gw_out[k]
                        for j in range(self.readout_dim):
                            gwo_k[j] += err * readout[j]
                            d_readout[j] += err * wo_k[j]

                    # Backprop readout -> Layer 2 activations d_h2[v]
                    nn = g.n_nodes
                    inv_nn = 1.0 / float(max(1, nn))
                    d_h2 = [[d_readout[j] * inv_nn for j in range(h_dim)] for _ in range(nn)]
                    for j in range(h_dim):
                        d_h2[max_arg[j]][j] += d_readout[h_dim + j]
                    wto_idxs = g.wto_head_indices
                    if wto_idxs:
                        inv_w = 1.0 / float(len(wto_idxs))
                        for v_wto in wto_idxs:
                            row_d = d_h2[v_wto]
                            for j in range(h_dim):
                                row_d[j] += d_readout[2 * h_dim + j] * inv_w

                    # Backprop Layer 2 -> Layer 1 activations d_h1[v]
                    d_h1 = [[0.0] * h_dim for _ in range(nn)]
                    nbrs = g.neighbors
                    for v in range(nn):
                        h2v = h2[v]
                        dh2v = d_h2[v]
                        dz2 = [dh2v[o] if h2v[o] > 0.0 else 0.0 for o in range(h_dim)]
                        hv1 = h1[v]
                        mv2 = m2[v]
                        d_mv2 = [0.0] * h_dim
                        for o in range(h_dim):
                            dz = dz2[o]
                            if dz == 0.0:
                                continue
                            gb2[o] += dz
                            w2s_o = self.w2_self[o]
                            w2n_o = self.w2_nbr[o]
                            gw2s_o = gw2s[o]
                            gw2n_o = gw2n[o]
                            dh1_v = d_h1[v]
                            for j in range(h_dim):
                                gw2s_o[j] += dz * hv1[j]
                                gw2n_o[j] += dz * mv2[j]
                                dh1_v[j] += dz * w2s_o[j]
                                d_mv2[j] += dz * w2n_o[j]
                        vn = nbrs[v]
                        inv_d = 1.0 / float(len(vn))
                        for u in vn:
                            dh1_u = d_h1[u]
                            for j in range(h_dim):
                                dh1_u[j] += d_mv2[j] * inv_d

                    # Backprop Layer 1
                    h0 = g.node_feats
                    for v in range(nn):
                        h1v = h1[v]
                        dh1v = d_h1[v]
                        hv0 = h0[v]
                        mv1 = m1[v]
                        for o in range(h_dim):
                            if h1v[o] <= 0.0:
                                continue
                            dz = dh1v[o]
                            if dz == 0.0:
                                continue
                            gb1[o] += dz
                            gw1s_o = gw1s[o]
                            gw1n_o = gw1n[o]
                            for j in range(NODE_FEATURE_DIM):
                                gw1s_o[j] += dz * hv0[j]
                                gw1n_o[j] += dz * mv1[j]

                # Parameter update with L2 weight decay and gradient clipping
                for k in active_ks:
                    self.b_out[k] -= cur_lr * _clamp(gb_out[k] * inv_bs, -5.0, 5.0)
                    wo_k = self.w_out[k]
                    gwo_k = gw_out[k]
                    for j in range(self.readout_dim):
                        grad = _clamp(gwo_k[j] * inv_bs + l2_reg * wo_k[j], -5.0, 5.0)
                        wo_k[j] -= cur_lr * grad

                for o in range(h_dim):
                    self.b2[o] -= cur_lr * _clamp(gb2[o] * inv_bs, -5.0, 5.0)
                    self.b1[o] -= cur_lr * _clamp(gb1[o] * inv_bs, -5.0, 5.0)
                    for j in range(h_dim):
                        self.w2_self[o][j] -= cur_lr * _clamp(
                            gw2s[o][j] * inv_bs + l2_reg * self.w2_self[o][j], -5.0, 5.0
                        )
                        self.w2_nbr[o][j] -= cur_lr * _clamp(
                            gw2n[o][j] * inv_bs + l2_reg * self.w2_nbr[o][j], -5.0, 5.0
                        )
                    for j in range(NODE_FEATURE_DIM):
                        self.w1_self[o][j] -= cur_lr * _clamp(
                            gw1s[o][j] * inv_bs + l2_reg * self.w1_self[o][j], -5.0, 5.0
                        )
                        self.w1_nbr[o][j] -= cur_lr * _clamp(
                            gw1n[o][j] * inv_bs + l2_reg * self.w1_nbr[o][j], -5.0, 5.0
                        )


def _count_tree_comparisons(head: GBDTHead, x: Sequence[float]) -> int:
    comps = 0
    for tree in head.trees:
        cur = tree
        while isinstance(cur, TreeSplit):
            comps += 1
            val = x[cur.feature_idx] if 0 <= cur.feature_idx < len(x) else 0.0
            cur = cur.left if val <= cur.threshold else cur.right
    return comps


# ---------------------------------------------------------------------------
# Gate 3 Verdict & End-to-End Ablation Runner
# ---------------------------------------------------------------------------


def evaluate_gate3_verdict(
    *,
    tier1_metrics: Mapping[str, Any],
    tier2_metrics: Mapping[str, Any],
    tier1_est_e2e_ms_per_file: float,
    tier2_est_e2e_ms_per_file: float,
    uses_synthetic_fallback_graphs: bool,
) -> dict[str, Any]:
    """Compute automated Section 3.3 / Gate 3 Go/No-Go verdict.

    Returns ``PROMOTE`` ONLY when:
      1. Native CIL CFG+WTO graphs were used (not synthetic fallback graphs),
      2. Tier 2 strictly beats Tier 1 on cross-project cost-penalized utility
         without regressing macro cost-weighted F_beta, AND
      3. Tier 2 strictly beats Tier 1 on estimated end-to-end wall time per file
         including graph extraction and inference overhead.
    Otherwise returns ``ARCHIVE_NO_GO`` with concrete quantitative reasons.
    """
    t1_util = float(tier1_metrics["total_cost_penalized_utility"])
    t2_util = float(tier2_metrics["total_cost_penalized_utility"])
    t1_cfbeta = float(tier1_metrics["macro_cost_weighted_fbeta_active_domains"])
    t2_cfbeta = float(tier2_metrics["macro_cost_weighted_fbeta_active_domains"])
    t1_f1 = float(tier1_metrics["macro_f1_active_domains"])
    t2_f1 = float(tier2_metrics["macro_f1_active_domains"])

    utility_improved = t2_util > t1_util + 1e-9
    cfbeta_non_regressing = t2_cfbeta >= t1_cfbeta - 1e-9
    wall_improved = tier2_est_e2e_ms_per_file < tier1_est_e2e_ms_per_file - 1e-9
    native_graphs_ok = not uses_synthetic_fallback_graphs

    promote = native_graphs_ok and utility_improved and cfbeta_non_regressing and wall_improved
    verdict = "PROMOTE" if promote else "ARCHIVE_NO_GO"

    reasons: list[str] = []
    if not native_graphs_ok:
        reasons.append(
            "Fallback synthetic CFG+WTO graphs were used for one or more samples; "
            "promotion requires native CIL CFG+WTO graphs from -verified-heuristic-dump-graph."
        )
    if utility_improved:
        reasons.append(
            f"Tier 2 cross-project cost-penalized utility improved over Tier 1 "
            f"({t2_util:.4f} vs {t1_util:.4f}, delta {t2_util - t1_util:+.4f})."
        )
    else:
        reasons.append(
            f"Tier 2 did NOT beat Tier 1 on cross-project cost-penalized utility "
            f"({t2_util:.4f} vs {t1_util:.4f}, delta {t2_util - t1_util:+.4f})."
        )
    if not cfbeta_non_regressing:
        reasons.append(
            f"Tier 2 regressed on macro cost-weighted F_beta "
            f"({t2_cfbeta:.4f} vs {t1_cfbeta:.4f}, delta {t2_cfbeta - t1_cfbeta:+.4f})."
        )
    if wall_improved:
        reasons.append(
            f"Tier 2 beat Tier 1 on estimated end-to-end wall time "
            f"({tier2_est_e2e_ms_per_file:.3f} ms/file vs {tier1_est_e2e_ms_per_file:.3f} ms/file)."
        )
    else:
        reasons.append(
            f"Tier 2 did NOT beat Tier 1 on estimated end-to-end wall time including graph extraction & inference "
            f"({tier2_est_e2e_ms_per_file:.3f} ms/file vs {tier1_est_e2e_ms_per_file:.3f} ms/file, "
            f"delta {tier2_est_e2e_ms_per_file - tier1_est_e2e_ms_per_file:+.3f} ms/file)."
        )

    return {
        "verdict": verdict,
        "gate_checks": {
            "native_cfg_wto_graphs_only": native_graphs_ok,
            "utility_strictly_better_than_tier1": utility_improved,
            "macro_cost_fbeta_non_regressing": cfbeta_non_regressing,
            "est_end_to_end_wall_strictly_faster": wall_improved,
        },
        "deltas_tier2_minus_tier1": {
            "cost_penalized_utility": round(t2_util - t1_util, 4),
            "macro_cost_weighted_fbeta": round(t2_cfbeta - t1_cfbeta, 4),
            "macro_f1_active_domains": round(t2_f1 - t1_f1, 4),
            "est_end_to_end_wall_ms_per_file": round(tier2_est_e2e_ms_per_file - tier1_est_e2e_ms_per_file, 4),
        },
        "justification": reasons,
    }


def run_tier2_ablation(
    samples: Sequence[Mapping[str, Any]],
    *,
    domains: Sequence[str] = CANDIDATE_DOMAINS,
    n_folds: int = 5,
    seed: int = 42,
    hidden_dim: int = 12,
    epochs: int = 12,
    lr: float = 0.05,
    l2_reg: float = 1e-3,
    max_nodes: int = 128,
    fuse_cil_features: bool = True,
    n_estimators: int = 16,
    max_depth: int = 3,
    learning_rate: float = 0.2,
    gbdt_l2_reg: float = 1.5,
    min_child_weight: float = 0.5,
    pos_weight_cap: float | None = 8.0,
    calibrate_thresholds: bool = True,
    cost_weight_negatives: bool = True,
    tp_gain: float = 6.0,
    fp_penalty: float = 1.0,
    base_cil_extract_ms_per_file: float = 8.0,
    fp_cost_to_eva_ms_per_file: float = 10.0,
) -> dict[str, Any]:
    """Run 5-fold cross-project Tier 1 GBDT vs Tier 2 CFG+WTO GNN ablation."""
    idx_folds = cross_project_kfold_index_splits(samples, n_folds=n_folds, seed=seed)

    # Parse all graphs once while timing serialization/parse overhead.
    t_parse_start = time.perf_counter()
    parsed_graphs: list[ParsedCFGGraph] = [parse_cfg_wto_graph(s, max_nodes=max_nodes) for s in samples]
    graph_parse_total_ms = (time.perf_counter() - t_parse_start) * 1000.0

    cil_vecs = [_sample_feature_vector(s, feature_dim=32) for s in samples]
    native_count = sum(1 for g in parsed_graphs if g.is_native)
    fallback_count = len(parsed_graphs) - native_count
    uses_fallback = fallback_count > 0

    distinct_files = len({str(s.get("target_id", "") or _sample_project_key(s)) for s in samples})
    n_files = max(1, distinct_files)
    n_fns = max(1, len(samples))
    fns_per_file = float(n_fns) / float(n_files)

    y_true: dict[str, list[int]] = {d: [] for d in domains}
    y_prob_t1: dict[str, list[float]] = {d: [] for d in domains}
    y_prob_t2: dict[str, list[float]] = {d: [] for d in domains}
    y_pred_t1: dict[str, list[int]] = {d: [] for d in domains}
    y_pred_t2: dict[str, list[int]] = {d: [] for d in domains}
    fp_costs_by_dom: dict[str, list[float]] = {d: [] for d in domains}
    high_cost_flags: list[bool] = []
    fold_summaries: list[dict[str, Any]] = []

    t1_py_infer_total_ms = 0.0
    t2_py_infer_total_ms = 0.0
    t1_total_comparisons = 0
    t2_total_macs = 0
    total_nodes = sum(g.n_nodes for g in parsed_graphs)
    total_edges = sum(g.n_edges for g in parsed_graphs)

    for fold_idx, (train_idx, test_idx) in enumerate(idx_folds):
        train_samples = [samples[i] for i in train_idx]
        test_samples = [samples[i] for i in test_idx]
        train_projs = sorted({_sample_project_key(s) for s in train_samples})
        test_projs = sorted({_sample_project_key(s) for s in test_samples})
        if not set(train_projs).isdisjoint(set(test_projs)):
            raise AssertionError("Project leakage detected in Tier 2 ablation folds")

        # Train Tier 1 GBDT on train_idx
        t1_heads = train_gbdt_ensemble(
            train_samples,
            domains=domains,
            n_estimators=n_estimators,
            max_depth=max_depth,
            learning_rate=learning_rate,
            l2_reg=gbdt_l2_reg,
            min_child_weight=min_child_weight,
            pos_weight_cap=pos_weight_cap,
            cost_weight_negatives=cost_weight_negatives,
        )

        # Train Tier 2 GNN on exact same train_idx
        gnn = CompactGraphSAGEModel(
            domains=domains,
            hidden_dim=hidden_dim,
            fuse_cil_features=fuse_cil_features,
            seed=seed + fold_idx,
        )
        train_labels = {d: [int(samples[i].get("labels", {}).get(d, 0)) for i in train_idx] for d in domains}
        train_neg_w: dict[str, list[float]] | None = None
        if cost_weight_negatives:
            train_neg_w = {
                d: [1.0 + math.log1p(compute_sample_fp_cost(samples[i], d)) for i in train_idx] for d in domains
            }
        gnn.fit(
            [parsed_graphs[i] for i in train_idx],
            [cil_vecs[i] for i in train_idx],
            train_labels,
            epochs=epochs,
            lr=lr,
            l2_reg=l2_reg,
            pos_weight_cap=pos_weight_cap,
            neg_weights_by_domain=train_neg_w,
            seed=seed + fold_idx,
        )

        # Evaluate Tier 1 on test_idx (timed)
        t1_start = time.perf_counter()
        fold_t1_probs: list[dict[str, float]] = []
        for i in test_idx:
            vec = cil_vecs[i]
            probs_i: dict[str, float] = {}
            for dom in domains:
                head = t1_heads[dom]
                probs_i[dom] = head.predict_proba(vec)
                t1_total_comparisons += _count_tree_comparisons(head, vec)
            fold_t1_probs.append(probs_i)
        t1_py_infer_total_ms += (time.perf_counter() - t1_start) * 1000.0

        # Evaluate Tier 2 on test_idx (timed)
        t2_start = time.perf_counter()
        fold_t2_probs: list[dict[str, float]] = []
        for i in test_idx:
            g = parsed_graphs[i]
            fold_t2_probs.append(gnn.predict_proba_dict(g, cil_vecs[i]))
            t2_total_macs += gnn.estimate_macs(g)
        t2_py_infer_total_ms += (time.perf_counter() - t2_start) * 1000.0

        for local_pos, i in enumerate(test_idx):
            s = samples[i]
            lbls = s.get("labels", {})
            high_cost_flags.append(is_high_cost_sample(s))
            p1_map = fold_t1_probs[local_pos]
            p2_map = fold_t2_probs[local_pos]
            for dom in domains:
                y_true[dom].append(int(lbls.get(dom, 0)))
                fp_costs_by_dom[dom].append(compute_sample_fp_cost(s, dom))
                y_prob_t1[dom].append(p1_map[dom])
                y_prob_t2[dom].append(p2_map[dom])
                y_pred_t1[dom].append(1 if p1_map[dom] >= 0.5 else 0)
                y_pred_t2[dom].append(1 if p2_map[dom] >= 0.5 else 0)

        fold_summaries.append(
            {
                "fold": fold_idx,
                "train_projects": train_projs,
                "test_projects": test_projs,
                "train_samples": len(train_idx),
                "test_samples": len(test_idx),
            }
        )

    calibrated_t1: dict[str, float] = {}
    calibrated_t2: dict[str, float] = {}
    if calibrate_thresholds:
        for dom in domains:
            beta = DEFAULT_DOMAIN_FBETA.get(dom, 0.6)
            max_fpr = DEFAULT_DOMAIN_FPR_CAPS.get(dom, 0.02)
            min_th = DEFAULT_DOMAIN_MIN_THRESHOLD.get(dom, 0.35)
            costs = fp_costs_by_dom[dom]
            th1 = calibrate_probability_threshold(
                y_true[dom],
                y_prob_t1[dom],
                beta=beta,
                max_fpr=max_fpr,
                fp_costs=costs,
                tp_gain=tp_gain,
                fp_penalty=fp_penalty,
                min_threshold=min_th,
            )
            th2 = calibrate_probability_threshold(
                y_true[dom],
                y_prob_t2[dom],
                beta=beta,
                max_fpr=max_fpr,
                fp_costs=costs,
                tp_gain=tp_gain,
                fp_penalty=fp_penalty,
                min_threshold=min_th,
            )
            calibrated_t1[dom] = th1
            calibrated_t2[dom] = th2
            y_pred_t1[dom] = [1 if p >= th1 else 0 for p in y_prob_t1[dom]]
            y_pred_t2[dom] = [1 if p >= th2 else 0 for p in y_prob_t2[dom]]

    t1_metrics = evaluate_multilabel_predictions(
        y_true,
        y_pred_t1,
        y_prob_by_domain=y_prob_t1,
        fp_costs_by_domain=fp_costs_by_dom,
        high_cost_flags=high_cost_flags,
        tp_gain=tp_gain,
        fp_penalty=fp_penalty,
    )
    t2_metrics = evaluate_multilabel_predictions(
        y_true,
        y_pred_t2,
        y_prob_by_domain=y_prob_t2,
        fp_costs_by_domain=fp_costs_by_dom,
        high_cost_flags=high_cost_flags,
        tp_gain=tp_gain,
        fp_penalty=fp_penalty,
    )

    # Measured Python and estimated native OCaml latency accounting
    t1_py_ms_per_fn = t1_py_infer_total_ms / float(n_fns)
    t2_parse_ms_per_fn = graph_parse_total_ms / float(n_fns)
    t2_py_infer_ms_per_fn = t2_py_infer_total_ms / float(n_fns)
    t2_py_total_ms_per_fn = t2_parse_ms_per_fn + t2_py_infer_ms_per_fn

    t1_avg_comps_per_fn = float(t1_total_comparisons) / float(n_fns)
    t2_avg_macs_per_fn = float(t2_total_macs) / float(n_fns)
    avg_nodes_per_fn = float(total_nodes) / float(n_fns)
    avg_edges_per_fn = float(total_edges) / float(n_fns)

    # Native OCaml 5.5 cost estimates:
    # - Tier 1 tree branch comparison: ~2.5 ns/comparison
    # - Tier 2 graph extraction/serialization in CIL: ~2.0 us/node + 1.0 us/edge
    # - Tier 2 OCaml float MAC: ~1.2 ns/MAC
    t1_ocaml_infer_ms_per_fn = t1_avg_comps_per_fn * 2.5e-6
    t2_ocaml_graph_extract_ms_per_fn = avg_nodes_per_fn * 2.0e-3 + avg_edges_per_fn * 1.0e-3
    t2_ocaml_infer_ms_per_fn = t2_avg_macs_per_fn * 1.2e-6

    t1_pipeline_ms_per_file = base_cil_extract_ms_per_file + t1_ocaml_infer_ms_per_fn * fns_per_file
    t2_pipeline_ms_per_file = (
        base_cil_extract_ms_per_file + (t2_ocaml_graph_extract_ms_per_fn + t2_ocaml_infer_ms_per_fn) * fns_per_file
    )

    t1_eva_fp_ms_per_file = (float(t1_metrics["total_weighted_fp_cost"]) / float(n_files)) * fp_cost_to_eva_ms_per_file
    t2_eva_fp_ms_per_file = (float(t2_metrics["total_weighted_fp_cost"]) / float(n_files)) * fp_cost_to_eva_ms_per_file
    t1_est_e2e_ms_per_file = t1_pipeline_ms_per_file + t1_eva_fp_ms_per_file
    t2_est_e2e_ms_per_file = t2_pipeline_ms_per_file + t2_eva_fp_ms_per_file

    gate3 = evaluate_gate3_verdict(
        tier1_metrics=t1_metrics,
        tier2_metrics=t2_metrics,
        tier1_est_e2e_ms_per_file=t1_est_e2e_ms_per_file,
        tier2_est_e2e_ms_per_file=t2_est_e2e_ms_per_file,
        uses_synthetic_fallback_graphs=uses_fallback,
    )

    return {
        "schema_version": "2.0",
        "kind": "cil_heuristics_tier2_gnn_ablation",
        "metadata": {
            "sample_count": len(samples),
            "file_count": n_files,
            "n_folds": len(idx_folds),
            "seed": seed,
            "hidden_dim": hidden_dim,
            "epochs": epochs,
            "lr": lr,
            "l2_reg": l2_reg,
            "max_nodes": max_nodes,
            "fuse_cil_features": fuse_cil_features,
            "calibrate_thresholds": calibrate_thresholds,
            "cost_weight_negatives": cost_weight_negatives,
            "native_graph_sample_count": native_count,
            "fallback_graph_sample_count": fallback_count,
            "uses_synthetic_fallback_graphs": uses_fallback,
            "avg_nodes_per_fn": round(avg_nodes_per_fn, 3),
            "avg_edges_per_fn": round(avg_edges_per_fn, 3),
        },
        "folds": fold_summaries,
        "tier1_gbdt": {
            "metrics": t1_metrics,
            "calibrated_thresholds": calibrated_t1 if calibrate_thresholds else None,
        },
        "tier2_gnn": {
            "metrics": t2_metrics,
            "calibrated_thresholds": calibrated_t2 if calibrate_thresholds else None,
        },
        "latency": {
            "tier1_py_infer_ms_per_fn": round(t1_py_ms_per_fn, 5),
            "tier1_py_infer_ms_per_file": round(t1_py_ms_per_fn * fns_per_file, 4),
            "tier2_graph_parse_ms_per_fn": round(t2_parse_ms_per_fn, 5),
            "tier2_graph_parse_ms_per_file": round(t2_parse_ms_per_fn * fns_per_file, 4),
            "tier2_py_infer_ms_per_fn": round(t2_py_infer_ms_per_fn, 5),
            "tier2_py_infer_ms_per_file": round(t2_py_infer_ms_per_fn * fns_per_file, 4),
            "tier2_py_total_ms_per_fn": round(t2_py_total_ms_per_fn, 5),
            "tier2_py_total_ms_per_file": round(t2_py_total_ms_per_fn * fns_per_file, 4),
            "tier1_avg_tree_comparisons_per_fn": round(t1_avg_comps_per_fn, 2),
            "tier2_avg_macs_per_fn": round(t2_avg_macs_per_fn, 2),
            "tier1_est_ocaml_infer_ms_per_fn": round(t1_ocaml_infer_ms_per_fn, 6),
            "tier2_est_ocaml_graph_extract_ms_per_fn": round(t2_ocaml_graph_extract_ms_per_fn, 6),
            "tier2_est_ocaml_infer_ms_per_fn": round(t2_ocaml_infer_ms_per_fn, 6),
            "tier1_est_pipeline_ms_per_file": round(t1_pipeline_ms_per_file, 4),
            "tier2_est_pipeline_ms_per_file": round(t2_pipeline_ms_per_file, 4),
            "tier1_est_end_to_end_wall_ms_per_file": round(t1_est_e2e_ms_per_file, 4),
            "tier2_est_end_to_end_wall_ms_per_file": round(t2_est_e2e_ms_per_file, 4),
        },
        "gate3_decision": gate3,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Tier 2 compact CFG+WTO message-passing GNN ablation vs Tier 1 GBDT.")
    parser.add_argument("--dataset", required=True, help="Input JSON dataset (v1 or v2 with cfg_wto_graph).")
    parser.add_argument(
        "--out",
        default="",
        help="Optional JSON path for ablation report (e.g. realworld-benchmark/reports/cil_heuristics_tier2_ablation.json).",
    )
    parser.add_argument("--folds", type=int, default=5)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--hidden-dim", type=int, default=12)
    parser.add_argument("--epochs", type=int, default=12)
    parser.add_argument("--lr", type=float, default=0.05)
    parser.add_argument("--l2-reg", type=float, default=1e-3)
    parser.add_argument("--max-nodes", type=int, default=128)
    parser.add_argument("--no-fuse-cil", action="store_true", help="Disable concatenating 32 CIL features at readout.")
    parser.add_argument("--n-estimators", type=int, default=16)
    parser.add_argument("--max-depth", type=int, default=3)
    parser.add_argument("--learning-rate", type=float, default=0.2)
    parser.add_argument("--pos-weight-cap", type=float, default=8.0)
    parser.add_argument("--no-calibrate-thresholds", action="store_true")
    parser.add_argument("--no-cost-weight-negatives", action="store_true")
    args = parser.parse_args(argv)

    dataset = load_dataset(args.dataset)
    samples = dataset["samples"]
    feature_schema = detect_dataset_feature_schema(dataset)

    report = run_tier2_ablation(
        samples,
        n_folds=args.folds,
        seed=args.seed,
        hidden_dim=args.hidden_dim,
        epochs=args.epochs,
        lr=args.lr,
        l2_reg=args.l2_reg,
        max_nodes=args.max_nodes,
        fuse_cil_features=not args.no_fuse_cil,
        n_estimators=args.n_estimators,
        max_depth=args.max_depth,
        learning_rate=args.learning_rate,
        pos_weight_cap=args.pos_weight_cap,
        calibrate_thresholds=not args.no_calibrate_thresholds,
        cost_weight_negatives=not args.no_cost_weight_negatives,
    )
    report["metadata"]["feature_schema_version"] = feature_schema

    if args.out:
        out_p = pathlib.Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    summary = {
        "verdict": report["gate3_decision"]["verdict"],
        "uses_synthetic_fallback_graphs": report["metadata"]["uses_synthetic_fallback_graphs"],
        "tier1_utility": report["tier1_gbdt"]["metrics"]["total_cost_penalized_utility"],
        "tier2_utility": report["tier2_gnn"]["metrics"]["total_cost_penalized_utility"],
        "tier1_macro_f1": report["tier1_gbdt"]["metrics"]["macro_f1_active_domains"],
        "tier2_macro_f1": report["tier2_gnn"]["metrics"]["macro_f1_active_domains"],
        "tier1_est_e2e_ms_per_file": report["latency"]["tier1_est_end_to_end_wall_ms_per_file"],
        "tier2_est_e2e_ms_per_file": report["latency"]["tier2_est_end_to_end_wall_ms_per_file"],
    }
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
