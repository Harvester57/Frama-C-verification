#!/usr/bin/env python3
"""Assemble s2_bottleneck_profile.json from v6 baseline + offline profiler runs."""

from __future__ import annotations

import argparse
import json
import pathlib
import statistics
from typing import Any

DOMAINS = (
    "cvalue",
    "sign",
    "equality",
    "symbolic-locs",
    "taint",
    "octagon",
    "gauges",
    "bitwise",
    "multidim",
)


def safe_ratio(num: float | None, den: float | None) -> float | None:
    if num is None or den is None or den <= 0.0:
        return None
    return round(num / den, 4)


def compact_profile(entry: dict[str, Any]) -> dict[str, Any]:
    ps = entry.get("profile_summary") or {}
    return {
        "exit_code": entry.get("exit_code"),
        "timed_out": entry.get("timed_out"),
        "wall_s": entry.get("wall_s"),
        "rss_mib": entry.get("rss_mib"),
        "terminated_by": ps.get("terminated_by"),
        "cpu_time_s": ps.get("cpu_time_s"),
        "gc": ps.get("gc") or entry.get("gc"),
        "cpu_summary": ps.get("cpu_summary"),
        "alloc_summary": ps.get("alloc_summary"),
        "top_cpu_self_files": (ps.get("top_cpu_self_files") or [])[:8],
        "top_cpu_self_frames": (ps.get("top_cpu_self_frames") or [])[:8],
        "top_cpu_incl_frames": (ps.get("top_cpu_incl_frames") or [])[:6],
        "top_cpu_chains": (ps.get("top_cpu_chains") or [])[:4],
        "top_alloc_self_files": (ps.get("top_alloc_self_files") or [])[:6],
        "top_alloc_self_frames": (ps.get("top_alloc_self_frames") or [])[:6],
        "top_alloc_chains": (ps.get("top_alloc_chains") or [])[:3],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--v5-report", required=True)
    ap.add_argument("--v6-report", required=True)
    ap.add_argument("--prof-verified", required=True)
    ap.add_argument("--prof-vanilla", required=True)
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()

    v5 = json.loads(pathlib.Path(args.v5_report).read_text(encoding="utf-8"))
    v6 = json.loads(pathlib.Path(args.v6_report).read_text(encoding="utf-8"))
    pver = json.loads(pathlib.Path(args.prof_verified).read_text(encoding="utf-8"))
    pvan = json.loads(pathlib.Path(args.prof_vanilla).read_text(encoding="utf-8"))

    # Baseline summary comparison (v5 vs v6)
    by_profile_cmp: dict[str, Any] = {}
    for prof in ("core-eva-rte", "full-domains-eva", "full-domains-eva-no-multidim", "wp-and-slicing"):
        by_profile_cmp[prof] = {
            "v5_stagec": v5["axis3_scaling"]["by_profile"].get(prof, {}),
            "v6_baseline": v6["axis3_scaling"]["by_profile"].get(prof, {}),
        }

    timeouts_v6: list[dict[str, Any]] = []
    slowdowns_v6: list[dict[str, Any]] = []
    for r in v6["results"]:
        van = r["vanilla"]
        ver = r["verified"]
        rat = r.get("ratios") or {}
        gc = rat.get("gc_ratios") or {}
        wr = rat.get("wall_median_ratio")
        row = {
            "target_id": r["target_id"],
            "loc_bucket": r["loc_bucket"],
            "profile": r["profile"],
            "vanilla_wall_s": van.get("wall_median_s"),
            "verified_wall_s": ver.get("wall_median_s"),
            "wall_ratio": wr,
            "rss_ratio": rat.get("rss_median_ratio"),
            "minor_words_ratio": gc.get("minor_words"),
            "major_words_ratio": gc.get("major_words"),
            "vanilla_rc": van.get("exit_code"),
            "verified_rc": ver.get("exit_code"),
            "verified_timed_out": bool(ver.get("timed_out")) or ver.get("exit_code") == 124,
        }
        if row["verified_timed_out"]:
            timeouts_v6.append(row)
        elif wr is not None and wr > 1.3:
            slowdowns_v6.append(row)

    # 12-target x 8-domain paired standalone ablation matrix
    ablation_matrix: dict[str, dict[str, Any]] = {}
    dom_wall_ratios: dict[str, list[float]] = {d: [] for d in DOMAINS}
    dom_minor_ratios: dict[str, list[float]] = {d: [] for d in DOMAINS}
    dom_major_ratios: dict[str, list[float]] = {d: [] for d in DOMAINS}
    dom_timeouts: dict[str, list[str]] = {d: [] for d in DOMAINS}

    for tid in pver["selected_targets"]:
        ablation_matrix[tid] = {}
        ver_cv_wall = pver["ablation"][tid]["cvalue"]["wall_s"]
        for d in DOMAINS:
            rv = pver["ablation"][tid][d]
            rn = pvan["ablation"][tid][d]
            gcv = rv.get("gc") or {}
            gcn = rn.get("gc") or {}
            w_rat = None if rv["timed_out"] else safe_ratio(rv["wall_s"], rn["wall_s"])
            m_rat = None if rv["timed_out"] else safe_ratio(gcv.get("minor_words"), gcn.get("minor_words"))
            j_rat = None if rv["timed_out"] else safe_ratio(gcv.get("major_words"), gcn.get("major_words"))
            r_rat = safe_ratio(rv.get("rss_mib"), rn.get("rss_mib"))
            inc_cv = None if rv["timed_out"] else safe_ratio(rv["wall_s"], ver_cv_wall)
            if rv["timed_out"]:
                dom_timeouts[d].append(tid)
            else:
                if w_rat is not None:
                    dom_wall_ratios[d].append(w_rat)
                if m_rat is not None:
                    dom_minor_ratios[d].append(m_rat)
                if j_rat is not None:
                    dom_major_ratios[d].append(j_rat)
            ablation_matrix[tid][d] = {
                "vanilla_wall_s": rn["wall_s"],
                "verified_wall_s": rv["wall_s"],
                "verified_timed_out": rv["timed_out"],
                "wall_ratio": w_rat,
                "incremental_over_verified_cvalue": inc_cv,
                "rss_ratio": r_rat,
                "minor_words_ratio": m_rat,
                "major_words_ratio": j_rat,
                "verified_gc": gcv,
                "vanilla_gc": gcn,
            }

    ablation_summary: dict[str, Any] = {}
    for d in DOMAINS:
        wr = dom_wall_ratios[d]
        mr = dom_minor_ratios[d]
        jr = dom_major_ratios[d]
        ablation_summary[d] = {
            "completed_count": len(wr),
            "timeout_count_at_90s": len(dom_timeouts[d]),
            "timeout_targets": dom_timeouts[d],
            "wall_ratio_median": round(statistics.median(wr), 4) if wr else None,
            "wall_ratio_max": round(max(wr), 4) if wr else None,
            "minor_words_ratio_median": round(statistics.median(mr), 4) if mr else None,
            "major_words_ratio_median": round(statistics.median(jr), 4) if jr else None,
        }

    # Leave-one-out matrix on 6 full-domains-eva timeout targets
    loo_matrix: dict[str, dict[str, Any]] = {}
    for tid, runs in pver.get("leave_one_out", {}).items():
        loo_matrix[tid] = {
            lbl: {
                "exit_code": r["exit_code"],
                "timed_out": r["timed_out"],
                "wall_s": r["wall_s"],
                "rss_mib": r["rss_mib"],
            }
            for lbl, r in runs.items()
        }

    # Compact deep profiles (verified + vanilla)
    deep_verified: dict[str, dict[str, Any]] = {
        tid: {lbl: compact_profile(r) for lbl, r in runs.items()} for tid, runs in pver.get("deep_profiles", {}).items()
    }
    deep_vanilla: dict[str, dict[str, Any]] = {
        tid: {lbl: compact_profile(r) for lbl, r in runs.items()} for tid, runs in pvan.get("deep_profiles", {}).items()
    }

    ranked_bottlenecks = [
        {
            "rank": 1,
            "id": "s2_dropin_bridge_make_ptree_hc_collision_and_destr",
            "layer": "S2",
            "severity": "blocker",
            "title": "Dropin_bridge.Make_ptree_hc catastrophic hash collision and P.destr variant allocation across 5/8 verified Eva domains",
            "affected_domains": [
                "verified-multidim",
                "verified-sign",
                "verified-symbolic-locs",
                "verified-bitwise",
                "verified-taint",
            ],
            "files_and_functions": [
                "dropin-integration/eva_plugins/common/dropin_bridge.ml:Make_ptree_hc.root_hash (fork plugins/verified_eva_domains/src/dropin_bridge.ml:686-690)",
                "dropin-integration/eva_plugins/common/dropin_bridge.ml:Make_ptree_hc.node_hash (fork:692-698)",
                "dropin-integration/eva_plugins/common/dropin_bridge.ml:Make_ptree_hc.Weak_node.equal (fork:701-709)",
                "plugins/verified_eva_domains/src/verified_multidim.ml:17 (pt_destr, Map_hc, Ps_hc)",
                "plugins/verified_eva_domains/src/verified_sign.ml:114 (Tree_hc.destr)",
                "plugins/verified_eva_domains/src/verified_symbolic_locs.ml:23 (pt_destr, Val_hc, Zone_hc, Bmap_hc)",
                "plugins/verified_eva_domains/src/verified_bitwise.ml:185 (Tree_hc)",
                "plugins/verified_eva_domains/src/verified_taint.ml:38 (Tz_hc, Ss_hc, Mt_hc)",
            ],
            "empirical_evidence": {
                "tweetnacl_crypto_single_multidim_cpu_pct": 86.68,
                "tweetnacl_crypto_single_multidim_minor_alloc_pct": 85.7,
                "tweetnacl_crypto_full_domains_wall_ratio": 35.401,
                "tweetnacl_crypto_full_domains_cpu_pct": 75.59,
                "oscs_chrony_full_domains_cpu_pct": 53.33,
                "oscs_jsmn_full_domains_cpu_pct": 68.01,
                "oscs_x509_parser_single_sign_wall_ratio": 7.37,
                "oscs_x509_parser_single_sign_cpu_pct": 65.27,
                "oscs_x509_parser_single_symbolic_locs_cpu_pct": 74.98,
                "oscs_x509_parser_no_md_cpu_pct": 50.05,
                "oscs_miniz_no_md_cpu_pct": 37.36,
            },
            "root_cause": (
                "Make_ptree_hc.root_hash hashes Branch(p, b, _, _) solely from (p, b) without incorporating "
                "child hashes or leaf values. Any Patricia tree with >=3 variables sharing a key set collides "
                "into one Weak.Make bucket, turning every Weak_node.merge into an O(N) scan over thousands of "
                "live states. Worse, Weak_node.equal calls P.destr on both nodes at every bucket slot, "
                "allocating polymorphic variants (`Branch ...) on the minor heap millions of times per second. "
                "In addition, all 5 domains lack binary-op memoization on (tag_a, tag_b) for join/is_included."
            ),
            "wave2_recommendations": [
                "Replace root_hash/node_hash in Dropin_bridge.Make_ptree_hc with O(1) bottom-up child-tag hashing (assigning canonical tags on intern or bounded value-sampling hash matching verified_gauges.ml:29-42) so distinct states over identical variable sets distribute uniformly across Weak.Make buckets.",
                "Eliminate P.destr polymorphic variant allocation in Make_ptree_hc by accepting zero-allocation structural equal_node / hash_node / is_empty callbacks (or inline canonical wrapper records matching src/lib/utils/hptmap.ml:90-95).",
                "Add a shared bounded direct-mapped Binary_cache keyed by (tag_a, tag_b) in Dropin_bridge for join, is_included, widen, and narrow across all 8 verified Eva domains.",
            ],
        },
        {
            "rank": 2,
            "id": "s1_lmap_bitwise_of_bo_nested_marshaling_regression",
            "layer": "S1",
            "severity": "blocker",
            "title": "Lmap_bitwise.Make_bitwise.of_bo -> Offsetmap.Make_bitwise.add_binding_intervals O(K^2 log K * |V|) double-marshaling loop",
            "affected_domains": ["cvalue", "core-eva-rte", "wp-and-slicing", "all-eva-profiles"],
            "files_and_functions": [
                "src/kernel/services/abstract_interp/lmap_bitwise.ml:238-260 (Make_bitwise.of_bo)",
                "src/kernel/services/abstract_interp/lmap_bitwise.ml:333-358 (Make_bitwise.add_binding)",
                "src/kernel/services/abstract_interp/offsetmap.ml:2597-2610 (Make_bitwise.of_bo)",
                "src/kernel/services/abstract_interp/offsetmap.ml:2642-2655 (Make_bitwise.add_binding_intervals)",
                "src/kernel/services/abstract_interp/offsetmap.ml:318,353-354 (Make.hash_internal, Make.nNode)",
                "src/kernel/services/abstract_interp/abstract_interp.ml:38-42 (Make_Generic_Lattice_Set.hash)",
            ],
            "empirical_evidence": {
                "oscs_jsmn_core_eva_rte_wall_ratio": 15.8876,
                "oscs_jsmn_core_eva_rte_minor_words_ratio": 32.93,
                "oscs_jsmn_cvalue_incl_cpu_pct": 70.17,
                "oscs_libspng_core_eva_rte_wall_ratio": 13.9277,
                "oscs_libspng_core_eva_rte_minor_words_ratio": 20.93,
                "oscs_libspng_cvalue_offsetmap_self_cpu_pct": 49.53,
                "oscs_microstrain_core_eva_rte_wall_ratio": 4.934,
                "oscs_microstrain_cvalue_incl_cpu_pct": 58.7,
                "oscs_jsmn_wp_and_slicing_new_timeout_incl_cpu_pct": 72.97,
            },
            "root_cause": (
                "Lmap_bitwise.add_binding converts LOffset.t -> bit_offsetmap via to_bo, runs "
                "Model_core_rocq.api_lmb_add_binding_base_step, and reconstructs LOffset.t via Lmap_bitwise.of_bo, "
                "which folds LOffset.add_binding_intervals over every interval in bo'. Because "
                "Offsetmap.Make_bitwise.add_binding_intervals itself calls to_bo -> api_bo_add_iset -> "
                "Offsetmap.Make_bitwise.of_bo, each interval re-flattens and rebuilds the entire offsetmap tree "
                "(O(K^2 log K) nNode calls), and each nNode calls V.hash = Make_Generic_Lattice_Set.hash which "
                "runs O(|V|) Set.fold (Hptmap_core_rocq.pt_fold) instead of O(1) Set.hash."
            ),
            "wave2_recommendations": [
                "Expose Offsetmap.Make_bitwise.of_bo (or call LOffset.add_binding_intervals once directly instead of folding it inside Lmap_bitwise.of_bo) to cut Lmap_bitwise.add_binding from O(K^2 log K) to O(K).",
                "In src/kernel/services/abstract_interp/abstract_interp.ml:38-42, replace Set.fold in Make_Generic_Lattice_Set.hash with O(1) Set.hash (already backed by Hptmap/Hptset node id), removing 8.9%-11.6% self CPU in pure cvalue.",
            ],
        },
        {
            "rank": 3,
            "id": "wp_gap_core_rocq_peano_nat_eqb",
            "layer": "WP",
            "severity": "blocker",
            "title": "Wp_gap_core_rocq.Nat.{eqb,leb,ltb,min} extracted as O(n) Peano unary recursion over OCaml int",
            "affected_domains": ["wp-and-slicing"],
            "files_and_functions": [
                "wp-gap-verified/rocq/Extract.v (missing Extract Inlined Constant Nat.{eqb,leb,ltb,min})",
                "src/verified_wp_gap_cores/wp_gap_core_rocq.ml:37-79 (Nat.eqb, Nat.leb, Nat.ltb, Nat.min)",
                "src/verified_wp_gap_cores/wp_gap_core_rocq.ml:651,713 (lookup_ra, tu_global_addrof)",
                "plugins/wp/src/RefUsage.ml:1061 (get_verified)",
            ],
            "empirical_evidence": {
                "oscs_papabench_wp_and_slicing_wall_ratio": 30.6097,
                "oscs_papabench_wp_and_slicing_minor_words_ratio": 510.4,
                "oscs_papabench_wp_cpu_pct": 89.11,
                "oscs_papabench_wp_minor_alloc_pct": 99.2,
                "mbedtls_core_wp_and_slicing_wall_ratio": 3.0,
                "mbedtls_core_wp_and_slicing_minor_words_ratio": 26.94,
                "mbedtls_core_wp_cpu_pct": 51.44,
                "mbedtls_core_wp_minor_alloc_pct": 91.8,
            },
            "root_cause": (
                "wp-gap-verified/rocq/Extract.v extracts nat to OCaml int without inlining Nat.eqb/leb/ltb/min, "
                "causing RefUsage.get_verified -> lookup_ra to compare CIL varinfo IDs by decrementing to 0 "
                "and allocating 2 closures per decrement."
            ),
            "wave2_recommendations": [
                'Add Extract Inlined Constant Nat.eqb => "(=)", Nat.leb => "(<=)", Nat.ltb => "(<)", Nat.min => "min" to wp-gap-verified/rocq/Extract.v, replay wp-gap-verified, and sync to frama-c-verified.',
            ],
        },
        {
            "rank": 4,
            "id": "s2_verified_equality_insert_itv_and_ephemeron_hash",
            "layer": "S2",
            "severity": "high",
            "title": "verified-equality quadratic insert_itv zone construction, polymorphic Hashtbl.hash in Ephemeron Tags, and uncached joins",
            "affected_domains": ["verified-equality"],
            "files_and_functions": [
                "plugins/verified_eva_domains/src/verified_equality.ml:39-43,120-124,182 (Make_hc.Tags & Make_ptree_hc.Tags using Hashtbl.hash; Dep_hc.hash)",
                "plugins/verified_eva_domains/src/verified_equality.ml:273-286 (zone_of_uncached folding insert_itv & z_join)",
                "plugins/verified_eva_domains/cores/equality_core_rocq.ml:511-520 (insert_itv)",
                "plugins/verified_eva_domains/cores/equality_core_rocq.ml:191,1049 (pt_find, lex_cmp)",
                "plugins/verified_eva_domains/src/verified_equality.ml:394-398 (uncached is_included/join/widen/narrow)",
            ],
            "empirical_evidence": {
                "standalone_median_wall_ratio": 3.4,
                "standalone_timeouts_at_90s": ["oscs_microstrain", "oscs_miniz", "oscs_x509_parser"],
                "oscs_libspng_insert_itv_cpu_pct": 10.9,
                "oscs_libspng_insert_itv_minor_alloc_pct": 18.1,
                "oscs_libspng_ephemeron_get_key_cpu_pct": 10.5,
                "oscs_x509_parser_equality_core_cpu_pct": 11.05,
                "oscs_chrony_incremental_over_cvalue": 2.36,
            },
            "root_cause": (
                "1) Verified_equality.Make_hc.Tags and Make_ptree_hc.Tags key Ephemeron.K1 on (==) with "
                "polymorphic Hashtbl.hash, traversing whole sym_expr/zone/ptree terms on every tag_of lookup "
                "inside Eqs_hc.hash and Dep_hc.hash. "
                "2) zone_of_uncached folds C.insert_itv and C.z_join over lists that Dropin_bridge.zone_to_core "
                "already sorted, turning zone marshaling and interval joins into O(N^2) recursion. "
                "3) api_eqd_join_fast_hc and api_eqd_is_included_hc lack binary-op memoization."
            ),
            "wave2_recommendations": [
                "Replace polymorphic Hashtbl.hash in Verified_equality.{Make_hc,Make_ptree_hc}.Tags with O(1) structural/child-tag hashing and eliminate per-bucket tag_of Ephemeron probes inside Dep_hc.hash/Eqs_hc.hash.",
                "In verified_equality.ml:273-286, construct C.ZMap and C.IItvList directly from Dropin_bridge.zone_to_core's already-sorted output (and add O(N+M) linear merge for interval unions in Equality_core).",
                "Memoize api_eqd_join_fast_hc and api_eqd_is_included_hc by (Eqs_hc.tag_of, Dep_hc.tag_of).",
            ],
        },
        {
            "rank": 5,
            "id": "s1_hptmap_intern_core_and_s2_marshaling_guards",
            "layer": "S1/S2",
            "severity": "medium",
            "title": "Kernel Hptmap.intern_core steady-state cost + S2 adapter round-trip checks, uncached zone_of_mz, and missing empty-state fast paths",
            "affected_domains": [
                "cvalue",
                "verified-multidim",
                "verified-symbolic-locs",
                "verified-octagon",
                "verified-gauges",
            ],
            "files_and_functions": [
                "src/lib/utils/hptmap.ml:906-943 (Make_internal.resolve, rebuild, intern_core)",
                "plugins/verified_eva_domains/src/dropin_bridge.ml:164,205,305,392 (ival_to_bounds, fval_to_bits, zone_to_core, cval_to_core_checked round-trip inclusion guards)",
                "plugins/verified_eva_domains/src/verified_symbolic_locs.ml:218,220,350-351 (cval_of_v round-trip, uncached zone_of_mz, missing C.api_top guard in extract_expr/extract_lval)",
                "plugins/verified_eva_domains/src/verified_multidim.ml:27-37,349-355,464-479 (Mem_hc polymorphic Hashtbl.hash/=, missing empty-map guard in extract_lval, join_hook allocating set Domain.key top when sa == sb)",
            ],
            "empirical_evidence": {
                "hptmap_intern_core_self_cpu_pct_range": "2.2%-7.8%",
                "oscs_x509_parser_single_octagon_hptmap_file_cpu_pct": 15.38,
                "oscs_x509_parser_single_octagon_intern_core_self_cpu_pct": 7.8,
                "oscs_2048_no_md_hptmap_file_cpu_pct": 5.88,
            },
            "root_cause": (
                "Steady-state overhead visible once Ranks #1-#4 are removed: (a) Hptmap.intern_core resolves "
                "fresh raw_tree nodes via trail search and fresh list prepend on every update; (b) Dropin_bridge "
                "re-constructs full Ival/Fval/Memory_zone/Cvalue.V objects on every conversion solely to check "
                "round-trip inclusion; (c) verified_symbolic_locs omits ZoneMemo caching and lowers expressions "
                "even when state == C.api_top; (d) verified_multidim uses deep Hashtbl.hash on C.mem in entry_hash, "
                "does not short-circuit extract_lval on C.Empty, and join_hook replaces Domain.key with top even "
                "when sa == sb (breaking outer Product physical equality)."
            ),
            "wave2_recommendations": [
                "In verified_multidim.ml:464-479, short-circuit join_hook when a == b (return a directly) and when equal_state sa sb (avoid allocating fresh closures/oracles and avoid calling set Domain.key top on both sides if sa == sb == top); replace Mem_hc's polymorphic Hashtbl.hash in entry_hash with an O(1) Mem_hc.tag_of; fast-path extract_lval when state.cm_map == C.Empty.",
                "In verified_symbolic_locs.ml:350-351, fast-path extract_expr and extract_lval when state == C.api_top (or state.sl_values == C.Empty); memoize zone_of_mz via Dropin_bridge.Make_project_ephemeron_cache.",
                "In dropin_bridge.ml:148-166,266-307, skip redundant round-trip reconstruction on exact singleton/bounded-interval/single-base fast paths (keeping defensive fallback only on non-trivial/imprecise cases) and cache zone_to_core.",
                "In src/lib/utils/hptmap.ml:906-943, optimize intern_core fast path for single-branch updates to avoid per-node fr.fresh list allocations and trail rescans.",
            ],
        },
    ]

    report = {
        "schema_version": "1.0",
        "metadata": {
            "baseline_report": "realworld-benchmark/reports/realworld_bench_v6_baseline_report.json",
            "v5_reference_report": "realworld-benchmark/reports/realworld_bench_v5_stagec_report.json",
            "vanilla_commit": v6["metadata"].get("framac_commit"),
            "verified_commit": v6["metadata"].get("verified_commit"),
            "framac_version": v6["metadata"].get("framac_version"),
            "docker_image": v6["metadata"].get("docker_image"),
            "profiler": "dropin_profile.cmxs (ITIMER_PROF 100 Hz CPU + Gc.Memprof 1e-5 + Gc.quick_stat + SIGTERM flush)",
            "profiled_targets_count": len(pver["selected_targets"]),
            "profiled_targets": pver["selected_targets"],
        },
        "v6_baseline_summary": {
            "by_profile_v5_vs_v6": by_profile_cmp,
            "axis1_soundness": {k: v for k, v in v6["axis1_soundness"].items() if not isinstance(v, list)},
            "axis2_stability": {k: v for k, v in v6["axis2_stability"].items() if not isinstance(v, list)},
            "verified_timeouts_count": len(timeouts_v6),
            "verified_timeouts": timeouts_v6,
            "slowdowns_gt_1_3x_count": len(slowdowns_v6),
            "slowdowns_gt_1_3x": slowdowns_v6,
        },
        "standalone_ablation_12x8": {
            "timeout_s": 90,
            "summary_by_domain": ablation_summary,
            "per_target": ablation_matrix,
        },
        "leave_one_out_6x8": {
            "timeout_s": 90,
            "per_target": loo_matrix,
        },
        "ranked_bottlenecks": ranked_bottlenecks,
        "deep_profiles_verified": deep_verified,
        "deep_profiles_vanilla": deep_vanilla,
    }

    out_path = pathlib.Path(args.out_json)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"[build_bottleneck_report] wrote {out_path} ({out_path.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
