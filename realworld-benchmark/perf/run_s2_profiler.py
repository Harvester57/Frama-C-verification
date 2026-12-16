#!/usr/bin/env python3
"""Per-domain ablation and OCaml CPU/Memprof/GC profiler for verified Eva S2 domains.

Runs offline inside framac-realworld-corpus:local (--network=none) using
dropin_profile.cmxs (DROPIN_PROFILE_OUT + exec_prof.py ITIMER_PROF) to isolate:
  1. Per-domain standalone overhead (cvalue,verified-<d> vs cvalue,<d>).
  2. Leave-one-out multi-domain interaction on full-domains-eva timeouts.
  3. Exact OCaml CPU callstack hotspots (self & inclusive by file/function/chain).
  4. Exact OCaml Gc.Memprof allocation hotspots (minor, major, promoted words).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys
import time
from typing import Any

_THIS_DIR = pathlib.Path(__file__).resolve().parent
_BENCH_DIR = _THIS_DIR.parent
if str(_BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(_BENCH_DIR))

import analyze_bench as ab  # noqa: E402

DOMAINS: tuple[tuple[str, str, str], ...] = ab.SINGLE_DOMAIN_PAIRS
ALL_VERIFIED_NAMES: tuple[str, ...] = tuple(v.split(",", 1)[1] for _, _, v in DOMAINS)
ALL_VANILLA_NAMES: tuple[str, ...] = tuple(v.split(",", 1)[1] for _, v, _ in DOMAINS)

S2_MODULE_PREFIXES = (
    "plugins/verified_eva_domains/",
    "src/verified_",
    "src/lib/utils/hptmap",
    "src/kernel/services/abstract_interp/",
    "plugins/eva/src/engine/",
    "plugins/eva/src/domains/",
)


def parse_rss_mib(stderr: str) -> float | None:
    m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", stderr)
    return round(int(m.group(1)) / 1024.0, 2) if m else None


def run_profiled(
    cmd: list[str],
    cwd: str,
    timeout_s: int,
    gc_path: pathlib.Path,
    profile_path: pathlib.Path | None,
    cpu_hz: float = 100.0,
    alloc_rate: float = 1e-5,
) -> dict[str, Any]:
    for p in (gc_path, profile_path):
        if p is not None and p.exists():
            p.unlink()
    env = os.environ.copy()
    env["DROPIN_GC_OUT"] = str(gc_path)
    if profile_path is not None:
        env["DROPIN_PROFILE_OUT"] = str(profile_path)
        env["DROPIN_PROFILE_ALLOC_RATE"] = str(alloc_rate)
        env["DROPIN_PROFILE_DEPTH"] = "24"
        env["DROPIN_PROFILE_TOP"] = "80"
        env["DROPIN_PROFILE_CPU_SIG"] = "1" if cpu_hz > 0 else "0"
        env["DROPIN_PROFILE_GC_ALARM"] = "1"
        exec_prof = str(_THIS_DIR / "exec_prof.py")
        wrapped = [
            "/usr/bin/time",
            "-v",
            "timeout",
            "--kill-after=5",
            str(timeout_s),
            sys.executable,
            exec_prof,
            str(cpu_hz),
            *cmd,
        ]
    else:
        env.pop("DROPIN_PROFILE_OUT", None)
        wrapped = [
            "/usr/bin/time",
            "-v",
            "timeout",
            "--kill-after=5",
            str(timeout_s),
            *cmd,
        ]

    t0 = time.monotonic()
    proc = subprocess.run(
        wrapped,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        errors="replace",
    )
    wall_s = round(time.monotonic() - t0, 4)
    rss_mib = parse_rss_mib(proc.stderr)
    gc_data = None
    if gc_path.exists():
        try:
            gc_data = json.loads(gc_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            gc_data = None
    prof_data = None
    if profile_path is not None and profile_path.exists():
        try:
            prof_data = json.loads(profile_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            prof_data = None

    eva_info = ab.parse_eva_and_wp_stdout(proc.stdout)
    exc_cls, exc_excerpt = ab.classify_exception(proc.stdout, proc.stderr, proc.returncode)
    return {
        "exit_code": proc.returncode,
        "timed_out": proc.returncode == 124,
        "wall_s": wall_s,
        "rss_mib": rss_mib,
        "exception_class": exc_cls,
        "exception_excerpt": exc_excerpt,
        "gc": gc_data,
        "eva": {
            "functions_analyzed": eva_info["functions_analyzed"],
            "statements_reached": eva_info["statements_reached"],
            "alarms_total": eva_info["alarms_total"],
        },
        "profile_file": str(profile_path) if (profile_path and prof_data is not None) else None,
        "profile_summary": summarize_profile(prof_data) if prof_data is not None else None,
    }


def summarize_profile(p: dict[str, Any]) -> dict[str, Any]:
    return {
        "terminated_by": p.get("terminated_by"),
        "cpu_time_s": p.get("cpu_time_s"),
        "gc": p.get("gc"),
        "cpu_summary": p.get("cpu_summary"),
        "alloc_summary": p.get("alloc_summary"),
        "top_cpu_self_files": p.get("cpu_self_by_file", [])[:15],
        "top_cpu_incl_files": p.get("cpu_incl_by_file", [])[:15],
        "top_cpu_self_frames": p.get("cpu_self_by_frame", [])[:25],
        "top_cpu_incl_frames": p.get("cpu_incl_by_frame", [])[:20],
        "top_cpu_chains": p.get("cpu_top_chains", [])[:15],
        "top_alloc_self_files": p.get("alloc_self_by_file", [])[:15],
        "top_alloc_incl_files": p.get("alloc_incl_by_file", [])[:15],
        "top_alloc_self_frames": p.get("alloc_self_by_frame", [])[:25],
        "top_alloc_chains": p.get("alloc_top_chains", [])[:15],
        "gc_alarm_total": p.get("gc_alarm_total", 0),
    }


def build_eva_cmd(
    target: dict[str, Any],
    work_dir: str,
    plugin_cmxs: pathlib.Path,
    domains_csv: str,
) -> tuple[list[str], str]:
    base_args, cwd = ab.build_base_args(target, work_dir)
    cmd = [
        "frama-c",
        "-load-module",
        str(plugin_cmxs),
        *base_args,
        "-eva",
        "-eva-domains",
        domains_csv,
    ]
    return cmd, cwd


def select_targets_from_baseline(
    baseline_path: pathlib.Path,
    slowdown_threshold: float = 1.3,
) -> dict[str, dict[str, Any]]:
    data = json.loads(baseline_path.read_text(encoding="utf-8"))
    selected: dict[str, dict[str, Any]] = {}
    for row in data.get("results", []):
        prof = row["profile"]
        if prof not in ("core-eva-rte", "full-domains-eva", "full-domains-eva-no-multidim", "wp-and-slicing"):
            continue
        ver = row.get("verified", {})
        van = row.get("vanilla", {})
        ratios = row.get("ratios", {}) or {}
        gc_rat = ratios.get("gc_ratios") or {}
        wr = ratios.get("wall_median_ratio")
        is_timeout = bool(ver.get("timed_out")) or ver.get("exit_code") == 124
        is_slow = wr is not None and float(wr) > slowdown_threshold
        if is_timeout or is_slow:
            tid = row["target_id"]
            entry = selected.setdefault(tid, {"profiles": {}, "timeout_profiles": []})
            entry["profiles"][prof] = {
                "vanilla_wall_s": van.get("wall_median_s"),
                "verified_wall_s": ver.get("wall_median_s"),
                "wall_ratio": wr,
                "verified_rc": ver.get("exit_code"),
                "timed_out": is_timeout,
                "minor_words_ratio": gc_rat.get("minor_words"),
                "major_words_ratio": gc_rat.get("major_words"),
                "rss_ratio": ratios.get("rss_median_ratio"),
            }
            if is_timeout:
                entry["timeout_profiles"].append(prof)
    return selected


def build_wp_cmd(
    target: dict[str, Any],
    work_dir: str,
    plugin_cmxs: pathlib.Path,
) -> tuple[list[str], str]:
    base_args, cwd = ab.build_base_args(target, work_dir)
    pcfg = target["profiles"]["wp-and-slicing"]
    wp_fct = str(pcfg.get("wp_fct", "main"))
    cmd = [
        "frama-c",
        "-load-module",
        str(plugin_cmxs),
        *base_args,
        "-eva",
        "-eva-domains",
        "cvalue",
        "-then",
        "-wp",
        "-wp-fct",
        wp_fct,
        "-wp-prover",
        "qed,alt-ergo",
        "-wp-timeout",
        "5",
        "-wp-steps",
        "5000",
        "-then",
        "-deps",
        "-pdg",
        "-sparecode-analysis",
    ]
    return cmd, cwd


def main() -> int:
    ap = argparse.ArgumentParser(description="S2 domain ablation & OCaml CPU/Memprof profiler")
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--work-dir", required=True)
    ap.add_argument("--plugin-cmxs", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--mode", choices=["verified", "vanilla"], required=True)
    ap.add_argument("--baseline-report", default=None)
    ap.add_argument("--targets", nargs="*", default=None)
    ap.add_argument("--profile-targets", nargs="*", default=None)
    ap.add_argument("--wp-profile-targets", nargs="*", default=None)
    ap.add_argument("--slowdown-threshold", type=float, default=1.3)
    ap.add_argument("--profile-timeout-s", type=int, default=45)
    ap.add_argument("--ablation-timeout-s", type=int, default=90)
    ap.add_argument("--cpu-hz", type=float, default=100.0)
    ap.add_argument("--alloc-rate", type=float, default=1e-5)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--skip-ablation", action="store_true")
    ap.add_argument("--skip-loo", action="store_true")
    ap.add_argument("--skip-deep-profile", action="store_true")
    args = ap.parse_args()

    manifest = ab.load_manifest(pathlib.Path(args.manifest))
    target_by_id = {str(t["id"]): t for t in manifest["targets"]}
    out_dir = pathlib.Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    raw_dir = out_dir / "raw"
    raw_dir.mkdir(parents=True, exist_ok=True)
    plugin_cmxs = pathlib.Path(args.plugin_cmxs)

    baseline_meta: dict[str, dict[str, Any]] = {}
    if args.baseline_report:
        baseline_meta = select_targets_from_baseline(
            pathlib.Path(args.baseline_report),
            slowdown_threshold=args.slowdown_threshold,
        )

    if args.targets:
        target_ids = [t for t in args.targets if t in target_by_id]
    else:
        target_ids = sorted(baseline_meta.keys())

    print(f"[s2-prof:{args.mode}] selected {len(target_ids)} targets: {target_ids}", flush=True)

    # 1. Standalone per-domain ablation (cvalue + each single domain) + cvalue baseline
    ablation_results: dict[str, dict[str, Any]] = {}
    if not args.skip_ablation:
        ab_jobs: list[tuple[str, str, str]] = []
        for tid in target_ids:
            ab_jobs.append((tid, "cvalue", "cvalue"))
            for dom_key, van_dom, ver_dom in DOMAINS:
                ab_jobs.append((tid, dom_key, ver_dom if args.mode == "verified" else van_dom))

        def _run_ab(item: tuple[str, str, str]) -> tuple[str, str, dict[str, Any]]:
            tid, dom_key, doms = item
            cmd, cwd = build_eva_cmd(target_by_id[tid], args.work_dir, plugin_cmxs, doms)
            gc_p = raw_dir / f"{args.mode}__ab__{tid}__{dom_key}.gc.json"
            res = run_profiled(cmd, cwd, args.ablation_timeout_s, gc_p, profile_path=None)
            print(
                f"[s2-prof:{args.mode}:ab] {tid:18s} {dom_key:15s} rc={res['exit_code']:3d} "
                f"wall={res['wall_s']:7.3f}s rss={str(res['rss_mib']):7s}MiB",
                flush=True,
            )
            return tid, dom_key, res

        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
            for tid, dom_key, res in ex.map(_run_ab, ab_jobs):
                ablation_results.setdefault(tid, {})[dom_key] = res

    # 2. Leave-one-out ablation for verified full-domains-eva timeout targets
    loo_results: dict[str, dict[str, Any]] = {}
    if args.mode == "verified" and not args.skip_loo:
        loo_targets = [
            tid for tid in target_ids if "full-domains-eva" in baseline_meta.get(tid, {}).get("timeout_profiles", [])
        ]
        loo_jobs: list[tuple[str, str, str]] = []
        for tid in loo_targets:
            for dom_key, _, ver_dom in DOMAINS:
                drop_name = ver_dom.split(",", 1)[1]
                kept = ["cvalue", *[d for d in ALL_VERIFIED_NAMES if d != drop_name]]
                loo_jobs.append((tid, f"minus-{dom_key}", ",".join(kept)))

        def _run_loo(item: tuple[str, str, str]) -> tuple[str, str, dict[str, Any]]:
            tid, label, doms = item
            cmd, cwd = build_eva_cmd(target_by_id[tid], args.work_dir, plugin_cmxs, doms)
            gc_p = raw_dir / f"{args.mode}__loo__{tid}__{label}.gc.json"
            res = run_profiled(cmd, cwd, args.ablation_timeout_s, gc_p, profile_path=None)
            print(
                f"[s2-prof:{args.mode}:loo] {tid:18s} {label:22s} rc={res['exit_code']:3d} "
                f"wall={res['wall_s']:7.3f}s rss={str(res['rss_mib']):7s}MiB",
                flush=True,
            )
            return tid, label, res

        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
            for tid, label, res in ex.map(_run_loo, loo_jobs):
                loo_results.setdefault(tid, {})[label] = res

    # 3. Deep CPU + Gc.Memprof profiling on cvalue (S1), full-domains-eva,
    #    full-domains-eva-no-multidim, worst single domains, and optional wp-and-slicing
    deep_profiles: dict[str, dict[str, Any]] = {}
    if not args.skip_deep_profile:
        prof_jobs: list[tuple[str, str, str | None]] = []
        all_doms = ab.VERIFIED_DOMAINS_ALL if args.mode == "verified" else ab.VANILLA_DOMAINS_ALL
        no_md_doms = ab.VERIFIED_DOMAINS_NO_MD if args.mode == "verified" else ab.VANILLA_DOMAINS_NO_MD
        prof_tids = [t for t in args.profile_targets if t in target_by_id] if args.profile_targets else target_ids
        for tid in prof_tids:
            prof_jobs.append((tid, "cvalue", "cvalue"))
            prof_jobs.append((tid, "full-domains-eva", all_doms))
            prof_jobs.append((tid, "full-domains-eva-no-multidim", no_md_doms))
            if args.mode == "verified":
                ab_t = ablation_results.get(tid, {})
                cval_wall = (ab_t.get("cvalue") or {}).get("wall_s", 0.0) or 0.0
                for dom_key, _, ver_dom in DOMAINS:
                    d_res = ab_t.get(dom_key)
                    if d_res and (d_res["timed_out"] or (d_res["wall_s"] >= 4.0 and d_res["wall_s"] > cval_wall * 1.4)):
                        prof_jobs.append((tid, f"single-{dom_key}", ver_dom))
        for tid in args.wp_profile_targets or []:
            if tid in target_by_id and target_by_id[tid]["profiles"].get("wp-and-slicing", {}).get("enabled"):
                prof_jobs.append((tid, "wp-and-slicing", None))

        def _run_prof(item: tuple[str, str, str | None]) -> tuple[str, str, dict[str, Any]]:
            tid, label, doms = item
            if doms is None:
                cmd, cwd = build_wp_cmd(target_by_id[tid], args.work_dir, plugin_cmxs)
            else:
                cmd, cwd = build_eva_cmd(target_by_id[tid], args.work_dir, plugin_cmxs, doms)
            gc_p = raw_dir / f"{args.mode}__prof__{tid}__{label}.gc.json"
            prof_p = raw_dir / f"{args.mode}__prof__{tid}__{label}.profile.json"
            res = run_profiled(
                cmd,
                cwd,
                args.profile_timeout_s,
                gc_p,
                profile_path=prof_p,
                cpu_hz=args.cpu_hz,
                alloc_rate=args.alloc_rate,
            )
            ps = res.get("profile_summary") or {}
            cs = (ps.get("cpu_summary") or {}).get("total_samples", 0)
            top_f = ((ps.get("top_cpu_self_files") or [{}])[0]).get("key", "-")
            print(
                f"[s2-prof:{args.mode}:prof] {tid:18s} {label:28s} rc={res['exit_code']:3d} "
                f"wall={res['wall_s']:6.2f}s cpu_samples={cs:5d} top_file={top_f}",
                flush=True,
            )
            return tid, label, res

        # Run deep profiles with <=4 workers to keep ITIMER_PROF clean
        p_jobs = max(1, min(args.jobs, 4))
        with concurrent.futures.ThreadPoolExecutor(max_workers=p_jobs) as ex:
            for tid, label, res in ex.map(_run_prof, prof_jobs):
                deep_profiles.setdefault(tid, {})[label] = res

    payload = {
        "schema_version": "1.0",
        "mode": args.mode,
        "selected_targets": target_ids,
        "baseline_selection": baseline_meta,
        "ablation": ablation_results,
        "leave_one_out": loo_results,
        "deep_profiles": deep_profiles,
    }
    out_file = out_dir / f"s2_prof_{args.mode}.json"
    out_file.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"[s2-prof:{args.mode}] COMPLETE: {out_file}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
