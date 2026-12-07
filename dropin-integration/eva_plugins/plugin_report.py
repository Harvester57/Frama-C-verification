#!/usr/bin/env python3
"""Merges the replay and benchmark outputs of plugin_bench.py into
plugin_bench_report.json, with per-domain summaries.

    plugin_report.py <replay.json> <bench.json> <scaling.json> <environment.json> <out.json>

Precision is compared on user assertions: a status ranks Valid/Invalid (decided)
above Unknown; a program is "more precise" with the verified domain when it
decides an assertion that native leaves Unknown, and "less precise" in the
converse case. Overhead ratios are verified / native median wall-clock times.
"""

from __future__ import annotations

import json
import statistics
import sys
from pathlib import Path
from typing import Any

DECIDED = {"Valid", "Invalid", "Valid but dead", "Dead", "Invalid or unreachable"}


def ratio(a: float | None, b: float | None) -> float | None:
    if a is None or b is None or b == 0:
        return None
    return a / b


def decided(statuses: dict[str, int]) -> int:
    return sum(n for s, n in statuses.items() if s in DECIDED)


def summarize_family(results: list[dict[str, Any]], family: str, native_name: str, verified_name: str) -> dict[str, Any]:
    by_prog: dict[str, dict[str, dict[str, Any]]] = {}
    for r in results:
        by_prog.setdefault(r["program"], {})[r["config"]] = r
    rows = []
    for prog, cfgs in sorted(by_prog.items()):
        n = cfgs.get(f"native:{native_name}")
        v = cfgs.get(f"verified:{verified_name}")
        f = cfgs.get(f"verified-fast:{verified_name}")
        if n is None or v is None:
            continue
        row: dict[str, Any] = {
            "program": prog,
            "native_seconds": n["median_seconds"],
            "verified_seconds": v["median_seconds"],
            "fast_path_seconds": f["median_seconds"] if f else None,
            "overhead_ratio": ratio(v["median_seconds"], n["median_seconds"]),
            "fast_path_overhead_ratio": ratio(f["median_seconds"], n["median_seconds"]) if f else None,
            "minor_words_ratio": ratio(v["gc"].get("minor_words"), n["gc"].get("minor_words")),
            "major_words_ratio": ratio(v["gc"].get("major_words"), n["gc"].get("major_words")),
            "native_alarms": n["alarms"],
            "verified_alarms": v["alarms"],
            "native_assertions": n["assertions"],
            "verified_assertions": v["assertions"],
            "native_decided": decided(n["assertions"]),
            "verified_decided": decided(v["assertions"]),
            "native_reached": n["statements_reached"],
            "verified_reached": v["statements_reached"],
            "native_soundness_misses": n["soundness_misses"],
            "verified_soundness_misses": v["soundness_misses"],
            "native_gc": n["gc"],
            "verified_gc": v["gc"],
            "fast_path_gc": f["gc"] if f else None,
            "oracle_contained": n["oracle_contained"] + v["oracle_contained"],
            "oracle_unchecked": n["oracle_unchecked"] + v["oracle_unchecked"],
            "verified_exit": v["exit"],
            "verified_crash": v["crash"],
        }
        rows.append(row)

    def stat(key: str) -> dict[str, float | None]:
        xs = [r[key] for r in rows if r[key]]
        return {
            "median": statistics.median(xs) if xs else None,
            "geomean": statistics.geometric_mean(xs) if xs else None,
            "max": max(xs) if xs else None,
        }

    return {
        "family": family,
        "native": native_name,
        "verified": verified_name,
        "programs": rows,
        "overhead_ratio": stat("overhead_ratio"),
        "fast_path_overhead_ratio": stat("fast_path_overhead_ratio"),
        "minor_words_ratio": stat("minor_words_ratio"),
        "major_words_ratio": stat("major_words_ratio"),
        "precision": {
            "same": sum(1 for r in rows if r["native_assertions"] == r["verified_assertions"]
                        and r["native_alarms"] == r["verified_alarms"]),
            "verified_more_precise": sum(1 for r in rows if r["verified_decided"] > r["native_decided"]
                                         or (r["verified_decided"] == r["native_decided"]
                                             and r["verified_alarms"] < r["native_alarms"])),
            "verified_less_precise": sum(1 for r in rows if r["verified_decided"] < r["native_decided"]
                                         or (r["verified_decided"] == r["native_decided"]
                                             and r["verified_alarms"] > r["native_alarms"])),
        },
        "soundness_misses": {
            "native": sum(r["native_soundness_misses"] for r in rows),
            "verified": sum(r["verified_soundness_misses"] for r in rows),
        },
        "verified_failures": sum(1 for r in rows if r["verified_exit"] != 0 or r["verified_crash"]),
        "oracle_checks": {
            "contained": sum(r["oracle_contained"] for r in rows),
            "unchecked": sum(r["oracle_unchecked"] for r in rows),
        },
    }


def main() -> int:
    replay = json.loads(Path(sys.argv[1]).read_text())
    bench = json.loads(Path(sys.argv[2]).read_text())
    scaling = json.loads(Path(sys.argv[3]).read_text())
    env = json.loads(Path(sys.argv[4]).read_text())
    families = [
        ("sign", "sign", "verified-sign"),
        ("equality", "equality", "verified-equality"),
        ("symbolic-locations", "symbolic-locations", "verified-symbolic-locs"),
        ("taint", "taint", "verified-taint"),
        ("combo", "combo", "combo"),
    ]
    results = bench["results"]
    domains = [summarize_family(results, f, n, v) for f, n, v in families]
    scaling_domains = [summarize_family(scaling["results"], f, n, v) for f, n, v in families[:4]]
    baseline = [r for r in results if r["config"] == "cvalue"]

    cases = [(d["domain"], c) for d in replay["domains"] for c in d["cases"]]
    defects = [(d, c) for d, c in cases if c["role"] == "defect"]
    replay_summary = {
        "cases": len(cases),
        "defect_cases": len(defects),
        "control_cases": sum(1 for _, c in cases if c["role"] == "control"),
        "not_reproduced_cases": sum(1 for _, c in cases if c["role"] == "not-reproduced"),
        "all_expectations_met": all(
            c["native"]["expectations_met"] and c["verified"]["expectations_met"] for _, c in cases
        ),
        "issues_with_defect_cases": sorted({c["issue"] for _, c in defects if c.get("issue")}),
        "controls_where_verified_decides_beyond_base": sum(
            1 for _, c in cases if c["role"] == "control" and c.get("verified_decides_beyond_base")
        ),
        "defect_cases_where_verified_decides_beyond_base": sum(
            1 for _, c in cases if c["role"] == "defect" and c.get("verified_decides_beyond_base")
        ),
    }
    report = {
        "environment": env,
        "reproducers": replay,
        "reproducers_summary": replay_summary,
        "benchmark": {
            "runs_per_measurement": bench["runs"],
            "parallel_jobs": bench["jobs"],
            "baseline_cvalue": baseline,
            "domains": domains,
        },
        "scaling": {
            "description": "generated programs with N tracked globals (benchmarks/scaling)",
            "baseline_cvalue": [r for r in scaling["results"] if r["config"] == "cvalue"],
            "domains": scaling_domains,
        },
        "summary": {
            "reproducers": replay_summary,
            "soundness_misses_verified": sum(d["soundness_misses"]["verified"] for d in domains + scaling_domains),
            "soundness_misses_native": sum(d["soundness_misses"]["native"] for d in domains),
            "overhead_median_by_domain": {d["family"]: d["overhead_ratio"]["median"] for d in domains},
            "fast_path_overhead_median_by_domain": {
                d["family"]: d["fast_path_overhead_ratio"]["median"] for d in domains
            },
            "verified_failures": sum(d["verified_failures"] for d in domains + scaling_domains),
            "oracle_values_contained": sum(d["oracle_checks"]["contained"] for d in domains + scaling_domains)
            + sum(r["oracle_contained"] for r in baseline),
            "oracle_values_unchecked": sum(d["oracle_checks"]["unchecked"] for d in domains + scaling_domains)
            + sum(r["oracle_unchecked"] for r in baseline),
            "scaling_overhead_by_domain": {
                d["family"]: {r["program"]: r["overhead_ratio"] for r in d["programs"]} for d in scaling_domains
            },
            "scaling_fast_path_overhead_by_domain": {
                d["family"]: {r["program"]: r["fast_path_overhead_ratio"] for r in d["programs"]}
                for d in scaling_domains
            },
        },
    }
    Path(sys.argv[5]).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["summary"], indent=2))
    return 0 if replay_summary["all_expectations_met"] and report["summary"]["soundness_misses_verified"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
