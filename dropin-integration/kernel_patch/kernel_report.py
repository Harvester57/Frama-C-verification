#!/usr/bin/env python3
"""Builds kernel_dropin_report.json from the output directory of
run_kernel_dropin.sh (sub-directories native/ and verified/).

    kernel_report.py <run output dir> <ptests_classification.json> <report.json>

Upstream Eva tests are compared file by file (result .res.log/.err.log of
every test case): a test is "identical" when the verified kernel produces the
same files as the native one. The native run passes all upstream oracles, so
identical means passing. Each differing test must be listed in the
classification file as "soundness_fix" or "precision"; anything else is
counted as an unexpected regression. Exit code 1 if there is any.
"""

from __future__ import annotations

import csv
import io
import json
import statistics
import sys
import tarfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def read_tgz(path: Path) -> dict[str, bytes]:
    files: dict[str, bytes] = {}
    if not path.exists():
        return files
    with tarfile.open(path, "r:gz") as tf:
        for m in tf.getmembers():
            if m.isfile() and (m.name.endswith(".res.log") or m.name.endswith(".err.log")):
                fh = tf.extractfile(m)
                if fh is not None:
                    files[m.name] = fh.read()
    return files


def test_key(name: str) -> tuple[str, str]:
    """(suite, test case) from _build/default/<suite>/result*/<case>.res.log."""
    parts = name.split("/")
    i = next(k for k, p in enumerate(parts) if p.startswith("result"))
    suite = "/".join(parts[2:i])
    case = parts[-1].rsplit(".", 2)[0]
    if parts[i] != "result":
        case = f"{parts[i]}/{case}"
    return suite, case


def user_assertions(csv_path: Path, cfile: str) -> dict[str, str]:
    out: dict[str, str] = {}
    if not csv_path.exists():
        return out
    rows = csv.DictReader(io.StringIO(csv_path.read_text()), delimiter="\t")
    for r in rows:
        if r.get("property kind") == "user assertion" and (r.get("file") or "").endswith(cfile):
            out[r["line"]] = r["status"]
    return out


def read_probe(path: Path) -> dict[str, dict[str, Any]]:
    out = {}
    if path.exists():
        for line in path.read_text().splitlines():
            if line.strip():
                d = json.loads(line)
                out[d["id"]] = {"observed": d["observed"], "sound": d["sound"]}
    return out


def floats(path: Path) -> list[float]:
    if not path.exists():
        return []
    return [float(x) for x in path.read_text().split()]


def main() -> int:
    run = Path(sys.argv[1])
    sys.path.insert(0, str(Path(sys.argv[2]).resolve().parents[2] / "tools" / "ledger"))
    import attribution  # the allowlist of this layer's stack, generated from the ablation records (tools/ledger/attribution.py)

    classification = attribution.allowlist(Path(sys.argv[2]).resolve().parents[2], "kernel_patch")
    out_path = Path(sys.argv[3])
    expect = json.loads((HERE / "reproducers" / "expect.json").read_text())
    nat, ver = run / "native", run / "verified"

    report: dict[str, Any] = {
        "frama_c": {
            "native_version": (nat / "version.txt").read_text().strip(),
            "verified_version": (ver / "version.txt").read_text().strip(),
            "commit": (nat / "commit.txt").read_text().strip(),
        },
        "patch": {
            "stat": (run / "patch_stat.txt").read_text().strip().splitlines(),
            "rebuild_and_install_seconds": float((run / "build_seconds.txt").read_text()),
        },
    }

    # Kernel probe (#1-#4, #106).
    pn, pv = read_probe(nat / "probe.jsonl"), read_probe(ver / "probe.jsonl")
    report["probe"] = [
        {"id": k, **meta, "native": pn.get(k), "verified": pv.get(k)}
        for k, meta in expect["probe"].items()
    ]

    # Eva-level reproducers.
    eva = []
    for e in expect["eva"]:
        stem = e["file"][:-2]
        sn = user_assertions(nat / f"{stem}.csv", e["file"])
        sv = user_assertions(ver / f"{stem}.csv", e["file"])
        line = str(e["line"])
        bad = set(e["unsound_statuses"])
        n_unsound = sn.get(line) in bad
        v_unsound = sv.get(line) in bad
        eva.append(
            {
                **e,
                "native": {"statuses": sn, "unsound": n_unsound},
                "verified": {"statuses": sv, "unsound": v_unsound},
                "verdict": (
                    "fixed" if n_unsound and not v_unsound
                    else "regressed" if v_unsound
                    else "not reproduced at Eva level"
                ),
            }
        )
    report["eva_reproducers"] = eva

    # Upstream Eva suites.
    fn = read_tgz(nat / "native-results.tgz")
    fv = read_tgz(ver / "verified-results.tgz")
    tests: dict[str, dict[str, set[str]]] = {}
    for name in set(fn) | set(fv):
        suite, case = test_key(name)
        t = tests.setdefault(suite, {"all": set(), "diff": set()})
        t["all"].add(case)
        if fn.get(name) != fv.get(name):
            t["diff"].add(case)
    suites = {}
    unexpected = []
    categories: dict[str, list[dict[str, str]]] = {"soundness_fix": [], "precision": []}
    for suite, t in sorted(tests.items()):
        differing = sorted(t["diff"])
        suites[suite] = {
            "test_cases": len(t["all"]),
            "identical_to_native": len(t["all"]) - len(differing),
            "differing": differing,
        }
        for case in differing:
            c = classification.get(f"{suite}/{case}")
            if c and c.get("category") in categories:
                categories[c["category"]].append({"test": f"{suite}/{case}", "reason": c["reason"]})
            else:
                unexpected.append(f"{suite}/{case}")
    native_meta = json.loads((nat / "native-ptests.json").read_text())
    verified_meta = json.loads((ver / "verified-ptests.json").read_text())
    report["upstream_eva_tests"] = {
        "suites": suites,
        "native_oracle_run_exit": native_meta["exit"],
        "verified_oracle_run_exit": verified_meta["exit"],
        "categories": categories,
        "unexpected_regressions": unexpected,
    }

    # Timing of the forced suite runs.
    tn, tv = floats(nat / "ptests_times.txt"), floats(ver / "ptests_times.txt")
    report["upstream_eva_tests_timing"] = {
        "native_seconds": tn,
        "verified_seconds": tv,
        "native_median": statistics.median(tn) if tn else None,
        "verified_median": statistics.median(tv) if tv else None,
        "overhead_ratio": (statistics.median(tv) / statistics.median(tn)) if tn and tv else None,
    }

    # C99 corpus.
    cn_path, cv_path = nat / "corpus_bench.json", ver / "corpus_bench.json"
    corpus = []
    if cn_path.exists() and cv_path.exists():
        rn = {r["program"]: r for r in json.loads(cn_path.read_text())["results"]}
        rv = {r["program"]: r for r in json.loads(cv_path.read_text())["results"]}
        for prog in sorted(rn):
            a, b = rn[prog], rv.get(prog)
            if b is None:
                continue
            ratio = (b["median_seconds"] / a["median_seconds"]) if a["median_seconds"] else None
            corpus.append(
                {
                    "program": prog,
                    "native": {k: a[k] for k in ("median_seconds", "gc", "assertions", "alarms", "statements_reached", "soundness_misses", "exit")},
                    "verified": {k: b[k] for k in ("median_seconds", "gc", "assertions", "alarms", "statements_reached", "soundness_misses", "exit")},
                    "overhead_ratio": round(ratio, 4) if ratio else None,
                    "same_assertion_statuses": a["assertions"] == b["assertions"],
                    "same_alarm_count": a["alarms"] == b["alarms"],
                }
            )
    ratios = [c["overhead_ratio"] for c in corpus if c["overhead_ratio"]]
    report["corpus"] = {
        "programs": corpus,
        "median_overhead_ratio": statistics.median(ratios) if ratios else None,
        "geomean_overhead_ratio": (statistics.geometric_mean(ratios) if ratios else None),
        "soundness_misses_verified": sum(c["verified"]["soundness_misses"] for c in corpus),
        "soundness_misses_native": sum(c["native"]["soundness_misses"] for c in corpus),
    }

    report["summary"] = {
        "probe_native_unsound": sum(1 for p in report["probe"] if p["native"] and not p["native"]["sound"]),
        "probe_verified_unsound": sum(1 for p in report["probe"] if p["verified"] and not p["verified"]["sound"]),
        "eva_reproducers_fixed": sum(1 for e in eva if e["verdict"] == "fixed"),
        "eva_reproducers_regressed": sum(1 for e in eva if e["verdict"] == "regressed"),
        "upstream_tests": sum(s["test_cases"] for s in suites.values()),
        "upstream_tests_identical": sum(s["identical_to_native"] for s in suites.values()),
        "upstream_tests_soundness_fix": len(categories["soundness_fix"]),
        "upstream_tests_precision": len(categories["precision"]),
        "unexpected_regressions": len(unexpected),
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["summary"], indent=2))
    return 1 if unexpected or report["summary"]["eva_reproducers_regressed"] else 0


if __name__ == "__main__":
    sys.exit(main())
