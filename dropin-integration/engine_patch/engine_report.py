#!/usr/bin/env python3
"""Replay, benchmark and report helpers of the verified-engine drop-in.

Runs inside framac-dropin-src:local (offline), called by run_engine_dropin.sh:

    engine_report.py replay <repo root> <plugins dir> <domain> <out.json>
    engine_report.py bench  <repo root> <plugins dir> <runs> <jobs> <out.json>
    engine_report.py report <run dir> <report.json>

replay   runs every Track 1 taint case (reproducers/taint/cases.json) and every
         engine case (engine_patch/reproducers/expect.json) with
         -eva-domains cvalue,<domain> and records the status of the checked
         line of each case.
bench    runs every C99 corpus program with -eva-domains cvalue and
         cvalue,taint (median wall-clock of <runs> runs after one warm-up, GC
         counters, assertion statuses and oracle containment).
report   compares the native and the patched phase and writes
         engine_dropin_report.json. Exit code 1 if a case does not meet its
         expectation or an upstream test differs without classification.

The Frama-C runner and the oracle check are those of
eva_plugins/plugin_bench.py, imported read-only.
"""

from __future__ import annotations

import io
import json
import statistics
import sys
import tarfile
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
EXPECT = HERE / "reproducers" / "expect.json"
UNSOUND = {"Valid"}


def _plugin_bench(root: Path) -> Any:
    sys.path.insert(0, str(root / "dropin-integration" / "eva_plugins"))
    import plugin_bench  # type: ignore[import-not-found]  # noqa: PLC0415

    return plugin_bench


def _cases(root: Path) -> list[dict[str, Any]]:
    expect = json.loads(EXPECT.read_text())
    track1 = json.loads((EXPECT.parent / expect["track1_cases"]).resolve().read_text())
    t1_dir = root / "dropin-integration" / "reproducers" / "taint"
    out: list[dict[str, Any]] = []
    for c in track1["cases"]:
        line = c["expect"]["native"][0]["line"]
        out.append(
            {
                "id": c["id"],
                "issue": c["issue"],
                "role": c["role"],
                "set": "track1",
                "path": str(t1_dir / c["file"]),
                "file": c["file"],
                "args": c["args"],
                "line": line,
            }
        )
    for c in expect["engine_cases"]:
        out.append(
            {
                "id": c["id"],
                "issue": c["issue"],
                "role": c["role"],
                "set": "engine",
                "path": str(HERE / "reproducers" / c["file"]),
                "file": c["file"],
                "args": c["args"],
                "line": c["line"],
            }
        )
    return out


def cmd_replay(root: Path, plugins: Path, domain: str, out: Path) -> int:
    pb = _plugin_bench(root)
    runs: dict[tuple[str, tuple[str, ...]], dict[str, Any]] = {}
    cases = _cases(root)
    with tempfile.TemporaryDirectory() as tmp:
        for c in cases:
            key = (c["path"], tuple(c["args"]))
            if key not in runs:
                wd = Path(tmp) / str(len(runs))
                wd.mkdir()
                runs[key] = pb.run_frama_c(plugins, Path(c["path"]), f"cvalue,{domain}", c["args"], wd)
    results = []
    for c in cases:
        res = runs[(c["path"], tuple(c["args"]))]
        status = next(
            (
                p["status"]
                for p in res["properties"]
                if p["line"] == str(c["line"]) and p["file"].endswith(c["file"]) and pb.is_claim(p["kind"])
            ),
            None,
        )
        results.append(
            {
                "id": c["id"],
                "issue": c["issue"],
                "role": c["role"],
                "set": c["set"],
                "line": c["line"],
                "status": status,
                "exit": res["exit"],
                "crash": res["crash"],
            }
        )
    out.write_text(json.dumps({"domain": domain, "cases": results}, indent=2) + "\n", newline="\n")
    print(f"[replay] {domain}: {len(results)} cases, {len(runs)} analyses")
    return 0


def cmd_bench(root: Path, plugins: Path, runs: int, jobs: int, out: Path) -> int:
    pb = _plugin_bench(root)
    corpus = root / "dropin-integration" / "benchmarks" / "corpus"
    programs = json.loads((corpus / "manifest.json").read_text())["programs"]
    configs = [{"name": "cvalue", "domains": "cvalue"}, {"name": "taint", "domains": "cvalue,taint"}]
    work = [(p, c) for p in programs for c in configs]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(pb.bench_one, plugins, p, corpus, c, runs) for p, c in work]
        results = [f.result() for f in futs]
    for r in results:
        r.pop("oracle", None)
    out.write_text(json.dumps({"runs": runs, "jobs": jobs, "results": results}, indent=2) + "\n", newline="\n")
    print(f"[bench] {len(results)} runs written")
    return 0


def _read_tgz(path: Path) -> dict[str, bytes]:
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


def _test_key(name: str) -> tuple[str, str]:
    parts = name.split("/")
    i = next(k for k, p in enumerate(parts) if p.startswith("result"))
    suite = "/".join(parts[2:i])
    case = parts[-1].rsplit(".", 2)[0]
    if parts[i] != "result":
        case = f"{parts[i]}/{case}"
    return suite, case


def _floats(path: Path) -> list[float]:
    return [float(x) for x in path.read_text().split()] if path.exists() else []


def _replay_section(nat: dict[str, Any], pat: dict[str, Any], expect: dict[str, Any]) -> dict[str, Any]:
    flipped = expect["track1_flipped"]
    engine_exp = {c["id"]: c["expect"] for c in expect["engine_cases"]}
    pat_by_id = {c["id"]: c for c in pat["cases"]}
    rows, failures = [], []
    for n in nat["cases"]:
        p = pat_by_id[n["id"]]
        if n["set"] == "engine":
            exp = engine_exp[n["id"]]
        elif n["id"] in flipped:
            exp = flipped[n["id"]]
        else:
            exp = {"native": n["status"], "patched": n["status"]}
        ok = n["status"] == exp["native"] and p["status"] == exp["patched"] and not p["crash"]
        verdict = (
            "fixed"
            if n["status"] in UNSOUND and exp["native"] in UNSOUND and p["status"] not in UNSOUND
            else "unchanged"
        )
        row = {
            "id": n["id"],
            "issue": n["issue"],
            "role": n["role"],
            "set": n["set"],
            "line": n["line"],
            "native": n["status"],
            "patched": p["status"],
            "expected": exp,
            "meets_expectation": ok,
            "verdict": verdict,
        }
        rows.append(row)
        if not ok:
            failures.append(n["id"])
    return {"cases": rows, "failures": failures}


def _plugin_expectations(expect: dict[str, Any]) -> dict[str, str]:
    """Expected verified-taint status with the overlay on the patched engine:
    the Track 1 verified expectation, Unknown for the two engine defects, and
    the patched expectation of every engine case."""
    track1 = json.loads((EXPECT.parent / expect["track1_cases"]).resolve().read_text())
    out = {c["id"]: c["expect"]["verified"][0]["status"][0] for c in track1["cases"]}
    for cid, exp in expect["track1_flipped"].items():
        out[cid] = exp["patched"]
    for c in expect["engine_cases"]:
        out[c["id"]] = c["expect"]["patched"]
    return out


def _plugin_section(
    nat: dict[str, Any], plain: dict[str, Any], overlay: dict[str, Any], expect: dict[str, Any]
) -> dict[str, Any]:
    plain_by_id = {c["id"]: c for c in plain["cases"]}
    overlay_by_id = {c["id"]: c for c in overlay["cases"]}
    expected = _plugin_expectations(expect)
    rows, failures = [], []
    for n in nat["cases"]:
        o = overlay_by_id[n["id"]]
        ok = o["status"] == expected[n["id"]] and not o["crash"]
        rows.append(
            {
                "id": n["id"],
                "issue": n["issue"],
                "role": n["role"],
                "set": n["set"],
                "native_engine": n["status"],
                "patched_engine_plain": plain_by_id[n["id"]]["status"],
                "patched_engine_overlay": o["status"],
                "expected_overlay": expected[n["id"]],
                "meets_expectation": ok,
            }
        )
        if not ok:
            failures.append(n["id"])
    defects = [r for r in rows if r["role"] == "defect"]
    return {
        "domain": nat["domain"],
        "cases": rows,
        "failures": failures,
        "changed_by_overlay": [r["id"] for r in rows if r["native_engine"] != r["patched_engine_overlay"]],
        "plain_plugin_changed_by_engine_patch": [
            r["id"] for r in rows if r["native_engine"] != r["patched_engine_plain"]
        ],
        "defect_cases": len(defects),
        "defect_cases_unsound_with_overlay": sorted(r["id"] for r in defects if r["patched_engine_overlay"] in UNSOUND),
        "issues_sound_with_overlay": sorted(
            {r["issue"] for r in defects} - {r["issue"] for r in defects if r["patched_engine_overlay"] in UNSOUND}
        ),
    }


def _ptests(run: Path, classification: dict[str, Any]) -> dict[str, Any]:
    fn = _read_tgz(run / "native" / "native-results.tgz")
    fv = _read_tgz(run / "verified" / "verified-results.tgz")
    tests: dict[str, dict[str, set[str]]] = {}
    for name in set(fn) | set(fv):
        suite, case = _test_key(name)
        t = tests.setdefault(suite, {"all": set(), "diff": set()})
        t["all"].add(case)
        if fn.get(name) != fv.get(name):
            t["diff"].add(case)
    suites, unexpected = {}, []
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
    nmeta = json.loads((run / "native" / "native-ptests.json").read_text())
    vmeta = json.loads((run / "verified" / "verified-ptests.json").read_text())
    tn, tv = _floats(run / "native" / "ptests_times.txt"), _floats(run / "verified" / "ptests_times.txt")
    return {
        "suites": suites,
        "native_oracle_run_exit": nmeta["exit"],
        "patched_oracle_run_exit": vmeta["exit"],
        "categories": categories,
        "unexpected_regressions": unexpected,
        "timing": {
            "suite": "plugins/eva/tests/secure_flow",
            "native_seconds": tn,
            "patched_seconds": tv,
            "native_median": statistics.median(tn) if tn else None,
            "patched_median": statistics.median(tv) if tv else None,
            "overhead_ratio": statistics.median(tv) / statistics.median(tn) if tn and tv else None,
        },
    }


def _bench(run: Path) -> dict[str, Any]:
    bn = json.loads((run / "native" / "corpus_bench.json").read_text())["results"]
    bv = json.loads((run / "verified" / "corpus_bench.json").read_text())["results"]
    index = {(r["program"], r["config"]): r for r in bv}
    keys = ("median_seconds", "gc", "assertions", "alarms", "statements_reached", "soundness_misses", "exit")
    rows = []
    for a in sorted(bn, key=lambda r: (r["program"], r["config"])):
        b = index.get((a["program"], a["config"]))
        if b is None:
            continue
        ratio = b["median_seconds"] / a["median_seconds"] if a["median_seconds"] else None
        rows.append(
            {
                "program": a["program"],
                "config": a["config"],
                "native": {k: a[k] for k in keys},
                "patched": {k: b[k] for k in keys},
                "overhead_ratio": round(ratio, 4) if ratio else None,
                "same_assertion_statuses": a["assertions"] == b["assertions"],
                "same_alarm_count": a["alarms"] == b["alarms"],
            }
        )
    by_cfg: dict[str, Any] = {}
    for cfg in sorted({r["config"] for r in rows}):
        ratios = [r["overhead_ratio"] for r in rows if r["config"] == cfg and r["overhead_ratio"]]
        sel = [r for r in rows if r["config"] == cfg]
        by_cfg[cfg] = {
            "programs": len(sel),
            "median_overhead_ratio": statistics.median(ratios) if ratios else None,
            "geomean_overhead_ratio": statistics.geometric_mean(ratios) if ratios else None,
            "soundness_misses_native": sum(r["native"]["soundness_misses"] for r in sel),
            "soundness_misses_patched": sum(r["patched"]["soundness_misses"] for r in sel),
            "same_assertion_statuses": sum(1 for r in sel if r["same_assertion_statuses"]),
            "same_alarm_count": sum(1 for r in sel if r["same_alarm_count"]),
        }
    return {"programs": rows, "by_config": by_cfg}


def cmd_report(run: Path, out: Path) -> int:
    expect = json.loads(EXPECT.read_text())
    nat, ver = run / "native", run / "verified"
    rn = json.loads((nat / "replay_taint.json").read_text())
    rv = json.loads((ver / "replay_taint.json").read_text())
    replay = _replay_section(rn, rv, expect)
    plugin = _plugin_section(
        json.loads((nat / "replay_verified_taint.json").read_text()),
        json.loads((ver / "replay_verified_taint.json").read_text()),
        json.loads((ver / "replay_verified_taint_overlay.json").read_text()),
        expect,
    )
    ptests = _ptests(run, expect["ptests_classification"])
    bench = _bench(run)
    report: dict[str, Any] = {
        "frama_c": {
            "native_version": (nat / "version.txt").read_text().strip(),
            "patched_version": (ver / "version.txt").read_text().strip(),
            "commit": (nat / "commit.txt").read_text().strip(),
        },
        "patch": {
            "stat": (run / "patch_stat.txt").read_text().strip().splitlines(),
            "rebuild_and_install_seconds": float((run / "build_seconds.txt").read_text()),
        },
        "taint_replay": replay,
        "verified_taint_plugin": plugin,
        "upstream_eva_tests": ptests,
        "corpus": bench,
    }
    rows = replay["cases"]
    report["summary"] = {
        "cases": len(rows),
        "cases_meeting_expectation": sum(1 for r in rows if r["meets_expectation"]),
        "defects_fixed": sorted(r["id"] for r in rows if r["verdict"] == "fixed"),
        "patched_unsound_defect_cases": sorted(
            r["id"] for r in rows if r["role"] == "defect" and r["issue"] in (34, 48) and r["patched"] in UNSOUND
        ),
        "controls_changed": sorted(r["id"] for r in rows if r["role"] == "control" and r["native"] != r["patched"]),
        "upstream_tests": sum(s["test_cases"] for s in ptests["suites"].values()),
        "upstream_tests_identical": sum(s["identical_to_native"] for s in ptests["suites"].values()),
        "upstream_tests_precision": len(ptests["categories"]["precision"]),
        "upstream_tests_soundness_fix": len(ptests["categories"]["soundness_fix"]),
        "unexpected_regressions": len(ptests["unexpected_regressions"]),
        "corpus_soundness_misses_patched": sum(c["soundness_misses_patched"] for c in bench["by_config"].values()),
        "verified_taint_overlay_cases_meeting_expectation": sum(1 for r in plugin["cases"] if r["meets_expectation"]),
        "verified_taint_overlay_unsound_defect_cases": plugin["defect_cases_unsound_with_overlay"],
        "verified_taint_overlay_issues_sound": plugin["issues_sound_with_overlay"],
    }
    out.write_text(json.dumps(report, indent=2) + "\n", newline="\n")
    buf = io.StringIO()
    json.dump(report["summary"], buf, indent=2)
    print(buf.getvalue())
    return 1 if replay["failures"] or plugin["failures"] or ptests["unexpected_regressions"] else 0


def main(argv: list[str]) -> int:
    cmd = argv[1] if len(argv) > 1 else ""
    if cmd == "replay" and len(argv) == 6:
        return cmd_replay(Path(argv[2]), Path(argv[3]), argv[4], Path(argv[5]))
    if cmd == "bench" and len(argv) == 7:
        return cmd_bench(Path(argv[2]), Path(argv[3]), int(argv[4]), int(argv[5]), Path(argv[6]))
    if cmd == "report" and len(argv) == 4:
        return cmd_report(Path(argv[2]), Path(argv[3]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
