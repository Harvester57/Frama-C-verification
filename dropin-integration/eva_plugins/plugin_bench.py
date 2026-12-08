#!/usr/bin/env python3
"""Replays the live defect reproducers and benchmarks native versus verified
Eva domains, inside framac-analysis:latest (offline).

    plugin_bench.py replay --plugins DIR --cases DIR --out FILE
    plugin_bench.py bench  --plugins DIR --corpus DIR --out FILE [--runs N]

Both runs of a comparison load the same modules (the GC profiling hook, the
common library and every verified adapter): only -eva-domains differs, so the
measurement is symmetric. Property statuses come from Frama-C's own
-report-csv; values from Eva's [eva:final-states] output.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

ADAPTERS = [
    "verified_sign",
    "verified_equality",
    "verified_taint",
    "verified_symbolic_locs",
    "verified_octagon",
    "verified_gauges",
    "verified_bitwise",
    "verified_multidim",
]

# (native -eva-domains name, verified name) per domain of interest.
DOMAINS = {
    "sign": ("sign", "verified-sign"),
    "equality": ("equality", "verified-equality"),
    "symbolic-locations": ("symbolic-locations", "verified-symbolic-locs"),
    "taint": ("taint", "verified-taint"),
    "octagon": ("octagon", "verified-octagon"),
    "gauges": ("gauges", "verified-gauges"),
    "bitwise": ("bitwise", "verified-bitwise"),
    "multidim": ("multidim", "verified-multidim"),
}

# Matched case-insensitively. Frama-C 34.0~beta reports an OCaml assertion
# failure as "[kernel] Unexpected error (File ..., Assertion failed)" and
# exits with code 125.
CRASH_MARKERS = (
    "assert_failure",
    "assertion failed",
    "uncaught exception",
    "unexpected error",
    "fatal error",
    "stack overflow",
    "plug-in eva aborted",
)


def is_claim(kind: str) -> bool:
    """User assertions and ACSL checks (Frama-C prints their kind as text)."""
    k = kind.lower()
    return "assert" in k or "check" in k


def load_modules(plugins: Path) -> str:
    names = ["dropin_profile", "dropin_common", *ADAPTERS]
    mods = [plugins / f"{n}.cmxs" for n in names if (plugins / f"{n}.cmxs").exists()]
    return ",".join(str(m) for m in mods)


def run_frama_c(
    plugins: Path,
    cfile: Path,
    domains: str,
    args: list[str],
    workdir: Path,
    env_extra: dict[str, str] | None = None,
    timeout: int = 600,
) -> dict[str, Any]:
    """Runs one Eva analysis; returns status, timing, GC stats, properties."""
    csv_out = workdir / "report.csv"
    gc_out = workdir / "gc.json"
    for p in (csv_out, gc_out):
        if p.exists():
            p.unlink()
    cmd = [
        "frama-c",
        "-no-unicode",
        "-load-module",
        load_modules(plugins),
        str(cfile),
        "-eva",
        "-eva-domains",
        domains,
        *args,
        "-then",
        "-report-csv",
        str(csv_out),
    ]
    env = dict(os.environ)
    env["DROPIN_GC_OUT"] = str(gc_out)
    if env_extra:
        env.update(env_extra)
    start = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd, cwd=cfile.parent, env=env, capture_output=True, text=True, timeout=timeout
        )
        out, code = proc.stdout + proc.stderr, proc.returncode
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout if isinstance(exc.stdout, str) else ""
        code = -9
    seconds = time.perf_counter() - start
    lowered = out.lower()
    crash = code != 0 and (code == 125 or any(m in lowered for m in CRASH_MARKERS))
    props: list[dict[str, str]] = []
    if csv_out.exists():
        with csv_out.open(newline="") as fh:
            for row in csv.DictReader(fh, delimiter="\t"):
                props.append(
                    {
                        "line": row.get("line", ""),
                        "kind": row.get("property kind", ""),
                        "status": row.get("status", ""),
                        "property": row.get("property", ""),
                        "file": row.get("file", ""),
                    }
                )
    gc: dict[str, Any] = {}
    if gc_out.exists():
        try:
            gc = json.loads(gc_out.read_text())
        except json.JSONDecodeError:
            gc = {}
    return {
        "exit": code,
        "crash": crash,
        "seconds": seconds,
        "gc": gc,
        "properties": props,
        "output": out,
    }


# ---------------------------------------------------------------------------
# Reproducer replay
# ---------------------------------------------------------------------------


def check_expect(result: dict[str, Any], cfile: str, expects: list[dict[str, Any]]) -> list[str]:
    """Returns the list of failed expectations (empty when all hold)."""
    failures = []
    for e in expects:
        if "crash" in e:
            if bool(e["crash"]) != result["crash"]:
                failures.append(f"crash expected {e['crash']}, got {result['crash']}")
            continue
        line = str(e["line"])
        kind = e.get("kind")
        statuses = [
            p["status"]
            for p in result["properties"]
            if p["line"] == line
            and (p["file"] in ("", cfile) or p["file"].endswith(cfile))
            and (kind is None or p["kind"] == kind)
        ]
        allowed = set(e["status"])
        if not statuses:
            if "absent" not in allowed:
                failures.append(f"line {line}: no property (expected {sorted(allowed)})")
        elif not any(s in allowed for s in statuses):
            failures.append(f"line {line}: got {statuses}, expected {sorted(allowed)}")
    return failures


def cmd_replay(ns: argparse.Namespace) -> int:
    plugins = Path(ns.plugins).resolve()
    cases_root = Path(ns.cases).resolve()
    report: dict[str, Any] = {"domains": []}
    all_ok = True
    for cases_file in sorted(cases_root.glob("*/cases.json")):
        spec = json.loads(cases_file.read_text())
        dom_report: dict[str, Any] = {
            "domain": spec["domain"],
            "native_domain": spec["native_domain"],
            "verified_domain": spec["verified_domain"],
            "cases": [],
        }
        for case in spec["cases"]:
            cfile = cases_file.parent / case["file"]
            base = case.get("base_domains", "cvalue")
            row: dict[str, Any] = {
                str(k): case.get(k) for k in ("id", "issue", "role", "file", "truth")
            }
            for side, dom in (("native", spec["native_domain"]), ("verified", spec["verified_domain"])):
                with tempfile.TemporaryDirectory() as tmp:
                    res = run_frama_c(
                        plugins, cfile, f"{base},{dom}", list(case.get("args", [])), Path(tmp)
                    )
                fails = check_expect(res, case["file"], case["expect"].get(side, []))
                row[side] = {
                    "exit": res["exit"],
                    "crash": res["crash"],
                    "seconds": round(res["seconds"], 3),
                    "user_assertions": [
                        {"line": p["line"], "status": p["status"], "property": p["property"]}
                        for p in res["properties"]
                        if is_claim(p["kind"])
                        and (p["file"] == case["file"] or p["file"].endswith(case["file"]))
                    ],
                    "expectations_met": not fails,
                    "failures": fails,
                }
                all_ok = all_ok and not fails
            # Same analysis with the base domains only (no native or verified
            # domain): tells whether a verified status needs the domain.
            with tempfile.TemporaryDirectory() as tmp:
                res = run_frama_c(plugins, cfile, base, list(case.get("args", [])), Path(tmp))
            base_status = {
                p["line"]: p["status"]
                for p in res["properties"]
                if is_claim(p["kind"]) and p["file"].endswith(case["file"])
            }
            row["base_only"] = {"domains": base, "crash": res["crash"], "statuses": base_status}
            row["verified_decides_beyond_base"] = sorted(
                {
                    a["line"]
                    for a in row["verified"]["user_assertions"]
                    if a["status"] in ("Valid", "Invalid") and base_status.get(a["line"]) == "Unknown"
                }
            )
            dom_report["cases"].append(row)
            print(
                f"[replay] {spec['domain']}/{case['id']}: "
                f"native {'ok' if row['native']['expectations_met'] else 'MISMATCH'}, "
                f"verified {'ok' if row['verified']['expectations_met'] else 'MISMATCH'}",
                flush=True,
            )
        report["domains"].append(dom_report)
    Path(ns.out).write_text(json.dumps(report, indent=2) + "\n")
    return 0 if all_ok else 1


# ---------------------------------------------------------------------------
# Benchmark
# ---------------------------------------------------------------------------

FINAL_RE = re.compile(r"^\[eva:final-states\] Values at end of function (\S+):")
REACHED_RE = re.compile(r"(\d+) statements reached \(out of (\d+)\)")
ALARMS_RE = re.compile(r"^\s*(\d+) alarms? generated by the analysis", re.M)


def final_values(output: str, function: str = "main") -> dict[str, str]:
    """Parses Eva's final values of [function] (one binding per variable)."""
    values: dict[str, str] = {}
    current: str | None = None
    name: str | None = None
    for raw in output.splitlines():
        m = FINAL_RE.match(raw)
        if m:
            current = m.group(1)
            name = None
            continue
        if raw.startswith("["):
            current = None
            continue
        if current != function:
            continue
        b = re.match(r"^  (\S+) IN (.*)$", raw) or re.match(r"^  (\S+) ∈ (.*)$", raw)
        if b:
            name = b.group(1)
            values[name] = b.group(2).strip()
        elif name is not None and raw.startswith("    "):
            values[name] += " " + raw.strip()
    return values


def value_contains(text: str, n: int) -> bool | None:
    """Does Eva's printed integer value contain n? None when unparseable."""
    t = text.strip()
    if t.startswith("[--..--]"):
        return True
    m = re.fullmatch(r"\{([-\d; ]+)\}", t)
    if m:
        return n in {int(x) for x in m.group(1).replace(" ", "").split(";") if x}
    m = re.fullmatch(r"\[(-?\d+|--)\.\.(-?\d+|--)\](?:,(-?\d+)%(\d+))?", t)
    if m:
        lo = None if m.group(1) == "--" else int(m.group(1))
        hi = None if m.group(2) == "--" else int(m.group(2))
        if lo is not None and n < lo:
            return False
        if hi is not None and n > hi:
            return False
        if m.group(4):
            return (n - int(m.group(3))) % int(m.group(4)) == 0
        return True
    return None


def summarize(res: dict[str, Any], cfile: str) -> dict[str, Any]:
    statuses: dict[str, int] = {}
    alarms = 0
    for p in res["properties"]:
        if is_claim(p["kind"]) and p["file"].endswith(cfile):
            statuses[p["status"]] = statuses.get(p["status"], 0) + 1
    m = ALARMS_RE.search(res["output"])
    if m:
        alarms = int(m.group(1))
    reached = REACHED_RE.findall(res["output"])
    reached_total = sum(int(a) for a, _ in reached)
    total = sum(int(b) for _, b in reached)
    return {
        "assertions": statuses,
        "alarms": alarms,
        "statements_reached": reached_total,
        "statements_total": total,
    }


def bench_one(
    plugins: Path,
    prog: dict[str, Any],
    corpus: Path,
    config: dict[str, Any],
    runs: int,
) -> dict[str, Any]:
    cfile = corpus / prog["file"]
    oracle = read_oracle(corpus, prog)
    times = []
    last: dict[str, Any] = {}
    with tempfile.TemporaryDirectory() as tmp:
        for i in range(runs + 1):  # first run is the warm-up
            res = run_frama_c(
                plugins, cfile, config["domains"], list(prog.get("eva_args", [])), Path(tmp),
                env_extra=config.get("env"),
            )
            if i > 0:
                times.append(res["seconds"])
            last = res
    summ = summarize(last, prog["file"])
    finals = final_values(last["output"])
    containment: dict[str, Any] = {}
    misses = 0
    for g, v in oracle.items():
        txt = finals.get(g)
        ok = value_contains(txt, v) if txt is not None else None
        containment[g] = {"concrete": v, "eva": txt, "contained": ok}
        if ok is False:
            misses += 1
    return {
        "program": prog["id"],
        "config": config["name"],
        "exit": last["exit"],
        "crash": last["crash"],
        "median_seconds": round(statistics.median(times), 4) if times else None,
        "all_seconds": [round(t, 4) for t in times],
        "gc": last["gc"],
        **summ,
        "oracle": containment,
        "soundness_misses": misses,
        "oracle_contained": sum(1 for x in containment.values() if x["contained"] is True),
        "oracle_unchecked": sum(1 for x in containment.values() if x["contained"] is None),
    }


def read_oracle(corpus: Path, prog: dict[str, Any]) -> dict[str, int]:
    gt_file = corpus.parent / "ground_truth.json"
    if gt_file.exists():
        gt = json.loads(gt_file.read_text())
        progs = gt.get("programs", gt)
        entry = progs.get(prog["id"]) if isinstance(progs, dict) else None
        if entry is None and isinstance(progs, list):
            entry = next((p for p in progs if p.get("id") == prog["id"]), None)
        if entry and isinstance(entry.get("oracle"), dict):
            return {k: int(v) for k, v in entry["oracle"].items()}
        if entry and isinstance(entry.get("oracle_lines"), list):
            lines = [str(x).split() for x in entry["oracle_lines"]]
            return {p[1]: int(p[2]) for p in lines if len(p) == 3 and p[0] == "ORACLE"}
    # Fallback: compile and run the program to read its ORACLE lines.
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "a.out"
        subprocess.run(
            ["gcc", "-std=c99", "-O0", str(corpus / prog["file"]), "-o", str(exe)],
            check=True, capture_output=True,
        )
        out = subprocess.run([str(exe)], check=True, capture_output=True, text=True).stdout
    oracle = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "ORACLE":
            oracle[parts[1]] = int(parts[2])
    return oracle


def configs_for(prog: dict[str, Any]) -> list[dict[str, Any]]:
    out = [{"name": "cvalue", "domains": "cvalue", "family": "baseline"}]
    for dom in prog.get("domains_of_interest", []):
        if dom not in DOMAINS:
            continue
        native, verified = DOMAINS[dom]
        out.append({"name": f"native:{native}", "domains": f"cvalue,{native}", "family": dom})
        out.append({"name": f"verified:{verified}", "domains": f"cvalue,{verified}", "family": dom})
        out.append(
            {
                "name": f"verified-fast:{verified}",
                "domains": f"cvalue,{verified}",
                "family": dom,
                "env": {"DROPIN_FAST_PATH": "1"},
            }
        )
    combo = [d for d in ("sign", "equality", "symbolic-locations") if d in prog.get("domains_of_interest", [])]
    if len(combo) >= 2:
        out.append({"name": "native:combo", "domains": "cvalue," + ",".join(DOMAINS[d][0] for d in combo), "family": "combo"})
        out.append({"name": "verified:combo", "domains": "cvalue," + ",".join(DOMAINS[d][1] for d in combo), "family": "combo"})
    return out


def cmd_bench(ns: argparse.Namespace) -> int:
    plugins = Path(ns.plugins).resolve()
    corpus = Path(ns.corpus).resolve()
    manifest = json.loads((corpus / "manifest.json").read_text())
    programs = manifest["programs"] if isinstance(manifest, dict) else manifest
    available = set(ns.available.split(",")) if ns.available else None
    jobs = []
    for prog in programs:
        cfgs = configs_for(prog)
        if ns.baseline_only:
            cfgs = cfgs[:1]
        for cfg in cfgs:
            ver = cfg["name"].split(":", 1)
            if available is not None and ver[0].startswith("verified") and ver[1] not in available and ver[1] != "combo":
                continue
            jobs.append((prog, cfg))
    results = []
    with ThreadPoolExecutor(max_workers=ns.jobs) as pool:
        futs = [pool.submit(bench_one, plugins, p, corpus, c, ns.runs) for p, c in jobs]
        for f in futs:
            r = f.result()
            results.append(r)
            print(f"[bench] {r['program']} {r['config']}: {r['median_seconds']}s "
                  f"exit={r['exit']} misses={r['soundness_misses']}", flush=True)
    Path(ns.out).write_text(json.dumps({"runs": ns.runs, "jobs": ns.jobs, "results": results}, indent=2) + "\n")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("replay")
    r.add_argument("--plugins", required=True)
    r.add_argument("--cases", required=True)
    r.add_argument("--out", required=True)
    b = sub.add_parser("bench")
    b.add_argument("--plugins", required=True)
    b.add_argument("--corpus", required=True)
    b.add_argument("--out", required=True)
    b.add_argument("--runs", type=int, default=5)
    b.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) // 4))
    b.add_argument("--available", default="", help="comma-separated verified domain names built")
    b.add_argument("--baseline-only", action="store_true", help="only -eva-domains cvalue")
    ns = ap.parse_args()
    return cmd_replay(ns) if ns.cmd == "replay" else cmd_bench(ns)


if __name__ == "__main__":
    sys.exit(main())
