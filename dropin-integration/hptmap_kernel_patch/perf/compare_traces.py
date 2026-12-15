"""Compare two ptests runs of the same suites, process by process.

    python3 compare_traces.py A_TRACE B_TRACE [--log-a LOG --log-b LOG] [--wall-a S --wall-b S]

A trace is the dune trace of `dev/test.sh -p SUITES -- -j 4 --trace-file F`, or its reduction by
trace_procs.py. A test is a `wtests.exe` process, keyed by its directory and its arguments with
the source root (`/home/opam/<tree>`) replaced, so the same test of two trees has one key. CPU is
user + system time of that process and the processes it waited for. Prints a JSON object.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from typing import Any

from trace_procs import rows

ROOT = re.compile(r"/home/opam/[A-Za-z0-9_.-]+")
WATCHED = ("format/result printf.0", "constructs/result quantif.0", "inductive/result fibo.0")


def tests(path: str) -> dict[tuple[str, str], dict[str, Any]]:
    out = {}
    for r in rows(path):
        if r["user"] is None or not r["prog"].endswith("wtests.exe"):
            continue
        out[(r["dir"], ROOT.sub("ROOT", " ".join(r["args"])))] = r
    return out


def cpu(r: dict[str, Any]) -> float:
    return float(r["user"]) + float(r["sys"])


def failing(log: str | None) -> list[str] | None:
    if log is None:
        return None
    txt = Path(log).read_text(encoding="utf-8", errors="replace")
    return sorted(set(re.findall(r'dune build @"([^"]+)": Error', txt)))


def name(key: tuple[str, str]) -> str:
    m = re.search(r"-brief (\S+)\.exec\.wtests", key[1])
    return f"{key[0].removeprefix('_build/default/')} {m.group(1) if m else '?'}"


def compare(a_path: str, b_path: str, log_a: str | None, log_b: str | None) -> dict[str, Any]:
    a, b = tests(a_path), tests(b_path)
    common = sorted(set(a) & set(b))
    ta = sum(cpu(a[k]) for k in common)
    tb = sum(cpu(b[k]) for k in common)
    watched = {}
    for k in common:
        n = name(k)
        if any(n.endswith(w) for w in WATCHED):
            watched[n] = {"a": round(cpu(a[k]), 2), "b": round(cpu(b[k]), 2), "ratio": round(cpu(b[k]) / cpu(a[k]), 2)}
    heavy = [k for k in common if cpu(a[k]) >= 1.0]
    largest = sorted(heavy, key=lambda k: cpu(b[k]) / cpu(a[k]), reverse=True)[:5]
    fa, fb = failing(log_a), failing(log_b)
    return {
        "tests": {"a": len(a), "b": len(b), "common": len(common)},
        "cpu_seconds": {"a": round(ta, 1), "b": round(tb, 1), "ratio": round(tb / ta, 3)},
        "watched_tests_cpu_seconds": dict(sorted(watched.items())),
        "largest_ratios_among_tests_of_1s_or_more": [
            {
                "test": name(k),
                "a": round(cpu(a[k]), 2),
                "b": round(cpu(b[k]), 2),
                "ratio": round(cpu(b[k]) / cpu(a[k]), 2),
            }
            for k in largest
        ],
        "failing": None if fa is None or fb is None else {"a": fa, "b": fb, "identical": fa == fb},
    }


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("a")
    p.add_argument("b")
    p.add_argument("--log-a")
    p.add_argument("--log-b")
    p.add_argument("--wall-a", type=float)
    p.add_argument("--wall-b", type=float)
    args = p.parse_args()
    res = compare(args.a, args.b, args.log_a, args.log_b)
    if args.wall_a and args.wall_b:
        res["wall_seconds"] = {"a": args.wall_a, "b": args.wall_b, "ratio": round(args.wall_b / args.wall_a, 3)}
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
