"""Part B of the Numerors_core differential suite: live reproducers.

Runs each reproducer of live/ with Frama-C (-eva -eva-domains numerors) and
checks the defect, then a control run that must behave soundly.  The concrete
float values come from the Cvalue domain printed next to Numerors (the two
domains run together), the true rounding errors from exact rational
arithmetic on binary64 values (Python fractions and floats, correctly
rounded).

usage: python3 check_live.py LIVE_DIR WORK_DIR OUT_JSON
LIVE_TARGET=beta (34.0~beta, the default of this file alone) or master (438c6df4; run_diff.sh sets
the target from `frama-c -version` when it is not given): the master-only
regression #139 must reproduce on master and stay sound on 34.0~beta.
"""

from __future__ import annotations

import json
import math
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

NUM = r"[-+]?(?:inf|nan|\d+\.?\d*(?:e[-+]?\d+)?)"
TOL = 1e-10


def run_framac(src: Path, work: Path, opts: list[str], numerors: bool, timeout: int) -> tuple[int, str]:
    work.mkdir(parents=True, exist_ok=True)
    target = work / "t.c"
    shutil.copyfile(src, target)
    cmd = ["frama-c", "-no-unicode", "-eva"]
    if numerors:
        cmd += ["-eva-domains", "numerors", "-eva-msg-key", "d-numerors"]
    cmd += opts + [str(target)]
    try:
        proc = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=timeout, check=False)
        return proc.returncode, proc.stdout + proc.stderr
    except subprocess.TimeoutExpired:
        return 124, ""


def parse_vars(text: str) -> dict[str, dict[str, tuple[float, float]]]:
    """Variables of the last Frama_C_domain_show_each block that prints them."""
    out: dict[str, dict[str, tuple[float, float]]] = {}
    lines = text.splitlines()
    for i, line in enumerate(lines):
        m = re.match(r"^\s+(\w+) : # cvalue: (.*)$", line)
        if not m:
            continue
        name, cv = m.group(1), m.group(2).strip()
        entry: dict[str, tuple[float, float]] = {}
        if cv.startswith("{"):
            vals = [float(v) for v in re.findall(NUM, cv)]
            if vals:
                entry["cvalue"] = (min(vals), max(vals))
        else:
            vals = [float(v) for v in re.findall(NUM, cv)]
            if len(vals) >= 2:
                entry["cvalue"] = (vals[0], vals[1])
        for j in range(i + 1, min(i + 5, len(lines))):
            for key in ("Real", "Absolute", "Relative"):
                mm = re.search(key + r"\s*: \[(" + NUM + r") \.\. (" + NUM + r")\]", lines[j])
                if mm:
                    entry[key] = (float(mm.group(1)), float(mm.group(2)))
        out[name] = entry
    return out


def outside(value: float, lo: float, hi: float) -> bool:
    tol = TOL * max(abs(lo), abs(hi), abs(value), 1e-300)
    return value < lo - tol or value > hi + tol


def float_outside_numerors(v: dict[str, tuple[float, float]]) -> bool:
    """Some float value allowed by Cvalue lies outside Real + Absolute."""
    if "cvalue" not in v or "Real" not in v or "Absolute" not in v:
        return False
    lo = v["Real"][0] + v["Absolute"][0]
    hi = v["Real"][1] + v["Absolute"][1]
    return outside(v["cvalue"][0], lo, hi) or outside(v["cvalue"][1], lo, hi)


def check(case: dict, live: Path, work: Path) -> dict:
    src = live / case["file"]
    wd = work / case["id"]
    kind = case["kind"]
    res: dict = {"id": case["id"], "issue": case["issue"], "kind": kind}
    if kind == "crash":
        rc, out = run_framac(src, wd, [], True, 120)
        res["exit_code"] = rc
        res["reproduced"] = rc == 125 and 'Invalid_argument("0")' in out
        rc2, _ = run_framac(src, wd, [], False, 120)
        res["control_ok"] = rc2 == 0
    elif kind == "hang":
        rc, _ = run_framac(src, wd, [], True, case.get("timeout", 60))
        res["exit_code"] = rc
        res["reproduced"] = rc == 124
        rc2, _ = run_framac(src, wd, [], False, 120)
        res["control_ok"] = rc2 == 0
    elif kind == "dead_branch":
        rc, out = run_framac(src, wd, [], True, 120)
        res["reproduced"] = rc == 0 and "NON TERMINATING FUNCTION" in out
        rc2, out2 = run_framac(src, wd, [], False, 120)
        res["control_ok"] = rc2 == 0 and "Frama_C_show_each: {2}" in out2
    elif kind == "float_outside":
        rc, out = run_framac(src, wd, case.get("opts", []), True, 120)
        vs = parse_vars(out)
        bad = [n for n in case["vars"] if n in vs and float_outside_numerors(vs[n])]
        res["parsed"] = {n: vs.get(n) for n in case["vars"]}
        res["reproduced"] = rc == 0 and bad == case["vars"]
        ctrl = case["control_vars"]
        res["control_parsed"] = {n: vs.get(n) for n in ctrl}
        res["control_ok"] = (
            rc == 0
            and all("cvalue" in (vs.get(n) or {}) for n in case["vars"])
            and all("Real" in (vs.get(n) or {}) and not float_outside_numerors(vs[n]) for n in ctrl)
        )
    elif kind == "abs_excludes":
        x = 1.000001 - 1.0
        true_err = float(Fraction(math.sqrt(x)) - Fraction(1, 1000))
        rc, out = run_framac(src, wd, ["-eva-numerors-interaction", "none"], True, 120)
        vs = parse_vars(out)
        ab = (vs.get("s") or {}).get("Absolute")
        res["true_error"] = true_err
        res["absolute_none"] = ab
        res["reproduced"] = rc == 0 and ab is not None and outside(true_err, ab[0], ab[1])
        rc2, out2 = run_framac(src, wd, [], True, 120)
        ab2 = (parse_vars(out2).get("s") or {}).get("Absolute")
        res["absolute_both"] = ab2
        res["control_ok"] = rc2 == 0 and ab2 is not None and not outside(true_err, ab2[0], ab2[1])
    elif kind == "zero_error_claimed":
        rc, out = run_framac(src, wd, [], True, 120)
        vs = parse_vars(out)
        ab = (vs.get("d") or {}).get("Absolute")
        res["absolute"] = ab
        res["reproduced"] = rc == 0 and ab == (0.0, 0.0)
        res["control_ok"] = rc == 0 and ab is not None
    else:
        raise ValueError(kind)
    return res


CASES = [
    {"id": "live_elementary_log2_zero", "issue": 130, "file": "elementary_log2_zero.c", "kind": "crash"},
    {
        "id": "live_pow2_scaling_underflow",
        "issue": 131,
        "file": "pow2_scaling_underflow.c",
        "kind": "float_outside",
        "vars": ["w"],
        "control_vars": ["c"],
    },
    {
        "id": "live_backward_compare_on_reals",
        "issue": 132,
        "file": "backward_compare_on_reals.c",
        "kind": "dead_branch",
    },
    {
        "id": "live_backward_compare_on_reals_ne",
        "issue": 132,
        "file": "backward_compare_on_reals_ne.c",
        "kind": "dead_branch",
    },
    {
        "id": "live_int_to_float_cast_exact",
        "issue": 133,
        "file": "int_to_float_cast_exact.c",
        "kind": "float_outside",
        "vars": ["f"],
        "control_vars": ["g"],
    },
    {
        "id": "live_sqrt_infinite_bound_hang",
        "issue": 134,
        "file": "sqrt_infinite_bound_hang.c",
        "kind": "hang",
        "timeout": 60,
    },
    {
        "id": "live_sqrt_relative_top_hang",
        "issue": 134,
        "file": "sqrt_relative_top_hang.c",
        "kind": "hang",
        "timeout": 60,
    },
    {"id": "live_sqrt_absolute_scale", "issue": 135, "file": "sqrt_absolute_scale.c", "kind": "abs_excludes"},
    {
        "id": "live_double_interval_real_bounds",
        "issue": 136,
        "file": "double_interval_real_bounds.c",
        "kind": "float_outside",
        "vars": ["x"],
        "control_vars": ["y"],
    },
    {
        "id": "live_represents_double_rounding",
        "issue": 137,
        "file": "represents_double_rounding.c",
        "kind": "float_outside",
        "vars": ["f"],
        "control_vars": ["h", "c"],
    },
    {
        "id": "live_cast_singleton_real_rounding",
        "issue": 138,
        "file": "cast_singleton_real_rounding.c",
        "kind": "float_outside",
        "vars": ["h"],
        "control_vars": ["c"],
    },
    {
        "id": "live_sterbenz_zero_endpoint",
        "issue": 139,
        "file": "sterbenz_zero_endpoint.c",
        "kind": "zero_error_claimed",
        "master_only": True,
    },
]


def main() -> int:
    live, work, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    target = "master" if (len(sys.argv) > 4 and sys.argv[4] == "master") else None
    target = target or os.environ.get("LIVE_TARGET", "beta")
    version = subprocess.run(["frama-c", "-version"], capture_output=True, text=True, check=False).stdout.strip()
    results = []
    ok = True
    for case in CASES:
        r = check(case, live, work)
        expect = not (case.get("master_only") and target != "master")
        r["expected_reproduced"] = expect
        r["passed"] = (r["reproduced"] == expect) and r["control_ok"]
        ok = ok and r["passed"]
        print(f"[live] {case['id']}: reproduced={r['reproduced']} expected={expect} control={r['control_ok']}")
        results.append(r)
    report = {"target": target, "frama_c_version": version, "cases": results, "all_reproduced": ok}
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
