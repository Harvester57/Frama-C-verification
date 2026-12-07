"""Live reproducers of the BuiltinsFloat_core defects (#106-#110) on Frama-C 34.0~beta.

Each reproducer is analysed by Frama-C and, where it has a concrete meaning,
compiled with gcc -lm and run.  For the Numerors defects the true absolute
error is computed with exact rational arithmetic on the binary64 values
printed by the concrete run, and compared with the absolute-error interval
claimed by Numerors.

Usage: python3 check_live.py <live_dir> <work_dir> <out_json>
"""

import json
import os
import re
import subprocess
import sys
from fractions import Fraction


def run(cmd, cwd=None):
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd)
    return p.returncode, p.stdout + p.stderr


def concrete(src, work, name):
    exe = os.path.join(work, name)
    subprocess.run(["gcc", "-std=c99", "-O0", src, "-lm", "-o", exe], check=True)
    return subprocess.run([exe], capture_output=True, text=True, check=True).stdout


def claimed_absolute(log, var):
    m = re.search(var + r" : # cvalue:.*?# numerors: Real\s*:\s*\[([^\]]*)\]\s*Absolute\s*:\s*\[([^\]]*)\]", log, re.S)
    if not m:
        return None
    lo, hi = (float(t.strip()) for t in m.group(2).split(".."))
    return lo, hi


def outside(true_err, interval):
    lo, hi = interval
    slack = max(abs(lo), abs(hi)) * 1e-9
    return not (lo - slack <= true_err <= hi + slack)


def main():
    live, work, out_json = sys.argv[1], sys.argv[2], sys.argv[3]
    os.makedirs(work, exist_ok=True)
    results = {}

    # bug_pow_nan_special_values (#106)
    src = os.path.join(live, "bf01_pow_nan_special_values.c")
    rc, log = run(["frama-c", "-eva", "-warn-special-float", "none", "-no-unicode", src])
    out = concrete(src, work, "bf01")
    fc_dead = "pow_nan_zero_is_one" not in log and "pow_one_nan_is_one" not in log
    conc_reached = "REACHED pow_nan_zero_is_one" in out and "REACHED pow_one_nan_is_one" in out
    results["live_pow_nan_special_values"] = {
        "github_issue": 106,
        "framac_exit": rc,
        "framac_pow_nan_y": "Frama_C_show_each_pow_nan_y: NaN" in log,
        "framac_pow_x_nan": "Frama_C_show_each_pow_x_nan: NaN" in log,
        "framac_branches_dead": fc_dead,
        "concrete_branches_reached": conc_reached,
        "reproduced": rc == 0 and fc_dead and conc_reached,
    }

    # bug_split_level_overflow (#107)
    src = os.path.join(live, "bf02_split_level_overflow.c")
    rc, log = run(["frama-c", "-eva", "-no-unicode", src])
    results["live_split_level_overflow"] = {
        "github_issue": 107,
        "framac_exit": rc,
        "uncaught_z_to_int": "Z.to_int" in log and "Builtins_split.aux_split" in log,
        "reproduced": rc == 125 and "Z.to_int" in log,
    }

    # bug_watch_outside_fatal (#110)
    src = os.path.join(live, "bf03_watch_outside_fatal.c")
    rc, log = run(["frama-c", "-eva", "-no-unicode", src])
    results["live_watch_outside_fatal"] = {
        "github_issue": 110,
        "framac_exit": rc,
        "fatal_message": "Call to builtin Frama_C_watch_value failed" in log,
        "reproduced": rc == 4 and "Call to builtin Frama_C_watch_value failed" in log,
    }

    numerors = [
        "-eva-domains",
        "numerors",
        "-eva-numerors-interaction",
        "none",
        "-eva-msg-key",
        "d-numerors",
        "-no-unicode",
    ]

    # bug_ieee754_elementary_threshold (#108)
    src = os.path.join(live, "bf04_ieee754_elementary_threshold.c")
    rc, log = run(["frama-c", "-eva"] + numerors + [src])
    out = dict(line.split(" ", 1) for line in concrete(src, work, "bf04").splitlines())
    y = Fraction(float.fromhex(out["y"]))
    true_err = y - Fraction(3, 10**20)
    claim = claimed_absolute(log, "y")
    results["live_ieee754_elementary_threshold"] = {
        "github_issue": 108,
        "framac_exit": rc,
        "claimed_absolute": claim,
        "true_absolute": float(true_err),
        "reproduced": rc == 0 and claim is not None and outside(float(true_err), claim),
    }

    # bug_ieee754_exactness_on_reals (#109)
    src = os.path.join(live, "bf05_ieee754_exactness_on_reals.c")
    rc, log = run(["frama-c", "-eva"] + numerors + [src])
    out = dict(line.split(" ", 1) for line in concrete(src, work, "bf05").splitlines())
    s = Fraction(float.fromhex(out["s"]))
    true_err = s - Fraction(10**10)
    claim = claimed_absolute(log, "s")
    results["live_ieee754_exactness_on_reals"] = {
        "github_issue": 109,
        "framac_exit": rc,
        "claimed_absolute": claim,
        "true_absolute": float(true_err),
        "concrete_s_equals_1e10": s == 10**10,
        "reproduced": rc == 0 and claim is not None and outside(float(true_err), claim),
    }

    summary = {"reproducers": results, "all_reproduced": all(r["reproduced"] for r in results.values())}
    with open(out_json, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
    for k, v in results.items():
        print(f"[live] {k}: reproduced={v['reproduced']}")
    return 0 if summary["all_reproduced"] else 1


if __name__ == "__main__":
    sys.exit(main())
