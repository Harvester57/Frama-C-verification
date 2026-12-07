"""Part C of the Numerors_core differential suite: seeded C snippets.

Generates straight-line binary64 programs (decimal literals, + - * /),
analyses each with Frama-C (-eva -eva-domains numerors), and checks every
variable against the concrete truth: its real value (exact rational
arithmetic on the decimal literals) and its float value (Python binary64
arithmetic, correctly rounded like C).  A variable is sound when its real
value lies in the Numerors [Real] interval and its error (float - real) in the
[Absolute] interval.

A violation is "known" when the variable depends on an operation that
matches an already tracked defect: #108 (a result magnitude below 2^-53) or
the #109 family (an exactness shortcut decided on the real values while the
float operation is rounded).  Any other violation is unknown and fails the
suite.

usage: python3 seeded_snippets.py WORK_DIR COUNT SEED OUT_JSON
"""

from __future__ import annotations

import json
import random
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

NUM = r"[-+]?(?:inf|nan|\d+\.?\d*(?:e[-+]?\d+)?)"
TOL = 1e-10
TINY = Fraction(1, 2**53)


def is_pow2(q: Fraction) -> bool:
    if q == 0:
        return True
    q = abs(q)
    n, d = q.numerator, q.denominator
    return (n & (n - 1) == 0) and (d & (d - 1) == 0)


def sterbenz_on_reals(a: Fraction, b: Fraction) -> bool:
    """IEEE754.is_linear_exact on singleton real values (34.0~beta)."""
    return (b / 2 <= a <= b * 2) or (a / 2 <= b <= a * 2) or a == 0 or b == 0


def gen_program(rng: random.Random) -> tuple[str, list[tuple[str, Fraction, float, bool]]]:
    vars_: list[tuple[str, Fraction, float, bool]] = []
    lines = ['#include "__fc_builtin.h"', "int main(void) {"]
    for i in range(rng.randint(2, 4)):
        m = rng.randint(1, 999) * rng.choice([1, -1])
        e = rng.randint(-3, 3)
        lit = f"{m}e{e}"
        real = Fraction(m) * (Fraction(10) ** e)
        flt = float(lit)
        lines.append(f"  double v{i} = {lit};")
        vars_.append((f"v{i}", real, flt, False))
    for _ in range(rng.randint(3, 6)):
        i = len(vars_)
        (na, ra, fa, ta) = rng.choice(vars_)
        (nb, rb, fb, tb) = rng.choice(vars_)
        op = rng.choice("+-*/")
        if op == "/" and (fb == 0.0 or rb == 0 or abs(fb) < 1e-3):
            op = "*"
        if op == "+":
            real, flt = ra + rb, fa + fb
            shortcut = sterbenz_on_reals(ra, -rb)
            on_floats = Fraction(fa) + Fraction(fb)
        elif op == "-":
            real, flt = ra - rb, fa - fb
            shortcut = sterbenz_on_reals(ra, rb)
            on_floats = Fraction(fa) - Fraction(fb)
        elif op == "*":
            real, flt = ra * rb, fa * fb
            shortcut = is_pow2(ra) or is_pow2(rb)
            on_floats = Fraction(fa) * Fraction(fb)
        else:
            real, flt = ra / rb, fa / fb
            shortcut = is_pow2(rb) or ra == 0
            on_floats = Fraction(fa) / Fraction(fb)
        exact_float = Fraction(flt) == on_floats
        known = ta or tb or (shortcut and not exact_float)
        known = known or (real != 0 and abs(real) < TINY) or (flt != 0.0 and abs(Fraction(flt)) < TINY)
        lines.append(f"  double v{i} = {na} {op} {nb};")
        vars_.append((f"v{i}", real, flt, known))
    names = ", ".join(v[0] for v in vars_)
    lines.append(f"  Frama_C_domain_show_each({names});")
    lines.append("  return 0;")
    lines.append("}")
    return "\n".join(lines) + "\n", vars_


def parse_vars(text: str) -> dict[str, dict[str, tuple[float, float]]]:
    out: dict[str, dict[str, tuple[float, float]]] = {}
    lines = text.splitlines()
    for i, line in enumerate(lines):
        m = re.match(r"^\s+(\w+) : # cvalue: (.*)$", line)
        if not m:
            continue
        entry: dict[str, tuple[float, float]] = {}
        for j in range(i + 1, min(i + 5, len(lines))):
            for key in ("Real", "Absolute"):
                mm = re.search(key + r"\s*: \[(" + NUM + r") \.\. (" + NUM + r")\]", lines[j])
                if mm:
                    entry[key] = (float(mm.group(1)), float(mm.group(2)))
        if "Real" not in entry and "⊤" in "".join(lines[i : i + 2]):
            entry["top"] = (0.0, 0.0)
        out[m.group(1)] = entry
    return out


def inside(value: float, lo: float, hi: float) -> bool:
    tol = TOL * max(abs(lo), abs(hi), abs(value), 1e-300)
    return lo - tol <= value <= hi + tol


def main() -> int:
    work, count, seed, out = Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), Path(sys.argv[4])
    work.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    stats = {
        "programs": 0,
        "variables_checked": 0,
        "framac_crashes": 0,
        "known_violations": 0,
        "framac_soundness_failures": 0,
        "top_values": 0,
    }
    failures = []
    for k in range(count):
        src, vars_ = gen_program(rng)
        path = work / f"snippet_{k:03d}.c"
        path.write_text(src, encoding="utf-8")
        try:
            proc = subprocess.run(
                ["frama-c", "-no-unicode", "-eva", "-eva-domains", "numerors", "-eva-msg-key", "d-numerors", str(path)],
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            rc, text = proc.returncode, proc.stdout + proc.stderr
        except subprocess.TimeoutExpired:
            rc, text = 124, ""
        stats["programs"] += 1
        if rc != 0:
            if rc == 125 and 'Invalid_argument("0")' in text:
                stats["known_violations"] += 1  # bug_elementary_log2_zero (#130)
                continue
            stats["framac_crashes"] += 1
            failures.append({"snippet": path.name, "exit_code": rc, "source": src})
            continue
        parsed = parse_vars(text)
        for name, real, flt, known in vars_:
            v = parsed.get(name, {})
            if "Real" not in v or "Absolute" not in v:
                stats["top_values"] += 1
                continue
            stats["variables_checked"] += 1
            err = float(Fraction(flt) - real)
            ok = inside(float(real), *v["Real"]) and inside(err, *v["Absolute"])
            if ok:
                continue
            if known:
                stats["known_violations"] += 1
            else:
                stats["framac_soundness_failures"] += 1
                failures.append(
                    {
                        "snippet": path.name,
                        "variable": name,
                        "real": str(real),
                        "float": flt,
                        "error": err,
                        "numerors": v,
                        "source": src,
                    }
                )
    report: dict[str, object] = dict(stats)
    report["seed"] = seed
    report["failures"] = failures[:20]
    out.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[snippets] {json.dumps(stats, sort_keys=True)}")
    return 0 if stats["framac_crashes"] == 0 and stats["framac_soundness_failures"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
