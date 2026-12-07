"""Seeded C snippets for the Eva float builtins (Part C of run_diff.sh).

Each program draws its inputs with Frama_C_double_interval /
Frama_C_float_interval and calls the libm functions that Eva replaces by its
float builtins.  The same source, compiled with gcc -lm at several concrete
sample points of each interval, gives the run-time results; Frama-C prints the
abstract results with Frama_C_show_each (-float-print hex).  A concrete result
outside every printed abstract value of its call site, or a call site that
Frama-C reports as dead while it is reached, is a soundness failure.

Usage: python3 seeded_snippets.py <work_dir> <n_programs> <seed> <out_json>
"""

import json
import math
import os
import random
import re
import struct
import subprocess
import sys
from typing import Any

UNARY = ["exp", "log", "log10", "sqrt", "cos", "sin", "acos", "asin", "atan", "floor", "ceil", "trunc", "round", "fabs"]
BINARY = ["pow", "fmod", "atan2"]
SAMPLES = 5

HEADER = r"""#include <math.h>
#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define DIN(lo, hi, c) Frama_C_double_interval((lo), (hi))
#define FIN(lo, hi, c) Frama_C_float_interval((lo), (hi))
#define SHOW(name, v) Frama_C_show_each_##name(v)
#else
#define DIN(lo, hi, c) (c)
#define FIN(lo, hi, c) (c)
#define SHOW(name, v) printf(#name " %a\n", (double)(v))
#endif
"""


def to_single(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def hexlit(x: float, single: bool) -> str:
    if math.isinf(x):
        return ("-" if x < 0 else "") + ("INFINITY" if not single else "(float)INFINITY")
    s = float.hex(x)
    return s + ("f" if single else "")


def interesting(rng: random.Random, single: bool) -> float:
    pool = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        2.0,
        -2.0,
        0.5,
        -0.5,
        3.0,
        -3.0,
        0.1,
        1e-3,
        7.0,
        1.5707963267948966,
        3.141592653589793,
        0.7853981633974483,
        100.0,
        1e20,
        -1e20,
        5e-324 if not single else 1.401298464324817e-45,
    ]
    r = rng.random()
    if r < 0.4:
        x = rng.choice(pool)
    elif r < 0.7:
        x = rng.uniform(-6.0, 6.0)
    else:
        x = rng.uniform(-1.0, 1.0) * 10.0 ** rng.randint(-12, 12)
    return to_single(x) if single else x


def make_interval(rng: random.Random, single: bool):
    a, b = interesting(rng, single), interesting(rng, single)
    lo, hi = min(a, b), max(a, b)
    if rng.random() < 0.2:
        hi = lo
    samples = [lo, hi]
    for _ in range(SAMPLES - 2):
        v = rng.uniform(lo, hi)
        samples.append(to_single(v) if single else v)
    samples = [min(max(v, lo), hi) for v in samples]
    return lo, hi, samples


def gen(idx: int, rng: random.Random):
    lines = [HEADER, "int main(void)", "{"]
    calls = []
    inputs = []
    del idx
    for k in range(rng.randint(4, 8)):
        single = rng.random() < 0.4
        ty = "float" if single else "double"
        mac = "FIN" if single else "DIN"
        sfx = "f" if single else ""
        if rng.random() < 0.65:
            fn = rng.choice(UNARY)
            lo, hi, s = make_interval(rng, single)
            name = f"x{k}"
            inputs.append((name, ty, mac, lo, hi, s, single))
            lines.append(f"  {ty} r{k} = {fn}{sfx}({name});")
            calls.append((k, fn + sfx))
        else:
            fn = rng.choice(BINARY)
            lo, hi, s = make_interval(rng, single)
            lo2, hi2, s2 = make_interval(rng, single)
            n1, n2 = f"x{k}", f"y{k}"
            inputs.append((n1, ty, mac, lo, hi, s, single))
            inputs.append((n2, ty, mac, lo2, hi2, s2, single))
            lines.append(f"  {ty} r{k} = {fn}{sfx}({n1}, {n2});")
            calls.append((k, fn + sfx))
        lines.append(f"  SHOW(r{k}, r{k});")
    decls = []
    for name, ty, mac, lo, hi, s, single in inputs:
        arr = ", ".join(hexlit(v, single) for v in s)
        decls.append(f"  static const {ty} S_{name}[{SAMPLES}] = {{ {arr} }};")
        decls.append(f"  {ty} {name} = {mac}({hexlit(lo, single)}, {hexlit(hi, single)}, S_{name}[SAMPLE]);")
    src = "\n".join(lines[:3] + decls + lines[3:] + ["  return 0;", "}", ""])
    return src, calls


VAL = r"(-?inf|NaN|-?0x[0-9a-fA-F.]+p[-+]?\d+|-?0\.|0)"


def parse_abstract(text: str):
    """Return (intervals, has_nan) for one show_each value printed with -float-hex."""
    text = text.strip()
    has_nan = "NaN" in text
    itvs = []
    for lo, hi in re.findall(r"\[\s*" + VAL + r"\s*\.\.\s*" + VAL + r"\s*\]", text):
        itvs.append((conv(lo), conv(hi)))
    for v in re.findall(r"\{\s*([^};]+?)\s*[;}]", text):
        for tok in v.split(";"):
            tok = tok.strip()
            if tok and tok != "NaN":
                itvs.append((conv(tok), conv(tok)))
    return itvs, has_nan


def conv(tok: str) -> float:
    tok = tok.strip()
    if tok in ("inf", "+inf"):
        return math.inf
    if tok == "-inf":
        return -math.inf
    if tok in ("0", "0."):
        return 0.0
    if tok == "-0.":
        return -0.0
    return float.fromhex(tok)


def key(x: float) -> int:
    b = struct.unpack("<q", struct.pack("<d", x))[0]
    return b if b >= 0 else b ^ 0x7FFFFFFFFFFFFFFF


def contained(x: float, itvs, has_nan) -> bool:
    if math.isnan(x):
        return has_nan
    return any(key(lo) <= key(x) <= key(hi) for lo, hi in itvs)


def main() -> int:
    work, n_programs, seed, out_json = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rng = random.Random(seed)
    os.makedirs(work, exist_ok=True)
    summary: dict[str, Any] = {
        "programs": 0,
        "calls": 0,
        "concrete_results": 0,
        "framac_crashes": 0,
        "framac_soundness_failures": 0,
        "attribution": {},
        "failure_samples": [],
        "functions": {},
    }
    for idx in range(n_programs):
        src, calls = gen(idx, rng)
        path = os.path.join(work, f"snip_{idx:03d}.c")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(src)
        concrete: dict[int, list[float]] = {k: [] for k, _ in calls}
        for s in range(SAMPLES):
            exe = os.path.join(work, f"snip_{idx:03d}_{s}")
            subprocess.run(["gcc", "-std=c99", "-O0", f"-DSAMPLE={s}", path, "-lm", "-o", exe], check=True)
            out = subprocess.run([exe], capture_output=True, text=True, check=True).stdout
            for line in out.splitlines():
                name, val = line.split(" ", 1)
                concrete[int(name[1:])].append(float.fromhex(val) if "nan" not in val else math.nan)
        fc = subprocess.run(
            [
                "frama-c",
                "-eva",
                "-float-print",
                "hex",
                "-no-unicode",
                "-warn-special-float",
                "none",
                "-eva-msg-key=-summary",
                path,
            ],
            capture_output=True,
            text=True,
        )
        log = fc.stdout + fc.stderr
        summary["programs"] += 1
        if fc.returncode != 0:
            summary["framac_crashes"] += 1
            continue
        shown: dict[int, list[Any]] = {}
        for m in re.finditer(r"Frama_C_show_each_r(\d+):\s*(.*)", log):
            shown.setdefault(int(m.group(1)), []).append(parse_abstract(m.group(2)))
        for k, fn in calls:
            summary["calls"] += 1
            stats = summary["functions"].setdefault(fn, {"calls": 0, "failures": 0})
            stats["calls"] += 1
            for x in concrete[k]:
                summary["concrete_results"] += 1
                ok = any(contained(x, itvs, has_nan) for itvs, has_nan in shown.get(k, []))
                if not ok:
                    summary["framac_soundness_failures"] += 1
                    stats["failures"] += 1
                    attr = "unexplained"
                    summary["attribution"][attr] = summary["attribution"].get(attr, 0) + 1
                    if len(summary["failure_samples"]) < 6:
                        summary["failure_samples"].append(
                            {
                                "program": os.path.basename(path),
                                "call": f"r{k} = {fn}",
                                "concrete": float.hex(x) if not math.isnan(x) else "nan",
                                "shown": [str(v) for v in shown.get(k, [])][:2],
                            }
                        )
    with open(out_json, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
    print(
        f"[snippets] programs={summary['programs']} calls={summary['calls']} "
        f"concrete={summary['concrete_results']} crashes={summary['framac_crashes']} "
        f"failures={summary['framac_soundness_failures']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
