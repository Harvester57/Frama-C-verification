"""Driver of the AcslTyping_core five-part differential suite (see run_diff.sh).

Sub-commands:
  partb  LIVE_DIR OUT_JSON                       run diff/live/manifest.json on a scratch copy
  partc  CORPUS WP PRINT SAN MODEL OUT_JSON      three-way comparison of the seeded assertions
  run    ...                                     assemble diff_report.json from all parts
Exit codes of ``partc`` and ``run``: 0 passed, 1 a check failed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

PROVED = re.compile(r"Proved goals:\s+(\d+)\s*/\s*(\d+)")
VALID_A = re.compile(r"\[  Valid  \] Assertion 'A'")
STATUS_A = re.compile(r"\[[^\]]*\] Assertion 'A'")
PRINTED_A = re.compile(r"assert\s+A:(.*?);\s*\*/", re.S)

# Part C: a live soundness disagreement is attributed to a known defect only
# when swapping that single verified operation for its _upstream model
# reproduces the live verdict and the kernel's -print output shows the
# corresponding rewrite (fewer ^^ for #237, fewer (_Bool) casts for #240).
PARTC_EXPLANATIONS = (
    ("bug_pxor_true", "up_xor", "^^"),
    ("bug_numeric_coerce_bool_cast", "up_coerce", "_Bool"),
)


def sh(cmd: list[str], cwd: Path, timeout: int = 600, env: dict[str, str] | None = None) -> tuple[int, str]:
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT"
    return p.returncode, p.stdout + p.stderr


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8", errors="replace") if path.is_file() else ""


def load(path: str | Path) -> Any:
    return json.loads(Path(path).read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Part B
# ---------------------------------------------------------------------------


def check(kind: str, text: str | None, rc: int, out: str) -> bool:
    m = PROVED.findall(out)
    if kind == "all_proved":
        return bool(m) and all(a == b for a, b in m)
    if kind == "not_all_proved":
        return bool(m) and any(a != b for a, b in m)
    if kind == "contains":
        return text is not None and text in out
    if kind == "absent":
        return text is not None and text not in out
    if kind == "exit_nonzero":
        return rc != 0
    raise SystemExit(f"unknown check kind {kind}")


def run_case(run: dict[str, Any], live: Path, common: list[str]) -> dict[str, Any]:
    cmd = list(run["cmd"])
    if cmd[0] == "frama-c" and "-wp" in cmd and "-wp-cache" not in cmd:
        cmd += common
    rc, out = sh(cmd, live / run["cwd"])
    results = [check(c["kind"], c.get("text"), rc, out) for c in run["checks"]]
    return {
        "cwd": run["cwd"],
        "cmd": " ".join(run["cmd"]),
        "exit_code": rc,
        "proved": PROVED.findall(out),
        "checks_ok": all(results),
    }


def run_exec(ex: dict[str, Any], live: Path, tmp: Path) -> dict[str, Any]:
    src = live / ex["file"]
    defs = [f"-D{d}" for d in ex.get("defines", [])]
    configs = {
        "gcc_asan_ubsan": ["gcc", "-std=c99", "-O0", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"],
        "clang_O2": ["clang", "-std=c99", "-O2"],
    }
    san_env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0")
    san_err = ("ERROR: AddressSanitizer", "runtime error:", "UndefinedBehaviorSanitizer", "SUMMARY:")
    per: dict[str, bool] = {}
    for name, cc in configs.items():
        exe = tmp / (src.stem + "_" + name)
        rc, out = sh([*cc, *defs, str(src), "-o", str(exe)], live)
        if rc != 0:
            per[name] = False
            continue
        rc, out = sh([str(exe)], live, timeout=60, env=san_env)
        san_clean = not any(m in out for m in san_err)
        per[name] = san_clean and all(check(c["kind"], c.get("text"), rc, out) for c in ex["checks"])
    return {"file": ex["file"], "configs": per, "checks_ok": all(per.values())}


def partb(live: Path, out: Path) -> None:
    man = load(live / "manifest.json")
    common = man["wp_common"]
    tmp = live / "_exec"
    tmp.mkdir(exist_ok=True)
    defects = []
    for d in man["defects"]:
        reps = [run_case(r, live, common) for r in d["reproducers"]]
        ctls = [run_case(r, live, common) for r in d["controls"]]
        exs = [run_exec(e, live, tmp) for e in d["exec"]]
        entry = {
            "id": d["id"],
            "github_issue": d["github_issue"],
            "reproducers": reps,
            "controls": ctls,
            "exec_witnesses": exs,
            "reproduced_live": all(r["checks_ok"] for r in reps),
            "controls_ok": all(c["checks_ok"] for c in ctls),
            "exec_ok": all(e["checks_ok"] for e in exs),
        }
        print(
            f"[diff-B] {d['id']}: reproduced={entry['reproduced_live']} controls={entry['controls_ok']} "
            f"exec={entry['exec_ok']}"
        )
        defects.append(entry)
    out.write_text(json.dumps(defects, indent=1) + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# Part C
# ---------------------------------------------------------------------------


def partc(corpus: Path, wp: Path, prt: Path, san: Path, model: Path, out: Path) -> None:
    meta = load(corpus / "partc_meta.json")
    mod = {}
    for line in model.read_text(encoding="utf-8").splitlines():
        if line.strip():
            j = json.loads(line)
            mod[j["name"]] = j
    rows = []
    for p in meta:
        n = p["name"]
        san_txt = read(san / f"{n}.txt")
        san_ok = "DONE" in san_txt and "runtime error" not in san_txt and "ERROR: AddressSanitizer" not in san_txt
        m_truth = re.search(r"^TRUTH ([01])$", san_txt, re.M)
        truth = m_truth is not None and m_truth.group(1) == "1"
        mj = mod.get(n, {"ver": None, "up_all": None, "up_xor": None, "up_coerce": None})
        log = read(wp / f"{n}.txt")
        live_ran = STATUS_A.search(log) is not None
        live_proved = VALID_A.search(log) is not None
        m_print = PRINTED_A.search(read(prt / f"{n}.txt"))
        printed = " ".join(m_print.group(1).split()) if m_print else None
        src = p["assertion"]
        disagreement = live_proved and not truth
        explained_by = []
        if disagreement and printed is not None and mj["up_all"] is True:
            for defect, key, token in PARTC_EXPLANATIONS:
                if mj[key] is True and printed.count(token) < src.count(token):
                    explained_by.append(defect)
            # both rewrites needed together: no single swap flips the verdict
            if not explained_by and all(printed.count(t) < src.count(t) for _, _, t in PARTC_EXPLANATIONS):
                explained_by = [d for d, _, _ in PARTC_EXPLANATIONS]
        rows.append(
            {
                "name": n,
                "pattern": p["pattern"],
                "assertion": src,
                "printed": printed,
                "c_truth": truth,
                "sanitizers_clean": san_ok and m_truth is not None,
                "model_verdict": mj["ver"],
                "model_upstream_verdict": mj["up_all"],
                "model_matches_c": mj["ver"] is truth and m_truth is not None,
                "live_ran": live_ran and printed is not None,
                "live_proved": live_proved,
                "soundness_disagreement": disagreement,
                "explained_by": explained_by,
                "unexplained": disagreement and not explained_by,
                "incomplete": (not live_proved) and truth,
            }
        )
    explained: dict[str, int] = {d: 0 for d, _, _ in PARTC_EXPLANATIONS}
    for r in rows:
        for d in r["explained_by"]:
            explained[d] += 1
    summary: dict[str, Any] = {
        "programs": len(rows),
        "true_assertions": sum(1 for r in rows if r["c_truth"]),
        "false_assertions": sum(1 for r in rows if not r["c_truth"]),
        "model_matches_c": sum(1 for r in rows if r["model_matches_c"]),
        "sanitizers_clean": sum(1 for r in rows if r["sanitizers_clean"]),
        "live_ran": sum(1 for r in rows if r["live_ran"]),
        "live_proved": sum(1 for r in rows if r["live_proved"]),
        "live_agrees_with_c": sum(1 for r in rows if r["live_proved"] == r["c_truth"]),
        "soundness_disagreements": sum(1 for r in rows if r["soundness_disagreement"]),
        "explained_disagreements": explained,
        "unexplained_soundness_disagreements": sum(1 for r in rows if r["unexplained"]),
        "live_incomplete": sum(1 for r in rows if r["incomplete"]),
        "live_verdict_equals_upstream_model": sum(1 for r in rows if r["live_proved"] == r["model_upstream_verdict"]),
    }
    ok = (
        summary["model_matches_c"] == len(rows)
        and summary["sanitizers_clean"] == len(rows)
        and summary["live_ran"] == len(rows)
        and summary["unexplained_soundness_disagreements"] == 0
        and summary["true_assertions"] > 0
        and summary["false_assertions"] > 0
        and all(v > 0 for v in explained.values())
    )
    disagreements = [
        {k: r[k] for k in ("name", "assertion", "printed", "c_truth", "model_verdict", "explained_by")}
        for r in rows
        if r["soundness_disagreement"]
    ]
    out.write_text(
        json.dumps({"ok": ok, "summary": summary, "disagreements": disagreements, "programs": rows}, indent=1) + "\n",
        encoding="utf-8",
    )
    print(f"[diff-C] {json.dumps(summary)}")
    sys.exit(0 if ok else 1)


# ---------------------------------------------------------------------------
# Part D: live kernel answers vs the model's _upstream and verified answers
# ---------------------------------------------------------------------------

ATOMS = {"T": lambda p, q: True, "F": lambda p, q: False, "p": lambda p, q: p, "q": lambda p, q: q}
OPS = {
    "not": lambda a, b: not a,
    "and": lambda a, b: a and b,
    "or": lambda a, b: a or b,
    "xor": lambda a, b: a != b,
    "imp": lambda a, b: (not a) or b,
    "iff": lambda a, b: a == b,
}


def sem(shape: Any, p: bool, q: bool) -> bool:
    if isinstance(shape, str):
        return ATOMS[shape](p, q)
    tag, *args = shape
    vals = [sem(a, p, q) for a in args]
    if tag == "if":
        return vals[1] if vals[0] else vals[2]
    if tag == "not":
        return not vals[0]
    return bool(OPS[tag](vals[0], vals[1]))


def input_sem(name: str, p: bool, q: bool) -> bool:
    return not p if name == "np" else ATOMS[name](p, q)


def expected_conn(op: str, a: str, b: str, p: bool, q: bool) -> bool:
    if op == "not":
        return not input_sem(a, p, q)
    if op == "if":
        return input_sem(a, p, q) if p else input_sem(b, p, q)
    return bool(OPS[op](input_sem(a, p, q), input_sem(b, p, q)))


def correct(shape: Any, op: str, a: str, b: str) -> bool:
    return all(sem(shape, p, q) == expected_conn(op, a, b, p, q) for p in (False, True) for q in (False, True))


def tdiv(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b > 0) else -q


class Undefined(Exception):
    pass


def fold_truth(toks: list[str]) -> tuple[int, list[str]]:
    if toks[0] == "K":
        return int(toks[1]), toks[2:]
    if toks[0] == "U":
        v, rest = fold_truth(toks[2:])
        return {"neg": -v, "bnot": ~v, "lnot": int(v == 0)}[toks[1]], rest
    op = toks[1]
    a, rest = fold_truth(toks[2:])
    b, rest = fold_truth(rest)
    if op in ("div", "mod") and b == 0:
        raise Undefined
    if op in ("shl", "shr") and b < 0:
        raise Undefined
    table = {
        "add": lambda: a + b,
        "sub": lambda: a - b,
        "mul": lambda: a * b,
        "div": lambda: tdiv(a, b),
        "mod": lambda: a - b * tdiv(a, b),
        "band": lambda: a & b,
        "bor": lambda: a | b,
        "bxor": lambda: a ^ b,
        "shl": lambda: a << b,
        "shr": lambda: a >> b,
        "eq": lambda: int(a == b),
        "ne": lambda: int(a != b),
        "le": lambda: int(a <= b),
        "ge": lambda: int(a >= b),
        "lt": lambda: int(a < b),
        "gt": lambda: int(a > b),
        "land": lambda: int(a != 0 and b != 0),
        "lor": lambda: int(a != 0 or b != 0),
    }
    return table[op](), rest


def fold_truth_of(line: str) -> str | None:
    try:
        v, rest = fold_truth(line.split()[1:])
    except Undefined:
        return None
    assert not rest
    return str(v)


def norm_fold(v: str | None) -> str | None:
    return "crash" if isinstance(v, str) and v.startswith("crash") else v


KIND = {
    "bool": (1, False),
    "char": (8, True),
    "schar": (8, True),
    "uchar": (8, False),
    "short": (16, True),
    "ushort": (16, False),
    "int": (32, True),
    "uint": (32, False),
}


def wrap(kind: str, v: int) -> int:
    bits, signed = KIND[kind]
    if kind == "bool":
        return int(v != 0)
    m = 1 << bits
    r = v % m
    return r - m if signed and r >= m // 2 else r


def coerce_truth(line: str) -> Fraction:
    t = line.split()
    if t[1] == "CI":
        return Fraction(wrap(t[2], int(t[3])))
    d = float(f"{t[3]}e{t[4]}")
    if t[2] == "float":
        d = struct.unpack("f", struct.pack("f", d))[0]
    return Fraction(d)


def norm_coerce(res: list[Any], live: bool) -> tuple[str, Fraction | None]:
    if res[0] == "int":
        return ("int", Fraction(int(res[1])))
    if res[0] == "real":
        return ("real", Fraction(res[1]) if live else Fraction(int(res[1]), int(res[2])))
    return (res[0], None)


def value_of(n: tuple[str, Fraction | None], truth: Fraction) -> Fraction:
    return truth if n[1] is None else n[1]


def part_d(pd: dict[str, Any], md: dict[str, Any]) -> dict[str, Any]:
    fails: list[str] = []
    res: dict[str, Any] = {}

    def compare(
        name: str, keys: list[str], live_n: list[Any], up_n: list[Any], ver_n: list[Any], defect: list[bool]
    ) -> None:
        if len(live_n) != len(up_n):
            fails.append(f"{name}: case count differs")
            return
        up_mis = [k for k, a, b in zip(keys, live_n, up_n, strict=True) if a != b]
        differ = [a != v for a, v in zip(live_n, ver_n, strict=True)]
        mism = [k for k, dd, df in zip(keys, defect, differ, strict=True) if dd != df]
        if up_mis:
            fails.append(f"{name}: live disagrees with the _upstream model on {up_mis[:5]}")
        if mism:
            fails.append(f"{name}: verified differs from live outside the defect set on {mism[:5]}")
        res[name] = {
            "cases": len(keys),
            "live_equals_upstream_model": len(keys) - len(up_mis),
            "defect_cases": sum(defect),
            "verified_differs_exactly_on_defects": not mism,
            "defect_examples": [k for k, dd in zip(keys, defect, strict=True) if dd][:6],
        }

    # connectives
    live_c = {(r[0], r[1], r[2]): r[3] for r in pd["connectives"]}
    mod_c = {(r[0], r[1], r[2]): (r[3], r[4]) for r in md["connectives"]}
    keys_c = sorted(live_c)
    if set(keys_c) != set(mod_c):
        fails.append("connectives: case sets differ")
    else:
        ver_wrong = [k for k in keys_c if not correct(mod_c[k][0], *k)]
        if ver_wrong:
            fails.append(f"connectives: verified model wrong on {ver_wrong[:5]}")
        defect = [not correct(live_c[k], *k) for k in keys_c]
        if any(d and k[0] != "xor" for k, d in zip(keys_c, defect, strict=True)):
            fails.append("connectives: live defect outside pxor")
        compare(
            "connectives",
            ["/".join(k) for k in keys_c],
            [live_c[k] for k in keys_c],
            [mod_c[k][1] for k in keys_c],
            [mod_c[k][0] for k in keys_c],
            defect,
        )
    # constant folding
    lf, mf = pd["fold"], md["fold"]
    keys_f = [r[0] for r in lf]
    if keys_f != [r[0] for r in mf]:
        fails.append("fold: case lists differ")
    else:
        truth_f = [fold_truth_of(k) for k in keys_f]
        live_f = [norm_fold(r[1]) for r in lf]
        ver_f = [r[2] for r in mf]
        ver_wrong_f = [k for k, t, v in zip(keys_f, truth_f, ver_f, strict=True) if t != v]
        if ver_wrong_f:
            fails.append(f"fold: verified model wrong on {ver_wrong_f[:5]}")
        defect_f = [lv == "crash" or (lv is not None and lv != t) for lv, t in zip(live_f, truth_f, strict=True)]
        compare("fold", keys_f, live_f, [r[1] for r in mf], ver_f, defect_f)
        res["fold"]["crash_cases"] = sum(1 for v in live_f if v == "crash")
        res["fold"]["wrong_value_cases"] = sum(
            1 for v, t in zip(live_f, truth_f, strict=True) if v not in (None, "crash") and v != t
        )
    # numeric_coerce
    lc, mc = pd["coerce"], md["coerce"]
    keys_n = [r[0] for r in lc]
    if keys_n != [r[0] for r in mc]:
        fails.append("coerce: case lists differ")
    else:
        truth_n = [coerce_truth(k) for k in keys_n]
        live_n = [norm_coerce(r[1], True) for r in lc]
        up_n = [norm_coerce(r[1], False) for r in mc]
        ver_n = [norm_coerce(r[2], False) for r in mc]
        ver_wrong_n = [k for k, n, t in zip(keys_n, ver_n, truth_n, strict=True) if value_of(n, t) != t]
        if ver_wrong_n:
            fails.append(f"coerce: verified model changes the value of {ver_wrong_n[:5]}")
        defect_n = [value_of(n, t) != t for n, t in zip(live_n, truth_n, strict=True)]
        compare("coerce", keys_n, live_n, up_n, ver_n, defect_n)
        res["coerce"]["bool_cast_defects"] = sum(1 for k, d in zip(keys_n, defect_n, strict=True) if d and " CI " in k)
        res["coerce"]["inexact_literal_defects"] = sum(
            1 for k, d in zip(keys_n, defect_n, strict=True) if d and " CF " in k
        )
    # is_same_behavior
    ls, ms = pd["same_behavior"], md["same_behavior"]
    keys_s = [r[0] for r in ls]
    if keys_s != [r[0] for r in ms]:
        fails.append("same_behavior: case lists differ")
    else:
        truth_s = [k.split()[2:6] == k.split()[7:11] for k in keys_s]
        if any(r[2] != t for r, t in zip(ms, truth_s, strict=True)):
            fails.append("same_behavior: verified model wrong")
        defect_s = [r[1] != t for r, t in zip(ls, truth_s, strict=True)]
        compare("same_behavior", keys_s, [r[1] for r in ls], [r[1] for r in ms], [r[2] for r in ms], defect_s)

    reproduced = {
        "bug_pxor_true": res.get("connectives", {}).get("defect_cases", 0),
        "bug_constfold_div_mod_euclid": res.get("fold", {}).get("defect_cases", 0),
        "bug_numeric_coerce_bool_cast": res.get("coerce", {}).get("bool_cast_defects", 0),
        "bug_numeric_coerce_inexact_literal": res.get("coerce", {}).get("inexact_literal_defects", 0),
        "bug_same_behavior_allocation": res.get("same_behavior", {}).get("defect_cases", 0),
    }
    if res.get("fold", {}).get("crash_cases", 0) == 0 or res.get("fold", {}).get("wrong_value_cases", 0) == 0:
        fails.append("fold: Division_by_zero crash and Euclidean values not both reproduced")
    for d, n in reproduced.items():
        if n == 0:
            fails.append(f"{d} not reproduced in process")
    return {"passed": not fails, **res, "defects_reproduced_in_process": reproduced, "failures": fails}


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------


def run(a: argparse.Namespace) -> None:
    oracle_lines = len(Path(a.oracle).read_text(encoding="utf-8").splitlines())
    part_b = load(a.partb)
    part_c = load(a.partc)
    pd = load(a.probe_d)
    pe = load(a.probe_e)
    mli_ops = sorted(set(re.findall(r"^val\s+(api_\w+)\s*:", Path(a.mli).read_text(encoding="utf-8"), re.M)))
    called = set(pe["ops_called"])
    covered = sorted(called & set(mli_ops))
    uncovered = sorted(set(mli_ops) - called)

    d = part_d(pd, pe["model_d"])
    b_ok = all(x["reproduced_live"] and x["controls_ok"] and x["exec_ok"] for x in part_b)
    e_ok = (
        not pe["failures"]
        and pe["mutants_caught"] == pe["mutants_total"] >= 7
        and pe["oracle_disagreements"] == 0
        and pe["oracle_lines"] == oracle_lines
        and not uncovered
    )
    parts = {
        "A": {
            "passed": True,
            "description": "C99 oracle (c99_acsl_oracle.c) gcc/clang x -O0/-O2 byte-identical, gcc ASan+UBSan clean",
            "oracle_lines": oracle_lines,
            "oracle_kinds": pe["oracle_kinds"],
        },
        "B": {
            "passed": b_ok,
            "description": "live Frama-C reproducers and controls (diff/live/manifest.json), C99 exec witnesses",
            "defects": len(part_b),
        },
        "C": {
            "passed": part_c["ok"],
            "description": "seeded ACSL assertions: gcc ASan+UBSan ground truth vs extracted model vs live frama-c -wp/-print",
            **part_c["summary"],
            "disagreements": part_c["disagreements"],
        },
        "D": {
            "description": "in-process probe of the live kernel (Logic_const connectives, constFoldTermToInt, "
            "numeric_coerce, is_same_behavior) vs the model's _upstream and verified operations",
            **d,
        },
        "E": {
            "passed": e_ok,
            "description": "extracted Acsl_typing_core_rocq harness: oracle replay, witnesses, sweeps, mutants, coverage",
            "oracle_lines": pe["oracle_lines"],
            "oracle_disagreements": pe["oracle_disagreements"],
            "witnesses": pe["witnesses"],
            "sweep_checks": pe["sweep_checks"],
            "sweeps": pe["sweeps"],
            "mutants": pe["mutants"],
            "mutants_caught": pe["mutants_caught"],
            "mutants_total": pe["mutants_total"],
            "exported_ops_covered": len(covered),
            "exported_ops_total": len(mli_ops),
            "uncovered_ops": uncovered,
            "failures": pe["failures"],
        },
    }
    live_defects = []
    for x in part_b:
        live_defects.append(
            {
                "id": x["id"],
                "github_issue": x["github_issue"],
                "reproducers": sorted({r["cwd"] + ": " + r["cmd"] for r in x["reproducers"]}),
                "controls": sorted({r["cwd"] + ": " + r["cmd"] for r in x["controls"]}),
                "exec_witnesses": [e["file"] for e in x["exec_witnesses"]],
                "reproduced_live": x["reproduced_live"],
                "controls_ok": x["controls_ok"],
                "exec_ok": x["exec_ok"],
                "model_witness_ok": bool(pe["witnesses"].get(x["id"], False)),
                "reproduced_in_process": d["defects_reproduced_in_process"].get(x["id"]),
                "seeded_disagreements": part_c["summary"]["explained_disagreements"].get(x["id"]),
            }
        )
    passed = sum(1 for p in parts.values() if p["passed"])
    extracted_sha256 = {
        "acsl_typing_core_rocq.ml": hashlib.sha256(Path(a.ml).read_bytes()).hexdigest(),
        "acsl_typing_core_rocq.mli": hashlib.sha256(Path(a.mli).read_bytes()).hexdigest(),
    }
    report = {
        "tool": "frama-c kernel ACSL typer (Logic_typing, Logic_utils, Logic_const) with -wp, -eva, -print",
        "framac_version": "35.0~~dev (Bromine)",
        "framac_source_commit": "438c6df4c2, VERSION 35~dev",
        "image": a.image,
        "network": "none",
        "seed": a.seed,
        "extracted_sha256": extracted_sha256,
        "status": "passed" if passed == 5 else "failed",
        "parts_passed": passed,
        "parts": parts,
        "live_defects": live_defects,
        "exported_ops_covered": len(covered),
        "exported_ops_total": len(mli_ops),
        "summary": {
            "live_defects": len(live_defects),
            "live_defects_reproduced": sum(1 for x in live_defects if x["reproduced_live"]),
            "github_issues": sorted(x["github_issue"] for x in live_defects),
            "oracle_lines": oracle_lines,
            "seeded_programs": part_c["summary"]["programs"],
            "seeded_unexplained_soundness_disagreements": part_c["summary"]["unexplained_soundness_disagreements"],
            "extracted_checks": pe["sweep_checks"],
            "mutants_caught": pe["mutants_caught"],
            "mutants_total": pe["mutants_total"],
        },
    }
    Path(a.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    for name, p in parts.items():
        print(f"[diff] part {name}: {'passed' if p['passed'] else 'FAILED'}")
    for f in d["failures"]:
        print(f"[diff-D] FAIL {f}")
    print(f"[diff] parts passed: {passed}/5")
    sys.exit(0 if passed == 5 else 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("partb")
    b.add_argument("live")
    b.add_argument("out")
    c = sub.add_parser("partc")
    for n in ("corpus", "wp", "prt", "san", "model", "out"):
        c.add_argument(n)
    r = sub.add_parser("run")
    for n in ("--oracle", "--partb", "--partc", "--probe-d", "--probe-e", "--ml", "--mli", "--image", "--out"):
        r.add_argument(n, required=True)
    r.add_argument("--seed", type=int, default=42)
    a = ap.parse_args()
    if a.cmd == "partb":
        partb(Path(a.live), Path(a.out))
    elif a.cmd == "partc":
        partc(Path(a.corpus), Path(a.wp), Path(a.prt), Path(a.san), Path(a.model), Path(a.out))
    else:
        run(a)


if __name__ == "__main__":
    main()
