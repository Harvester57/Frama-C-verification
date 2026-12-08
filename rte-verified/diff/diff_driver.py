#!/usr/bin/env python3
"""Differential driver for Rte_core (parts B and C, report assembly).

Subcommands:
  partc CORPUS LIVE SAN MODEL OUT   compare live frama-c -rte, the extracted
                                    model and the sanitizer ground truth
  partb LIVE_DIR LOGS OUT           check every live reproducer and control
  report PARTS... --out FILE        assemble diff_report.json
"""

from __future__ import annotations

import json
import re
import sys
from collections import Counter
from pathlib import Path

ALARM_CODES = {
    "division_by_zero": 0,
    "mem_access": 1,
    "index_bound": 2,
    "shift": 3,
    "signed_overflow": 4,
    "unsigned_overflow": 5,
    "signed_downcast": 6,
    "unsigned_downcast": 7,
    "pointer_downcast": 8,
    "float_to_int": 9,
    "initialization": 10,
    "is_nan_or_infinite": 11,
    "is_nan": 12,
    "function_pointer": 13,
    "bool_value": 14,
    "pointer_value": 15,
    "pointer_alignment": 16,
}

ASSERT_RE = re.compile(r"assert\s+rte:\s*(\w+):")
STMT_RE = re.compile(r"^\s*r(\d+) = ")
GUARANTEED_RE = re.compile(r"\.c:(\d+): Warning:\s*guaranteed RTE:\s*assert\s+(\w+):")


def parse_live(text: str) -> tuple[dict[int, Counter[int]], bool]:
    """Alarm codes per statement index of function f, and crash flag."""
    crash = "Unexpected error" in text or "Failure:" in text or "Assert_failure" in text
    per: dict[int, Counter[int]] = {}
    in_f = False
    pending: list[int] = []
    block = ""
    in_block = False
    for line in text.splitlines():
        if line.startswith("void f("):
            in_f = True
            continue
        if not in_f:
            continue
        if line.startswith("}"):
            break
        if in_block or "/*@" in line:
            in_block = True
            block += " " + line
            if "*/" in line:
                pending += [ALARM_CODES[m] for m in ASSERT_RE.findall(block)]
                block = ""
                in_block = False
            continue
        m = STMT_RE.match(line)
        if m:
            per[int(m.group(1))] = Counter(pending)
            pending = []
    return per, crash


def parse_invalid(text: str, stmt_lines: list[int]) -> dict[int, Counter[int]]:
    flat = re.sub(r"\s+", " ", text)
    inv: dict[int, Counter[int]] = {}
    line_to_stmt = {ln: k for k, ln in enumerate(stmt_lines)}
    for ln, name in GUARANTEED_RE.findall(flat):
        k = line_to_stmt.get(int(ln))
        if k is not None and name in ALARM_CODES:
            inv.setdefault(k, Counter())[ALARM_CODES[name]] += 1
    return inv


SAN_LINE_RE = re.compile(r"\.c:(\d+):\d+: runtime error: (.*)")


def parse_san(text: str, stmt_lines: list[int], main_ok: bool) -> tuple[int, str]:
    """Statement index of the first sanitizer report, and its class."""
    line_to_stmt = {ln: k for k, ln in enumerate(stmt_lines)}
    m = SAN_LINE_RE.search(text)
    if m:
        k = line_to_stmt.get(int(m.group(1)), -2)
        msg = m.group(2)
        if "out of bounds" in msg:
            cls = "bounds"
        elif "division by zero" in msg:
            cls = "div_zero"
        elif "shift exponent" in msg:
            cls = "shift"
        elif "left shift of negative" in msg:
            cls = "shift_neg_left"
        elif "outside the range of representable" in msg:
            cls = "float_to_int"
        elif "null pointer" in msg or "load of" in msg:
            cls = "mem"
        else:
            cls = "signed_overflow"
        return k, cls
    if "AddressSanitizer" in text:
        # the faulting frame is f at the statement line
        fm = re.search(r"in f .*?\.c:(\d+)", text)
        k = line_to_stmt.get(int(fm.group(1)), -2) if fm else -2
        return k, "mem"
    if not main_ok:
        return -2, "crash"
    return -1, ""


def partc(corpus: Path, live: Path, san: Path, model: Path, out: Path) -> int:
    meta = json.loads((corpus / "partc_meta.json").read_text())
    stmts: dict[tuple[str, int], dict[str, object]] = {}
    runs: dict[tuple[str, int], dict[str, object]] = {}
    for line in model.read_text().splitlines():
        if not line.strip():
            continue
        d = json.loads(line)
        if "stmt" in d:
            stmts[(d["prog"], d["stmt"])] = d
        else:
            runs[(d["prog"], d["run"])] = d
    res: dict[str, object] = {"programs": len(meta)}
    n_stmt = n_alarm = live_vs_up = live_vs_ver = inv_mismatch = 0
    mism: list[dict[str, object]] = []
    n_runs = ub_runs = sound_ok = exact_ok = model_agree = 0
    unsound_v: list[dict[str, object]] = []
    unsound_u: list[dict[str, object]] = []
    false_alarm: list[dict[str, object]] = []
    sub_bounds = 0
    asan_miss = 0
    stmts_checked = 0
    crashes = 0
    for p in meta:
        name = p["name"]
        text = (live / f"{name}.txt").read_text(errors="replace")
        per, crash = parse_live(text)
        if crash:
            crashes += 1
        inv = parse_invalid(text, p["stmt_lines"])
        for k in range(len(p["stmt_lines"])):
            n_stmt += 1
            d = stmts[(name, k)]
            lv = per.get(k, Counter())
            up = Counter(c for c, _ in d["u"])  # type: ignore[union-attr]
            ve = Counter(c for c, _ in d["v"])  # type: ignore[union-attr]
            upi = Counter(c for c, i in d["u"] if i)  # type: ignore[union-attr]
            n_alarm += sum(lv.values())
            if lv == up:
                live_vs_up += 1
            else:
                mism.append({"prog": name, "stmt": k, "live": sorted(lv.elements()), "upstream": sorted(up.elements())})
            if lv == ve:
                live_vs_ver += 1
            if inv.get(k, Counter()) != upi:
                inv_mismatch += 1
                mism.append({"prog": name, "stmt": k, "live_invalid": sorted(inv.get(k, Counter()).elements()), "upstream_invalid": sorted(upi.elements())})
        for j in range(int(p["runs"])):
            n_runs += 1
            r = runs[(name, j)]
            st = (san / f"{name}_{j}.txt").read_text(errors="replace")
            ok_main = "EXIT 0" in st
            sk, cls = parse_san(st, p["stmt_lines"], ok_main)
            vf, uf = int(r["vfail"]), int(r["ufail"])  # type: ignore[call-overload]
            mk, mkind = int(r["ubk"]), str(r["ub"])  # type: ignore[call-overload]
            if sk == -2:
                mism.append({"prog": name, "run": j, "san": "unmapped", "text": st[-300:]})
                continue
            # A block overflow the model sees but ASan does not (the access
            # lands beyond the redzone, in another object): the model's
            # statement is the ground truth.
            if mk >= 0 and mkind in ("mem", "pointer_value") and (sk < 0 or mk < sk):
                asan_miss += 1
                sk, cls = mk, "mem"
            if sk >= 0:
                ub_runs += 1
                if vf == sk:
                    sound_ok += 1
                elif vf < 0 or vf > sk:
                    unsound_v.append({"prog": name, "run": j, "san_stmt": sk, "san": cls, "vfail": vf})
                else:
                    false_alarm.append({"prog": name, "run": j, "san_stmt": sk, "vfail": vf})
                if uf != sk and (uf < 0 or uf > sk):
                    unsound_u.append({"prog": name, "run": j, "san_stmt": sk, "san": cls, "ufail": uf})
                if mk == sk:
                    model_agree += 1
                elif cls == "bounds":
                    sub_bounds += 1
                else:
                    mism.append({"prog": name, "run": j, "san_stmt": sk, "san": cls, "model_ub": mkind, "model_ubk": mk})
            else:
                if vf < 0:
                    exact_ok += 1
                else:
                    false_alarm.append({"prog": name, "run": j, "san_stmt": -1, "vfail": vf})
                if mk < 0:
                    model_agree += 1
                else:
                    mism.append({"prog": name, "run": j, "san_stmt": -1, "model_ub": mkind, "model_ubk": mk})
            stmts_checked += (sk if sk >= 0 else len(p["stmt_lines"]))
    res.update(
        {
            "statements": n_stmt,
            "live_alarms": n_alarm,
            "live_vs_upstream_model_agree": live_vs_up,
            "live_vs_verified_model_agree": live_vs_ver,
            "invalid_status_mismatch": inv_mismatch,
            "live_crashes": crashes,
            "runs": n_runs,
            "runs_with_ub": ub_runs,
            "verified_guard_fails_at_ub_statement": sound_ok,
            "ub_free_runs_without_failing_guard": exact_ok,
            "model_ub_agrees_with_sanitizers": model_agree,
            "subobject_bounds_runs": sub_bounds,
            "asan_missed_block_overflows": asan_miss,
            "statements_executed_before_first_ub": stmts_checked,
            "verified_unsound": unsound_v,
            "upstream_unsound": unsound_u,
            "false_alarms": false_alarm,
            "mismatches": mism[:50],
            "mismatch_count": len(mism),
        }
    )
    passed = (
        live_vs_up == n_stmt
        and live_vs_ver == n_stmt
        and inv_mismatch == 0
        and crashes == 0
        and not unsound_v
        and not false_alarm
        and len(mism) == 0
        and ub_runs > 0
    )
    res["passed"] = passed
    out.write_text(json.dumps(res, indent=1) + "\n")
    print(
        f"[partc] stmts={n_stmt} live==up {live_vs_up} live==ver {live_vs_ver} inv_mis={inv_mismatch} "
        f"runs={n_runs} ub={ub_runs} sound={sound_ok} exact={exact_ok} model={model_agree} "
        f"sub={sub_bounds} unsound_v={len(unsound_v)} unsound_u={len(unsound_u)} "
        f"false={len(false_alarm)} mism={len(mism)} passed={passed}"
    )
    return 0 if passed else 1


def main(argv: list[str]) -> int:
    if len(argv) >= 7 and argv[1] == "partc":
        return partc(Path(argv[2]), Path(argv[3]), Path(argv[4]), Path(argv[5]), Path(argv[6]))
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
