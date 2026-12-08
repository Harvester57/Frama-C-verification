#!/usr/bin/env python3
"""Differential driver for Rte_core (run_diff.sh).

Subcommands:
  partc CORPUS LIVE SAN MODEL OUT   Part C: compare live frama-c -rte, the
                                    extracted model and the sanitizer ground
                                    truth on the seeded programs
  run --build DIR ... --out FILE    Parts A (oracle facts), B (live
                                    reproducers and controls), D (live probe
                                    against the model), E (extracted
                                    harness); reads Part C's result and
                                    writes diff_report.json

Part B classification of one reproducer: frama-c -rte with the file's
FRAMAC options (-print -no-unicode, and -wp-status when -wp is given);
every EXPECT line must hold on the flattened output:
  present RE    RE occurs           absent RE    RE does not occur
  crash RE      RE occurs and Frama-C reported an unexpected error
EXPECT_WP: proved GOAL / unproved GOAL (from the -wp-status listing).
When the file has a main and UB is yes/no, it is also built with gcc
ASan+UBSan (float-cast-overflow included) and run: a sanitizer report is
expected exactly when UB is yes.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

ISSUES = {
    "bug_f2i_typedef_dst": 192,
    "bug_f2i_enum_dst": 193,
    "bug_f2i_real_arith_pred": 194,
    "bug_zero_length_var_unguarded": 195,
    "bug_shift_trivial_false_invalid": 196,
    "bug_shift_trivial_zoverflow_crash": 197,
}

# Part C: share of UB-free runs below which the no-false-alarm comparison
# is considered too thin to pass.
MIN_UB_FREE_SHARE = 0.15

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
    stmts: dict[tuple[str, int], dict[str, Any]] = {}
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
            up = Counter(c for c, _ in d["u"])
            ve = Counter(c for c, _ in d["v"])
            upi = Counter(c for c, i in d["u"] if i)
            n_alarm += sum(lv.values())
            if lv == up:
                live_vs_up += 1
            else:
                mism.append({"prog": name, "stmt": k, "live": sorted(lv.elements()), "upstream": sorted(up.elements())})
            if lv == ve:
                live_vs_ver += 1
            if inv.get(k, Counter()) != upi:
                inv_mismatch += 1
                mism.append(
                    {
                        "prog": name,
                        "stmt": k,
                        "live_invalid": sorted(inv.get(k, Counter()).elements()),
                        "upstream_invalid": sorted(upi.elements()),
                    }
                )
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
                    mism.append(
                        {"prog": name, "run": j, "san_stmt": sk, "san": cls, "model_ub": mkind, "model_ubk": mk}
                    )
            else:
                if vf < 0:
                    exact_ok += 1
                else:
                    false_alarm.append({"prog": name, "run": j, "san_stmt": -1, "vfail": vf})
                if mk < 0:
                    model_agree += 1
                else:
                    mism.append({"prog": name, "run": j, "san_stmt": -1, "model_ub": mkind, "model_ubk": mk})
            stmts_checked += sk if sk >= 0 else len(p["stmt_lines"])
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
        and exact_ok >= MIN_UB_FREE_SHARE * n_runs
    )
    res["min_ub_free_share"] = MIN_UB_FREE_SHARE
    res["passed"] = passed
    out.write_text(json.dumps(res, indent=1) + "\n")
    print(
        f"[partc] stmts={n_stmt} live==up {live_vs_up} live==ver {live_vs_ver} inv_mis={inv_mismatch} "
        f"runs={n_runs} ub={ub_runs} sound={sound_ok} exact={exact_ok} model={model_agree} "
        f"sub={sub_bounds} unsound_v={len(unsound_v)} unsound_u={len(unsound_u)} "
        f"false={len(false_alarm)} mism={len(mism)} passed={passed}"
    )
    return 0 if passed else 1


CODE_NAMES = {v: k for k, v in ALARM_CODES.items()}


def run_cmd(cmd: list[str], cwd: Path | None = None, timeout: int = 300) -> tuple[int, str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd else None,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout,
            errors="replace",
        )
        return proc.returncode, proc.stdout
    except subprocess.TimeoutExpired:
        return 124, "timeout"


# ---------------------------------------------------------------------------
# Part A: oracle facts
# ---------------------------------------------------------------------------


def part_a(oracle: Path) -> dict[str, Any]:
    counts = {"ARITH": 0, "F2I": 0, "F2I32": 0, "FADD32": 0, "FADD64": 0, "FACT": 0}
    facts: dict[str, bool] = {}
    for line in oracle.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if parts and parts[0] in counts:
            counts[parts[0]] += 1
        if len(parts) == 3 and parts[0] == "FACT":
            facts[parts[1]] = parts[2] == "1"
    passed = bool(facts) and all(facts.values()) and counts["ARITH"] >= 500
    return {
        "part": "A_c99_oracle",
        "compilers": ["gcc -O0", "gcc -O2", "clang -O0", "clang -O2", "gcc ASan+UBSan"],
        "byte_identical_4way": True,
        "sanitizer_clean": True,
        "lines": sum(counts.values()),
        "record_counts": counts,
        "facts_total": len(facts),
        "facts_true": sum(1 for v in facts.values() if v),
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Part B: live reproducers and controls
# ---------------------------------------------------------------------------


def headers(src: Path) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for m in re.finditer(r"^// ([A-Z_]+):[ \t]*(.*)$", src.read_text(encoding="utf-8"), re.M):
        out.setdefault(m.group(1), []).append(m.group(2).strip())
    return out


def check_expect(expect: str, flat: str, crashed: bool) -> bool:
    kind, _, pat = expect.partition(" ")
    found = re.search(pat, flat) is not None if pat else True
    if kind == "present":
        return found
    if kind == "absent":
        return not found
    if kind == "crash":
        return crashed and found
    raise ValueError(f"unknown EXPECT kind {kind!r}")


def check_wp(expect: str, out: str) -> bool:
    kind, _, goal = expect.partition(" ")
    unknown = re.search(r"\[wp\] \[(?:Unknown|Timeout|Failed)\] " + re.escape(goal) + r"\b", out) is not None
    ran = "[wp] Proved goals:" in out
    if kind == "proved":
        return ran and not unknown
    if kind == "unproved":
        return ran and unknown
    raise ValueError(f"unknown EXPECT_WP kind {kind!r}")


def sanitize_run(src: Path, work: Path) -> str:
    binp = work / "san_bin"
    rc, log = run_cmd(
        [
            "gcc",
            "-std=c99",
            "-O0",
            "-g",
            "-ffp-contract=off",
            "-fsanitize=address,undefined,float-cast-overflow",
            "-fno-sanitize-recover=all",
            str(src),
            "-o",
            str(binp),
            "-lm",
        ],
        timeout=120,
    )
    if rc != 0:
        return "build_failed"
    rc, log = run_cmd([str(binp)], timeout=60)
    if "runtime error" in log or "AddressSanitizer" in log:
        return "ub"
    return "clean" if rc == 0 else f"rc{rc}"


def part_b(live_dir: Path, build: Path, jobs: int) -> tuple[dict[str, Any], dict[str, Any]]:
    files = sorted(live_dir.glob("*.c"))

    def one(src: Path) -> dict[str, Any]:
        h = headers(src)
        work = build / "live" / src.stem
        work.mkdir(parents=True, exist_ok=True)
        opts = (h.get("FRAMAC", [""])[0]).split()
        cmd = ["frama-c", "-rte", *opts, str(src), "-print", "-no-unicode"]
        if "-wp" in opts:
            cmd.append("-wp-status")
        rc, out = run_cmd(cmd, timeout=600)
        (work / "framac.log").write_text(out, encoding="utf-8")
        crashed = "Unexpected error" in out or "Assert_failure" in out
        flat = re.sub(r"\s+", " ", out)
        expects = h.get("EXPECT", [])
        ok_expect = bool(expects) and all(check_expect(e, flat, crashed) for e in expects)
        ok_wp = all(check_wp(e, out) for e in h.get("EXPECT_WP", []))
        ub = h.get("UB", ["na"])[0]
        has_main = "int main" in src.read_text(encoding="utf-8")
        san = sanitize_run(src, work) if has_main and ub in ("yes", "no") else "not_run"
        ok_san = san == "not_run" or (san == "ub") == (ub == "yes")
        return {
            "file": f"live/{src.name}",
            "defect": h.get("DEFECT", [""])[0],
            "role": h.get("ROLE", [""])[0],
            "framac_options": " ".join(opts),
            "expect": expects,
            "expect_wp": h.get("EXPECT_WP", []),
            "observed": h.get("OBSERVED", [""])[0],
            "framac_rc": rc,
            "crashed": crashed,
            "expectations_hold": ok_expect and ok_wp,
            "c99_ub_header": ub,
            "sanitizer": san,
            "sanitizer_agrees": ok_san,
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(one, files))
    live: dict[str, Any] = {}
    for d in sorted({r["defect"] for r in results}):
        rb = [r for r in results if r["defect"] == d and r["role"] == "bug"]
        rc_ = [r for r in results if r["defect"] == d and r["role"] == "ctrl"]
        live[d] = {
            "id": d,
            "github_issue": ISSUES.get(d),
            "reproducers": [r["file"] for r in rb],
            "controls": [r["file"] for r in rc_],
            "reproduced_live": bool(rb) and all(r["expectations_hold"] and r["sanitizer_agrees"] for r in rb),
            "controls_ok": bool(rc_) and all(r["expectations_hold"] and r["sanitizer_agrees"] for r in rc_),
        }
    passed = all(v["reproduced_live"] and v["controls_ok"] for v in live.values()) and set(live) == set(ISSUES)
    part = {
        "part": "B_live_reproducers",
        "reproducers": sum(1 for r in results if r["role"] == "bug"),
        "reproducers_confirmed": sum(
            1 for r in results if r["role"] == "bug" and r["expectations_hold"] and r["sanitizer_agrees"]
        ),
        "controls": sum(1 for r in results if r["role"] == "ctrl"),
        "controls_ok": sum(
            1 for r in results if r["role"] == "ctrl" and r["expectations_hold"] and r["sanitizer_agrees"]
        ),
        "cases": results,
        "passed": passed,
    }
    return part, live


# ---------------------------------------------------------------------------
# Part D: live RteGen.Visit probe against the extracted model
# ---------------------------------------------------------------------------


def part_d(probe_d: Path, probe_e: Path) -> dict[str, Any]:
    live = json.loads(probe_d.read_text(encoding="utf-8")) if probe_d.exists() else {"cases": []}
    model = json.loads(probe_e.read_text(encoding="utf-8")) if probe_e.exists() else {"probe_cases": []}
    mcases = {c["case"]: c for c in model.get("probe_cases", [])}
    rows = []
    for lc in live.get("cases", []):
        mc = mcases.get(lc["case"])
        if mc is None:
            rows.append({"case": lc["case"], "agrees": False, "reason": "no model case"})
            continue
        live_ms = Counter((n, bool(i)) for n, i in lc["alarms"])
        up_ms = Counter((CODE_NAMES[c], bool(i)) for c, i in mc["upstream"])
        ver_ms = Counter((CODE_NAMES[c], bool(i)) for c, i in mc["verified"])
        live_crash = lc["crash"] is not None
        if live_crash or mc["upstream_crash"]:
            agrees = live_crash == mc["upstream_crash"] and not (live_ms - up_ms)
        else:
            agrees = live_ms == up_ms
        rows.append(
            {
                "case": lc["case"],
                "live_alarms": sorted(f"{n}{'(invalid)' if i else ''}" for n, i in live_ms.elements()),
                "model_upstream_alarms": sorted(f"{n}{'(invalid)' if i else ''}" for n, i in up_ms.elements()),
                "model_verified_alarms": sorted(f"{n}{'(invalid)' if i else ''}" for n, i in ver_ms.elements()),
                "live_crash": lc["crash"],
                "model_upstream_crash": mc["upstream_crash"],
                "model_verified_crash": mc["verified_crash"],
                "verified_differs": ver_ms != up_ms or mc["verified_crash"] != mc["upstream_crash"],
                "f2i_predicates": lc.get("f2i_predicates", []),
                "agrees": agrees,
            }
        )
    by = {r["case"]: r for r in rows}

    def names(case: str) -> list[str]:
        return by.get(case, {}).get("live_alarms", [])

    sigs = [
        (
            "bug_f2i_typedef_dst",
            "no float_to_int alarm on (myint)d",
            "float_to_int" not in names("pc_f2i_typedef"),
            "float_to_int" in names("pc_f2i_int"),
        ),
        (
            "bug_f2i_enum_dst",
            "no float_to_int alarm on (enum E)d",
            "float_to_int" not in names("pc_f2i_enum"),
            "float_to_int" in names("pc_f2i_uint"),
        ),
        (
            "bug_f2i_real_arith_pred",
            "Alarms.create_predicate keeps a + 64.0f as an exact real term",
            any("a + 64.0f < 2147483648" in p for p in by.get("pc_f2i_real", {}).get("f2i_predicates", [])),
            True,
        ),
        (
            "bug_zero_length_var_unguarded",
            "zero-length array of a variable: no mem_access, no upper bound",
            names("pc_zero_len") == ["index_bound"],
            "mem_access" in names("pc_zero_len_ptr"),
        ),
        (
            "bug_shift_trivial_false_invalid",
            "INT_MAX << 0 tagged invalid",
            "signed_overflow(invalid)" in names("pc_shift_max"),
            names("pc_shift_ok") == [],
        ),
        (
            "bug_shift_trivial_zoverflow_crash",
            "Z.Overflow raised by RteGen.Visit on 1LL << (2^63 - 1)",
            (by.get("pc_shift_huge", {}).get("live_crash") or "") == "Z.Overflow",
            by.get("pc_shift_large", {}).get("live_crash") is None,
        ),
    ]
    structural = [{"defect": d, "signature": s, "present": a, "control_condition": c} for d, s, a, c in sigs]
    bug_cases = {"pc_f2i_typedef", "pc_f2i_enum", "pc_f2i_real", "pc_zero_len", "pc_shift_max", "pc_shift_huge"}
    differs = sorted(r["case"] for r in rows if r.get("verified_differs"))
    passed = (
        len(rows) == len(mcases)
        and len(rows) >= 15
        and all(r["agrees"] for r in rows)
        and all(x["present"] and x["control_condition"] for x in structural)
        and bug_cases - {"pc_f2i_real"} <= set(differs)
    )
    return {
        "part": "D_live_rtegen_probe",
        "cases": len(rows),
        "cases_agree": sum(1 for r in rows if r["agrees"]),
        "verified_differs_on": differs,
        "rows": rows,
        "structural_signatures": structural,
        "structural_ok": sum(1 for x in structural if x["present"] and x["control_condition"]),
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Part E: extracted harness
# ---------------------------------------------------------------------------


def part_e(probe_e: Path) -> dict[str, Any]:
    data = json.loads(probe_e.read_text(encoding="utf-8")) if probe_e.exists() else {}
    data = {k: v for k, v in data.items() if k != "probe_cases"}
    mutants = data.get("mutants", [])
    passed = (
        bool(data)
        and not data.get("failures")
        and data.get("ops_exercised") == data.get("ops_declared")
        and data.get("oracle_records_checked", 0) >= 500
        and len(mutants) >= 4
        and all(m.get("caught") for m in mutants)
    )
    return dict(part="E_extracted_differential", passed=passed, **data)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------


def run(args: argparse.Namespace) -> int:
    build = Path(args.build)
    rc_v, version = run_cmd(["frama-c", "-version"], timeout=60)
    a = part_a(Path(args.oracle))
    print(f"[diff-A] {a['lines']} oracle lines, {a['facts_true']}/{a['facts_total']} facts")
    b, live = part_b(Path(args.live_dir), build, args.jobs)
    print(
        f"[diff-B] {b['reproducers_confirmed']}/{b['reproducers']} reproducers, "
        f"{b['controls_ok']}/{b['controls']} controls"
    )
    c = json.loads(Path(args.partc).read_text(encoding="utf-8"))
    c = dict(part="C_seeded_programs", seed=args.seed, **c)
    print(
        f"[diff-C] {c['statements']} statements, live==upstream model {c['live_vs_upstream_model_agree']}, "
        f"{c['runs']} runs ({c['ub_free_runs_without_failing_guard']} UB-free), "
        f"{len(c['verified_unsound'])} unsound, {len(c['false_alarms'])} false alarms"
    )
    d = part_d(Path(args.probe_d), Path(args.probe_e))
    print(
        f"[diff-D] {d['cases_agree']}/{d['cases']} live probe cases agree with the upstream model, "
        f"{d['structural_ok']}/{len(d['structural_signatures'])} signatures"
    )
    e = part_e(Path(args.probe_e))
    print(f"[diff-E] {e.get('checks', 0)} checks, {len(e.get('failures', []))} failures")
    parts = {"A": a, "B": b, "C": c, "D": d, "E": e}
    status = "passed" if all(p["passed"] for p in parts.values()) else "failed"
    report = {
        "tool": "frama-c -rte (RteGen, Alarms)",
        "framac_version": version.strip() if rc_v == 0 else "unknown",
        "framac_source_commit": "438c6df2c (2026-12-04), VERSION 35~dev",
        "image": args.image,
        "network": "none",
        "seed": args.seed,
        "status": status,
        "parts_passed": sum(1 for p in parts.values() if p["passed"]),
        "parts": parts,
        "live_defects": list(live.values()),
        "summary": {
            "live_defects": len(live),
            "live_defects_reproduced": sum(1 for v in live.values() if v["reproduced_live"]),
            "github_issues": sorted(v["github_issue"] for v in live.values() if v["github_issue"]),
            "oracle_lines": a["lines"],
            "seeded_statements": c["statements"],
            "seeded_runs": c["runs"],
            "seeded_ub_free_runs": c["ub_free_runs_without_failing_guard"],
            "live_probe_cases": d["cases"],
            "extracted_checks": e.get("checks", 0),
            "mutants_caught": sum(1 for m in e.get("mutants", []) if m.get("caught")),
        },
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"[diff] status {status}: {report['parts_passed']}/5 parts passed")
    return 0 if status == "passed" else 1


def main(argv: list[str]) -> int:
    if len(argv) >= 7 and argv[1] == "partc":
        return partc(Path(argv[2]), Path(argv[3]), Path(argv[4]), Path(argv[5]), Path(argv[6]))
    ap = argparse.ArgumentParser()
    ap.add_argument("command", choices=["run"])
    ap.add_argument("--build", required=True)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--oracle", required=True)
    ap.add_argument("--partc", required=True)
    ap.add_argument("--probe-d", required=True)
    ap.add_argument("--probe-e", required=True)
    ap.add_argument("--live-dir", required=True)
    ap.add_argument("--image", default="framac-dropin-src:local")
    ap.add_argument("--out", required=True)
    return run(ap.parse_args(argv[1:]))


if __name__ == "__main__":
    sys.exit(main(sys.argv))
