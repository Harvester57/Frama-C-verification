#!/usr/bin/env python3
"""Differential driver for eva-glue-verified (EvaGlue_core), parts A-E.

Runs inside framac-dropin-src:local, offline, called by run_diff.sh after the
OCaml builds and the Part D probes:

  diff_driver.py run --build B --diff-dir D --rocq-dir R --framac-src S
                     --out diff_report.json [--seed N] [--programs N]
                     [--jobs N] [--plugins P]

  A  C99 oracle (c99_eva_glue_oracle.c): gcc/clang x -O0/-O2 byte-identical on
     the defined paths; gcc ASan+UBSan flags the dereferencing UB variants and
     not the controls; silent on copy_only (the exact #198 alarm site).
  B  live reproducers and controls (live/*.c, live/*.sh), header-driven.
  C  seeded corpus (seeded_programs.py): C99 ground truth vs native Eva
     (cvalue, cvalue+equality, -eva-precision 0..4) vs the extracted model
     (partc_model) [vs the patched verified-equality drop-in, if built].
  D  live probe of upstream Eva__Alarmset vs the extracted model, the live
     -eva-precision table vs the model, kernel -warn-* defaults, structural
     source signatures.
  E  replay of every api_* of the .mli + intentional mutants.

Exit code: 0 passed, 1 failed, 2 harness failure.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime as _dt
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

ISSUES = {
    "bug_eq_free": 198,
    "bug_eq_scope": 198,
    "bug_59_free_dangling": 198,
    "bug_eq_inconsistent_bottom": 198,
    "bug_precision3": 198,
    "bug_precision_then_override": 216,
    "bug_shift_lhs_message_direction": 217,
    "bug_help_unknown_option": 218,
}
EVA_BASE = ["-eva", "-eva-no-show-progress"]
PARTC_COMMON = ["-eva-no-alloc-returns-null"]
PARTC_CONFIGS = [
    ("cv", ["-eva-domains", "cvalue"]),
    ("eq", ["-eva-domains", "cvalue,equality"]),
    ("p0", ["-eva-precision", "0"]),
    ("p1", ["-eva-precision", "1"]),
    ("p2", ["-eva-precision", "2"]),
    ("p3", ["-eva-precision", "3"]),
    ("p4", ["-eva-precision", "4"]),
]


def sh(cmd: list[str], cwd: Path | None = None, timeout: int = 600,
       env: dict[str, str] | None = None) -> tuple[int, str]:
    e = dict(os.environ)
    if env:
        e.update(env)
    try:
        p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=timeout, env=e)
        return p.returncode, p.stdout.decode("utf-8", errors="replace")
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT"


def flat(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def alarm_blocks(text: str) -> list[str]:
    """[eva:alarm] messages with their continuation lines, whitespace-flattened."""
    out: list[str] = []
    cur: str | None = None
    for line in text.splitlines():
        if line.startswith("[eva:alarm]"):
            if cur is not None:
                out.append(flat(cur))
            cur = line
        elif cur is not None and line.startswith(" "):
            cur += " " + line
        else:
            if cur is not None:
                out.append(flat(cur))
            cur = None
    if cur is not None:
        out.append(flat(cur))
    return out


# ---------------------------------------------------------------------------
# Part A
# ---------------------------------------------------------------------------
ORACLE_SCENARIOS = [
    # (scenario, path, expected ASan report kind or None, undefined?)
    ("eq_free_deref", 1, "heap-use-after-free", True),
    ("eq_scope_deref", 1, "stack-use-after-scope", True),
    ("free59_deref", 1, "heap-use-after-free", True),
    ("precision3_deref", 1, "heap-use-after-free", True),
    ("copy_only", 1, None, True),
]


def part_a(diff_dir: Path, build: Path) -> dict[str, Any]:
    src = diff_dir / "c99_eva_glue_oracle.c"
    wa = build / "partA"
    wa.mkdir(parents=True, exist_ok=True)
    strict = ["-std=c99", "-Wall", "-Wextra", "-Werror"]
    builds: dict[str, str] = {}
    gcc_warnings: list[str] = []
    harness = []
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O2"):
            extra = ["-Wno-error=dangling-pointer"] if cc == "gcc" else []
            exe = wa / f"oracle_{cc}_{opt}"
            rc, out = sh([cc, *strict, *extra, f"-{opt}", str(src), "-o", str(exe)])
            if rc != 0:
                harness.append(f"{cc} -{opt} build failed: {out[-400:]}")
                continue
            for m in re.finditer(r"c99_eva_glue_oracle\.c:(\d+):\d+: warning: (.*?)\[(-W[\w=-]+)\]", out):
                gcc_warnings.append(f"{cc} -{opt} line {m.group(1)}: {m.group(3)}")
            rc, out = sh([str(exe), "all"])
            if rc != 0:
                harness.append(f"{cc} -{opt} oracle run failed")
            builds[f"{cc} -{opt}"] = out
    outs = list(builds.values())
    identical = len(outs) == 4 and all(o == outs[0] for o in outs)
    san = wa / "oracle_gcc_san"
    rc, out = sh(["gcc", "-std=c99", "-O0", "-g", "-fsanitize=address,undefined",
                  "-fno-sanitize-recover=all", str(src), "-o", str(san)])
    if rc != 0:
        harness.append("gcc ASan+UBSan build failed")
    rc_c, out_c = sh(["clang", "-std=c99", "-O0", "-fsanitize=address,undefined", str(src),
                      "-o", str(wa / "oracle_clang_san")])
    clang_san = rc_c == 0
    clang_san_err = "" if clang_san else (
        "clang ASan/UBSan runtime not installed (libclang_rt.*.a missing)"
        if "libclang_rt" in out_c else out_c.strip().splitlines()[-1][:200])
    rows = []
    scen = [(s, p, k, ub) for (s, p, k, ub) in ORACLE_SCENARIOS]
    for s, _p, _k, _ub in ORACLE_SCENARIOS:
        scen.append((s, 0, None, False))
        scen.append(("ctrl_" + s, 0, None, False))
        scen.append(("ctrl_" + s, 1, None, False))
    ok_all = True
    for s, p, kind, ub in sorted(scen):
        rc, out = sh([str(san), s, str(p)], env={"ASAN_OPTIONS": "detect_leaks=0"})
        m = re.search(r"ERROR: AddressSanitizer: ([a-z-]+)", out)
        u = re.search(r"runtime error: (.*)", out)
        got = m.group(1) if m else ("ubsan: " + u.group(1)[:80] if u else None)
        expect_ok = (got == kind) and ((rc != 0) == (kind is not None))
        ok_all &= expect_ok
        rows.append({"scenario": s, "path": p, "c99_undefined": ub, "expected_report": kind,
                     "sanitizer_report": got, "exit_code": rc, "as_expected": expect_ok})
    ub_rows = [r for r in rows if r["c99_undefined"]]
    passed = identical and ok_all and not harness
    return {
        "part": "A_c99_oracle",
        "compilers": sorted(builds) + ["gcc -O0 ASan+UBSan"],
        "clang_sanitizers_available": clang_san,
        "clang_sanitizers_note": clang_san_err or "available",
        "byte_identical_4way": identical,
        "oracle_lines": len(outs[0].splitlines()) if outs else 0,
        "gcc_static_warnings": sorted(set(gcc_warnings)),
        "runs": rows,
        "ub_variants": len(ub_rows),
        "ub_variants_flagged_by_asan": sum(1 for r in ub_rows if r["sanitizer_report"]),
        "controls": len(rows) - len(ub_rows),
        "controls_clean": sum(1 for r in rows if not r["c99_undefined"] and r["sanitizer_report"] is None
                              and r["exit_code"] == 0),
        "note": ("The exact #198 alarm site (copying or comparing a pointer whose pointee's lifetime "
                 "has ended, copy_only path 1) is undefined by C99 6.2.4p2 (the pointer value becomes "
                 "indeterminate) and J.2, but no sanitizer detects it (ASan instruments memory accesses, "
                 "not pointer values): the ground truth for those sites is the standard text. The "
                 "dereferencing variants make the same executions observable to ASan."),
        "harness_errors": harness,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Part B
# ---------------------------------------------------------------------------
def headers(src: Path) -> dict[str, list[str]]:
    h: dict[str, list[str]] = {}
    for line in src.read_text(encoding="ascii").splitlines():
        m = re.match(r"^(?://|#)\s*([A-Z0-9_]+):\s?(.*)$", line)
        if m:
            h.setdefault(m.group(1), []).append(m.group(2).strip())
    return h


def check_expect(exp: str, out: str, rc: int) -> tuple[bool, str]:
    blocks = alarm_blocks(out)
    f = flat(out)
    kind, _, arg = exp.partition(" ")
    if kind.startswith("alarms="):
        n = len(blocks)
        return n == int(kind.split("=")[1]), f"alarms={n}"
    if kind.startswith("dangling="):
        n = sum(1 for b in blocks if "\\dangling" in b)
        return n == int(kind.split("=")[1]), f"dangling={n}"
    if kind.startswith("rc="):
        return rc == int(kind.split("=")[1]), f"rc={rc}"
    if kind == "present":
        m = re.search(arg, f)
        return m is not None, (m.group(0)[:160] if m else "absent")
    if kind == "absent":
        m = re.search(arg, f)
        return m is None, ("absent" if m is None else "present: " + m.group(0)[:160])
    raise ValueError(f"bad EXPECT {exp}")


def part_b(diff_dir: Path, build: Path, jobs: int) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    live = diff_dir / "live"
    wb = build / "partB"
    wb.mkdir(parents=True, exist_ok=True)
    files = sorted(p for p in live.iterdir() if p.suffix in (".c", ".sh"))

    def one(src: Path) -> dict[str, Any]:
        h = headers(src)
        work = wb / src.name
        shutil.copy(src, work)
        runs = {}
        for r in h.get("RUN", []):
            tag, _, args = (x.strip() for x in r.partition("|"))
            if args == "sh":
                cmd = ["bash", str(work)]
                shown = f"bash live/{src.name}"
            else:
                cmd = ["frama-c", src.name, *args.split()]
                shown = "frama-c live/" + src.name + " " + args
            rc, out = sh(cmd, cwd=wb, timeout=300)
            (wb / f"{src.stem}.{tag}.log").write_text(out, encoding="utf-8")
            runs[tag] = (shown, rc, out)
        checks = []
        for e in h.get("EXPECT", []):
            tag, _, rest = e.partition(" ")
            shown, rc, out = runs[tag]
            ok, observed = check_expect(rest, out, rc)
            checks.append({"run": tag, "expect": rest, "observed": observed, "holds": ok})
        return {
            "file": f"live/{src.name}",
            "defect": h["DEFECT"][0],
            "role": h["ROLE"][0],
            "commands": {t: v[0] for t, v in sorted(runs.items())},
            "exit_codes": {t: v[1] for t, v in sorted(runs.items())},
            "crashed": any("Fatal error" in v[2] or "Unexpected error" in v[2] for v in runs.values()),
            "checks": checks,
            "observed": h.get("OBSERVED", [""])[0],
            "expected_sound": h.get("SOUND", [""])[0],
            "c99": h.get("C99", [""])[0],
            "partA_scenario": h.get("ORACLE", [""])[0] or None,
            "expectations_hold": all(c["holds"] for c in checks) and bool(checks),
        }

    with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
        cases = list(ex.map(one, files))
    bugs = [c for c in cases if c["role"] == "bug"]
    ctrls = [c for c in cases if c["role"] == "ctrl"]
    defects = []
    for did, issue in sorted(ISSUES.items()):
        rb = [c for c in bugs if c["defect"] == did]
        rc_ = [c for c in ctrls if c["defect"] == did]
        reproduced = bool(rb) and all(c["expectations_hold"] for c in rb)
        defects.append({
            "id": did,
            "github_issue": issue,
            "reproducers": [c["file"] for c in rb],
            "controls": [c["file"] for c in rc_],
            "commands": [cmd for c in rb for cmd in c["commands"].values()],
            "control_commands": [cmd for c in rc_ for cmd in c["commands"].values()],
            "observed": "; ".join(c["observed"] for c in rb),
            "expected": "; ".join(c["expected_sound"] for c in rb),
            "native_checks": [f"{x['run']}: {x['expect']} -> {x['observed']}" for c in rb for x in c["checks"]],
            "control_checks": [f"{x['run']}: {x['expect']} -> {x['observed']}" for c in rc_ for x in c["checks"]],
            "reproduced_live": reproduced,
            "controls_ok": bool(rc_) and all(c["expectations_hold"] for c in rc_),
        })
    res = {
        "part": "B_live_reproducers",
        "reproducers": len(bugs),
        "reproducers_confirmed": sum(c["expectations_hold"] for c in bugs),
        "controls": len(ctrls),
        "controls_ok": sum(c["expectations_hold"] for c in ctrls),
        "cases": cases,
    }
    res["passed"] = (res["reproducers"] == res["reproducers_confirmed"] and res["controls"] == res["controls_ok"]
                     and all(d["reproduced_live"] and d["controls_ok"] for d in defects)
                     and not any(c["crashed"] for c in cases))
    return res, defects


# ---------------------------------------------------------------------------
# Part C
# ---------------------------------------------------------------------------
def part_c(corpus: Path, build: Path, model_jsonl: Path, jobs: int,
           plugins: Path | None, seed: int) -> dict[str, Any]:
    meta = json.loads((corpus / "partc_meta.json").read_text(encoding="ascii"))
    model = {}
    for line in model_jsonl.read_text(encoding="ascii").splitlines():
        if line.strip():
            o = json.loads(line)
            model[o["name"]] = o
    wc = build / "partC"
    wc.mkdir(parents=True, exist_ok=True)
    configs = list(PARTC_CONFIGS)
    if plugins is not None:
        configs.append(("veq", ["-load-module", f"{plugins}/dropin_common.cmxs,{plugins}/verified_equality.cmxs",
                                "-eva-domains", "cvalue,verified-equality"]))
    syntax_bad = []
    for m in meta:
        rc, out = sh(["gcc", "-std=c99", "-fsyntax-only", "-Wall", str(corpus / f"{m['name']}.c")])
        if rc != 0:
            syntax_bad.append(m["name"])

    def one(job: tuple[dict, str, list[str]]) -> tuple[str, str, dict]:
        m, tag, opts = job
        rc, out = sh(["frama-c", f"{m['name']}.c", *EVA_BASE, *PARTC_COMMON, *opts], cwd=corpus, timeout=300)
        (wc / f"{m['name']}.{tag}.log").write_text(out, encoding="utf-8")
        blocks = alarm_blocks(out)
        pat = re.compile(rf"{m['name']}\.c:{m['read_line']}:.*\\dangling\(&{m['read_var']}\)")
        rep = any(pat.search(b) for b in blocks)
        return m["name"], tag, {"rc": rc, "reported": rep, "alarms": len(blocks),
                                "crashed": rc != 0 or "Unexpected error" in out}

    jobs_l = [(m, t, o) for m in meta for (t, o) in configs]
    native: dict[str, dict[str, dict]] = {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
        for name, tag, r in ex.map(one, jobs_l):
            native.setdefault(name, {})[tag] = r
    rows = []
    for m in meta:
        mo = model[m["name"]]
        nat = native[m["name"]]
        up_rep = mo["upstream_emitted"] and mo["upstream_status"] != "True"
        ver_rep = mo["verified_emitted"] and mo["verified_status"] != "True"
        rows.append({
            "name": m["name"], "class": m["class"], "family": m["family"], "read_var": m["read_var"],
            "ub_reachable": m["ub_reachable"], "ub_on_every_path": m["ub_on_every_path"],
            "model_cv_status": mo["cv_status"], "model_in_class": mo["in_class"],
            "model_upstream_emitted": mo["upstream_emitted"], "model_upstream_reported": up_rep,
            "model_verified_reported": ver_rep,
            "native_reported": {t: nat[t]["reported"] for t, _ in configs},
            "native_alarms": {t: nat[t]["alarms"] for t, _ in configs},
        })

    def misses(key) -> list[str]:
        return [r["name"] for r in rows if r["ub_reachable"] and not key(r)]

    def false_alarms(key) -> list[str]:
        return [r["name"] for r in rows if not r["ub_reachable"] and key(r)]

    tools = {"model_verified": lambda r: r["model_verified_reported"],
             "model_upstream": lambda r: r["model_upstream_reported"]}
    for t, _ in configs:
        tools[f"native_{t}"] = (lambda tt: (lambda r: r["native_reported"][tt]))(t)
    summary = {k: {"soundness_misses": len(misses(f)), "false_alarms": len(false_alarms(f)),
                   "missed": misses(f)} for k, f in tools.items()}
    gt_vs_model_cv = sum(1 for r in rows if (r["model_cv_status"] != "True") == r["ub_reachable"])
    cv_agree = sum(1 for r in rows if r["native_reported"]["cv"] == (r["model_cv_status"] != "True"))
    up_agree = [r for r in rows if r["native_reported"]["eq"] == r["model_upstream_reported"]]
    disagree = [{"name": r["name"], "family": r["family"], "class": r["class"],
                 "model_cv_status": r["model_cv_status"], "model_in_class": r["model_in_class"],
                 "model_upstream_emitted": r["model_upstream_emitted"],
                 "model_upstream_reported": r["model_upstream_reported"],
                 "native_eq_reported": r["native_reported"]["eq"]}
                for r in rows if r["native_reported"]["eq"] != r["model_upstream_reported"]]
    by_family: dict[str, Counter] = {}
    for r in rows:
        c = by_family.setdefault(r["family"], Counter())
        c["programs"] += 1
        c["ub_reachable"] += r["ub_reachable"]
        c["native_eq_misses"] += r["ub_reachable"] and not r["native_reported"]["eq"]
        c["upstream_model_agrees_with_native_eq"] += r["native_reported"]["eq"] == r["model_upstream_reported"]
    crashes = sorted(f"{n}.{t}" for n, d in native.items() for t, r in d.items() if r["crashed"])
    res = {
        "part": "C_seeded_programs",
        "seed": seed,
        "programs": len(rows),
        "configs": {t: " ".join(EVA_BASE + PARTC_COMMON + o) for t, o in configs},
        "classes": dict(sorted(Counter(r["class"] for r in rows).items())),
        "families": {k: dict(sorted(v.items())) for k, v in sorted(by_family.items())},
        "ub_reachable": sum(r["ub_reachable"] for r in rows),
        "ub_on_every_path": sum(r["ub_on_every_path"] for r in rows),
        "c_syntax_errors": syntax_bad,
        "frama_c_runs": len(jobs_l),
        "frama_c_crashes": crashes,
        "ground_truth_vs_model_cv_status_agree": gt_vs_model_cv,
        "native_cv_vs_model_cv_status_agree": cv_agree,
        "tools": summary,
        "upstream_model_vs_native_eq": {
            "agree": len(up_agree),
            "disagree": len(disagree),
            "disagreements": disagree,
            "note": ("api_read_alarms_upstream models coop_eval on pairwise copy equalities only; it "
                     "predicts no alarm (erased, or a silent Bottom when cvalue's status is False) for "
                     "every read of a copy still in an equality class. Native Eva keeps the alarm in some "
                     "of those programs (classes holding the address of a dead local are dropped at scope "
                     "exit; without -eva-alloc-returns-null a maybe-freed single heap base is not "
                     "affected). The flag below records whether every disagreement is of that direction "
                     "(model silent, native alarm)."),
            "model_upstream_never_reports_where_native_eq_does_not": all(
                not d["model_upstream_reported"] for d in disagree),
        },
        "dropin_verified_equality_patched": "built and run (config veq)" if plugins is not None else
            "not run (plug-ins not built; see run_diff.sh log)",
        "rows": rows,
    }
    res["passed"] = (len(rows) >= 40 and not syntax_bad and not crashes
                     and gt_vs_model_cv == len(rows)
                     and summary["model_verified"]["soundness_misses"] == 0
                     and summary["native_cv"]["soundness_misses"] == 0
                     and summary["native_eq"]["soundness_misses"] > 0
                     and (plugins is None or summary["native_veq"]["soundness_misses"] == 0))
    return res


# ---------------------------------------------------------------------------
# Part D
# ---------------------------------------------------------------------------
SIGNATURES = [
    # (id, file under plugins/eva/src, literal text, witness line range or None)
    ("alarmset_none", "alarmset.ml", "let none = Just M.empty", None),
    ("alarmset_all", "alarmset.ml", "let all = AllBut M.empty", None),
    ("alarmset_combine_fatal", "alarmset.ml", "\"Inconsistent combination of two alarm maps %a and %a.\"", None),
    ("shift_lhs_message", "alarmset.ml", "register_alarm \"invalid LHS operand for left shift\"", (296, 297)),
    ("shift_lhs_constructor", "alarmset.ml", "| Alarms.Invalid_shift (_, None) ->", (296, 297)),
    ("eq_coop_eval", "domains/equality/equality_domain.ml", "let coop_eval oracle equalities atom_src =", (229, 246)),
    ("eq_coop_returns_none", "domains/equality/equality_domain.ml", "v, Alarmset.none", (229, 246)),
    ("eq_coop_not_found_all", "domains/equality/equality_domain.ml", "| None -> `Value (Value.top, None), Alarmset.all", (229, 246)),
    ("eq_leave_scope", "domains/equality/equality_domain.ml", "let leave_scope _kf vars state = unscope state vars", (528, 528)),
    ("product_inter", "domains/domain_product.ml", "match Alarmset.inter alarms1 alarms2 with", (60, 60)),
    ("product_inconsistent", "domains/domain_product.ml", "| `Inconsistent -> `Bottom, Alarmset.none", (59, 61)),
    ("close_dereference", "engine/evaluation.ml", "let alarms = close_dereference_alarms cil_lval alarms in", (1139, 1153)),
    ("precision_is_unchanged", "parameters.ml", "Option.fold !previous ~none:false ~some:equal_current", (1369, 1392)),
    ("precision_already_set", "parameters.ml", "let already_set = P.is_set () && not (is_unchanged ()) in", (1369, 1392)),
    ("precision_domains_equality", "parameters.ml", "<+> (2, \"equality\")", (1404, 1410)),
    ("precision_domains_symlocs", "parameters.ml", "<+> (1, \"symbolic-locations\")", (1404, 1410)),
    ("precision_slevel_table", "parameters.ml",
     "let slevel_power = [| 0;  10; 20; 35;  60; 100; 160; 250; 500; 1000; 2000; 5000 |]", None),
    ("help_equality_call", "parameters.ml", "Overrides -eva-equality-call.\"", (210, 211)),
    ("option_through_calls_function", "parameters.ml", "let option_name = \"-eva-equality-through-calls-function\"", None),
]


def signatures(src: Path) -> list[dict[str, Any]]:
    out = []
    for sid, rel, text, rng in SIGNATURES:
        f = src / "plugins/eva/src" / rel
        lines = f.read_text(encoding="utf-8").splitlines() if f.is_file() else []
        found = [i + 1 for i, line in enumerate(lines) if text in line]
        row = {"id": sid, "file": f"plugins/eva/src/{rel}", "expected_text": text,
               "found_lines": found, "present": bool(found)}
        if rng is not None:
            row["witness_range"] = f"{rng[0]}-{rng[1]}"
            row["in_witness_range"] = any(rng[0] <= n <= rng[1] for n in found)
        out.append(row)
    return out


def precision_table(build: Path, model_file: Path) -> dict[str, Any]:
    wd = build / "partD"
    wd.mkdir(parents=True, exist_ok=True)
    (wd / "pt.c").write_text("volatile int nd;\nint main(void) { return nd; }\n", encoding="ascii")
    model = {}
    for line in model_file.read_text(encoding="ascii").splitlines():
        p = line.split()
        model[int(p[1])] = (int(p[2]), sorted(p[3].split(",")))
    rows = []
    for n in sorted(model):
        rc, out = sh(["frama-c", "pt.c", "-eva", "-eva-no-show-progress", "-eva-precision", str(n)], cwd=wd)
        f = flat(out)
        ms = re.search(r"option -eva-slevel (?:already )?set to (\d+)", f)
        md = re.search(r"option -eva-domains (?:already )?set to '([^']*)'", f)
        live_sl = int(ms.group(1)) if ms else None
        live_d = sorted(md.group(1).split(",")) if md else None
        rows.append({"precision": n, "live_slevel": live_sl, "model_slevel": model[n][0],
                     "live_domains": live_d, "model_domains": model[n][1],
                     "agree": live_sl == model[n][0] and live_d == model[n][1]})
    return {"rows": rows, "agree": sum(r["agree"] for r in rows), "total": len(rows)}


def part_d(build: Path, src: Path) -> dict[str, Any]:
    up = (build / "probe_d_upstream.txt").read_text(encoding="ascii").splitlines()
    mo = (build / "probe_d_model.txt").read_text(encoding="ascii").splitlines()
    by = Counter()
    agree = Counter()
    diffs = []
    for a, b in zip(up, mo):
        k = a.split()[0]
        by[k] += 1
        if a == b:
            agree[k] += 1
        elif len(diffs) < 20:
            diffs.append({"upstream": a, "model": b})
    find_disagree = is_empty_disagree = 0
    for a, b in zip(up, mo):
        if a == b or a[0] not in "SUIC":
            continue
        pa, pb = a.split(), b.split()
        fa = "X" if pa[-1] == "X" else pa[-2]
        fb = "X" if pb[-1] == "X" else pb[-2]
        if fa != fb:
            find_disagree += 1
        elif pa[-1] != pb[-1]:
            is_empty_disagree += 1
    comb_x = [l for l in up if l.startswith("C ") and l.endswith(" X")]
    comb_model = (build / "probe_d_model.txt.combine_inconsistent").read_text(encoding="ascii").splitlines()
    comb_model_all = all(l.split()[2:] == ["UUUU", "0"] for l in comb_model)
    sigs = signatures(src)
    pt = precision_table(build, build / "probe_d_model.txt.precision")
    kernel = [l for l in up if l.startswith("K ")]
    res = {
        "part": "D_live_alarmset_probe",
        "upstream_module": "Eva__Alarmset (frama-c-eva.core, plugins/eva/src/alarmset.ml)",
        "alarms": ["Dangling pd_x", "Uninitialized pd_x", "Dangling pd_y", "Uninitialized pd_y"],
        "sets": by["S"],
        "pairs": by["U"],
        "lines_total": len(up),
        "lines_model": len(mo),
        "lines_agree": sum(agree.values()),
        "agree_by_kind": {k: f"{agree[k]}/{by[k]}" for k in sorted(by)},
        "find_disagreements": find_disagree,
        "is_empty_disagreements": is_empty_disagree,
        "first_differences": diffs,
        "combine_inconsistent_pairs": len(comb_x),
        "combine_inconsistent_note": (
            "upstream Alarmset.combine raises a fatal error (alarmset.ml, 'Inconsistent combination') on "
            "these pairs; the model's merge reports None at exactly the same pairs and api_combine answers "
            "all (the sound top) there: precondition of combine (both maps from the same state)"),
        "combine_inconsistent_model_answers_all": comb_model_all,
        "is_empty_note": (
            "combine keeps one-sided entries verbatim, including True entries of an open map in a closed "
            "result (e.g. combine none (set a True all) is Just {a: True}, not empty): upstream and model "
            "agree on this, so is_empty agrees on every pair"),
        "kernel_warn_defaults": kernel,
        "kernel_warn_defaults_agree": all(a == b for a, b in zip(up, mo) if a.startswith("K ")),
        "precision_table": pt,
        "structural_signatures": sigs,
        "structural_ok": sum(1 for s in sigs if s["present"]),
        "witness_range_mismatches": [
            f"{s['id']}: {s['file']} found at {s['found_lines']}, NegativeWitnesses.v range {s['witness_range']}"
            for s in sigs if s["present"] and not s.get("in_witness_range", True)],
    }
    res["passed"] = (len(up) == len(mo) and res["lines_agree"] == len(up) and comb_model_all
                     and pt["agree"] == pt["total"] and res["structural_ok"] == len(sigs))
    return res


# ---------------------------------------------------------------------------
# Part E
# ---------------------------------------------------------------------------
MUTANTS: list[tuple[str, list[tuple[str, str]]]] = [
    ("eq_coop_fixed_returns_none", [("let eq_coop_fixed _ _ =\n  all", "let eq_coop_fixed _ _ =\n  none")]),
    ("allbut_default_true", [("| AllBut _ -> SUnknown\n\n(** val map_of", "| AllBut _ -> STrue\n\n(** val map_of")]),
    ("status_inter_unknown_absorbs", [("  | SUnknown -> Some b\n\ntype t =", "  | SUnknown -> Some SUnknown\n\ntype t =")]),
    ("close_deref_drops_dangling", [("set (dangling lv) (find (dangling lv) s)", "set (dangling lv) STrue")]),
    ("prec_set_ignores_ownership", [("if (&&) o.v_is_set (negb o.v_owned)", "if (&&) o.v_is_set false")]),
    ("view_of_bits_itv_to_empty_set", [("| OSet l -> Some l\n| _ -> None", "| OSet l -> Some l\n| OItv _ -> Some []\n| _ -> None")]),
    ("intern_reuses_ids", [("it_next =\n            (Zarith_shim.z_add t0.it_next Zarith_shim.z_one) }",
                            "it_next =\n            t0.it_next }")]),
    ("byte_itv_ceiling", [("let byte_itv lo hi =\n  ((Zarith_shim.z_fdiv lo",
                           "let byte_itv lo hi =\n  let zcdiv a b = Zarith_shim.z_opp (Zarith_shim.z_fdiv (Zarith_shim.z_opp a) b) in\n  ((zcdiv lo"),
                          ("(Zarith_shim.z_fdiv hi", "(zcdiv hi")]),
    ("status_join_true_false", [("  | STrue -> (match b with\n              | STrue -> STrue\n              | _ -> SUnknown)",
                                 "  | STrue -> (match b with\n              | STrue -> STrue\n              | SFalse -> STrue\n              | _ -> SUnknown)")]),
    ("combine_uses_defaults", [("match merge true status_inter s1 s2 with", "match merge false status_inter s1 s2 with")]),
    ("lhs_shift_fixed_says_left", [("let lhs_shift_msg_fixed d =\n  Some d", "let lhs_shift_msg_fixed _ =\n  Some ShLeft")]),
    ("help_fixed_refers_unknown", [("| OEqualityThroughCallsFunction -> OEqualityThroughCalls :: []",
                                    "| OEqualityThroughCallsFunction -> OEqualityCall :: []")]),
    ("equality_at_precision_3", [("d_equality = (Zarith_shim.z_leb (Zarith_shim.z_2p Zarith_shim.z_one) n)",
                                  "d_equality = (Zarith_shim.z_leb (Zarith_shim.z_2p1 Zarith_shim.z_one) n)")]),
    ("cv_status_unknown_as_true", [("then SFalse else SUnknown", "then SFalse else STrue")]),
    ("exec_eq_copy_no_kill", [("then e else (x, y) :: (kill x e)", "then e else (x, y) :: e")]),
    ("free_maybe_drops_freed_branch", [("| SFreeMaybe p -> flat_map (fun s0 -> s0 :: ((free_of p s0) :: [])) s",
                                        "| SFreeMaybe p -> flat_map (fun s0 -> s0 :: []) s")]),
    ("intern_null_not_reserved", [("if Zarith_shim.z_eqb b null_base\n  then", "if false\n  then")]),
    ("hull_min_max_swapped", [("Some ((fold_left Zarith_shim.z_min r x), (fold_left Zarith_shim.z_max r x))",
                               "Some ((fold_left Zarith_shim.z_max r x), (fold_left Zarith_shim.z_min r x))")]),
    ("stub_keeps_wanted_mode", [("let leave_round saved _ =\n  saved", "let leave_round _ m =\n  m")]),
    ("covers_base_ignores_size", [("(Zarith_shim.z_eqb vi.vi_size size)", "true")]),
    ("copy_flag_escape_inverted", [("let esc = negb (status_eqb (find (dangling lv) s) STrue) in",
                                    "let esc = status_eqb (find (dangling lv) s) STrue in")]),
    ("set_keeps_default_entries", [("if status_eqb st (default s)\n  then with_map s m", "if false\n  then with_map s m")]),
    ("is_empty_allbut_true", [("| AllBut _ -> false\n\n(** val merge_closed", "| AllBut _ -> true\n\n(** val merge_closed")]),
    ("registered_unknown_option", [("| OEqualityCall -> false", "| OEqualityCall -> true")]),
    ("dangb_ignores_liveness", [("| CPtr b -> negb (memb b s.clive))", "| CPtr _ -> false)")]),
    ("product_inconsistent_not_bottom", [("  | None -> (false, none)\n\n(** val inter_list", "  | None -> (true, all)\n\n(** val inter_list")]),
    ("user_set_keeps_ownership", [("{ v_val = v; v_is_set = true; v_owned = false }", "{ v_val = v; v_is_set = true; v_owned = true }")]),
    ("upstream_user_set_resets_prev", [("{ o_val = v; o_is_set = true; o_prev = o.o_prev }", "{ o_val = v; o_is_set = true; o_prev = None }")]),
    ("kernel_unsigned_overflow_on", [("w_unsigned_overflow = false;", "w_unsigned_overflow = true;")]),
    ("slevel_negative_one", [("then Zarith_shim.z_zero\n  else nth", "then Zarith_shim.z_one\n  else nth")]),
]


def part_e(build: Path, rocq_dir: Path, diff_dir: Path) -> dict[str, Any]:
    mli = (rocq_dir / "extracted/eva_glue_core_rocq.mli").read_text(encoding="utf-8")
    api = sorted(set(re.findall(r"^val (api_\w+)", mli, re.M)))
    rc, out = sh([str(build / "diff_probe_extracted"), "replay"])
    used = sorted(set(re.findall(r"^\[diff-E\] USED (\S+)", out, re.M)))
    m = re.search(r"checks=(\d+) failures=(\d+)", out)
    checks = int(m.group(1)) if m else 0
    fails = re.findall(r"^\[diff-E\] FAIL (.*)$", out, re.M)
    harness_src = (diff_dir / "diff_probe_extracted.ml").read_text(encoding="utf-8")
    not_in_src = [a for a in api if not re.search(rf"\b{a}\b", harness_src)]
    missing = sorted(set(api) - set(used))
    base_ml = (rocq_dir / "extracted/eva_glue_core_rocq.ml").read_text(encoding="utf-8")
    mut_rows = []
    wd = build / "partE_mutants"
    wd.mkdir(parents=True, exist_ok=True)
    for name, subs in MUTANTS:
        text = base_ml
        valid = True
        for old, new in subs:
            if text.count(old) != 1:
                valid = False
                break
            text = text.replace(old, new)
        row: dict[str, Any] = {"name": name, "substitutions_apply": valid}
        if valid:
            d = wd / name
            d.mkdir(exist_ok=True)
            for f in ("zarith_shim.ml", "eva_glue_core_rocq.mli", "diff_probe_extracted.ml"):
                shutil.copy(build / f, d / f)
            (d / "eva_glue_core_rocq.ml").write_text(text, encoding="utf-8")
            rcb, outb = sh(["bash", "-c",
                            "ocamlfind ocamlopt -package zarith -c zarith_shim.ml && "
                            "ocamlfind ocamlopt -package zarith -w -a -c eva_glue_core_rocq.mli eva_glue_core_rocq.ml && "
                            "ocamlfind ocamlopt -package zarith -w -a -linkpkg zarith_shim.cmx eva_glue_core_rocq.cmx "
                            "diff_probe_extracted.ml -o replay"], cwd=d)
            row["compiles"] = rcb == 0
            if rcb == 0:
                rcr, outr = sh([str(d / "replay"), "replay"], cwd=d)
                row["killed"] = rcr != 0
                row["failed_checks"] = re.findall(r"^\[diff-E\] FAIL (.*)$", outr, re.M)[:6]
            else:
                row["killed"] = False
                row["compile_error"] = outb.strip().splitlines()[-1][:200] if outb.strip() else ""
            shutil.rmtree(d, ignore_errors=True)
        else:
            row["compiles"] = False
            row["killed"] = False
        mut_rows.append(row)
    killed = sum(1 for r in mut_rows if r["killed"])
    res = {
        "part": "E_extracted_replay",
        "ops_declared": len(api),
        "ops_exercised": len(set(api) & set(used)),
        "ops_missing": missing,
        "ops_not_in_harness_source": not_in_src,
        "checks": checks,
        "failures": fails,
        "baseline_exit_code": rc,
        "mutants_total": len(mut_rows),
        "mutants_killed": killed,
        "mutants": mut_rows,
    }
    res["passed"] = (rc == 0 and not fails and not missing and not not_in_src and checks > 0
                     and killed == len(mut_rows) and len(mut_rows) >= 8)
    return res


# ---------------------------------------------------------------------------
def run(a: argparse.Namespace) -> int:
    build = Path(a.build)
    diff_dir = Path(a.diff_dir)
    rocq_dir = Path(a.rocq_dir)
    src = Path(a.framac_src)
    plugins = Path(a.plugins) if a.plugins else None
    _rc, ver = sh(["frama-c", "-version"])
    _rc, git = sh(["git", "-C", str(src), "log", "-1", "--format=%h %cs"])
    _rc, ocaml = sh(["ocamlfind", "ocamlopt", "-version"])
    _rc, gccv = sh(["gcc", "-dumpfullversion"])
    _rc, clangv = sh(["clang", "--version"])
    pa = part_a(diff_dir, build)
    pb, defects = part_b(diff_dir, build, a.jobs)
    pc = part_c(build / "corpus", build, build / "partc_model.jsonl", a.jobs, plugins, a.seed)
    pd = part_d(build, src)
    pe = part_e(build, rocq_dir, diff_dir)
    parts = {"A": pa, "B": pb, "C": pc, "D": pd, "E": pe}
    passed = all(p["passed"] for p in parts.values())
    report = {
        "tool": "frama-c -eva (Eva top-level glue: Alarmset, evaluation alarms, domain product, "
                "equality coop_eval, -eva-precision, help/messages)",
        "core": "EvaGlue_core (eva-glue-verified/rocq/extracted/eva_glue_core_rocq.ml)",
        "framac_version": ver.strip(),
        "framac_source_commit": git.strip(),
        "image": a.image,
        "network": "none",
        "compilers": {"gcc": gccv.strip(), "clang": clangv.splitlines()[0].strip() if clangv else "",
                      "ocamlopt": ocaml.strip(),
                      "sanitizers": "gcc ASan+UBSan only (clang ASan/UBSan runtimes missing in the image)"
                      if not pa["clang_sanitizers_available"] else "gcc and clang ASan+UBSan"},
        "seed": a.seed,
        "status": "passed" if passed else "failed",
        "parts_passed": sum(p["passed"] for p in parts.values()),
        "parts": parts,
        "live_defects": defects,
        "summary": {
            "live_defects": len(defects),
            "live_defects_reproduced": sum(d["reproduced_live"] for d in defects),
            "controls_ok": sum(d["controls_ok"] for d in defects),
            "github_issues": sorted({d["github_issue"] for d in defects}),
            "seeded_programs": pc["programs"],
            "seeded_native_eq_soundness_misses": pc["tools"]["native_eq"]["soundness_misses"],
            "seeded_model_verified_soundness_misses": pc["tools"]["model_verified"]["soundness_misses"],
            "alarmset_probe_lines_agree": f"{pd['lines_agree']}/{pd['lines_total']}",
            "extracted_ops_exercised": f"{pe['ops_exercised']}/{pe['ops_declared']}",
            "extracted_checks": pe["checks"],
            "mutants_killed": f"{pe['mutants_killed']}/{pe['mutants_total']}",
        },
        "generated": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    out = Path(a.out)
    out.write_text(json.dumps(report, indent=2, ensure_ascii=True) + "\n", encoding="ascii", newline="\n")
    for k, p in parts.items():
        print(f"[diff] part {k}: {'passed' if p['passed'] else 'FAILED'}")
    for d in defects:
        print(f"[diff] {d['id']} (#{d['github_issue']}): reproduced_live={d['reproduced_live']} "
              f"controls_ok={d['controls_ok']}")
    print(f"[diff] status: {report['status']}")
    return 0 if passed else 1


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--build", required=True)
    r.add_argument("--diff-dir", required=True)
    r.add_argument("--rocq-dir", required=True)
    r.add_argument("--framac-src", required=True)
    r.add_argument("--out", required=True)
    r.add_argument("--seed", type=int, default=42)
    r.add_argument("--jobs", type=int, default=4)
    r.add_argument("--plugins", default="")
    r.add_argument("--image", default="framac-dropin-src:local")
    a = ap.parse_args(argv)
    try:
        return run(a)
    except Exception as e:  # harness failure
        import traceback
        traceback.print_exc()
        print(f"[diff] HARNESS FAILURE: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
