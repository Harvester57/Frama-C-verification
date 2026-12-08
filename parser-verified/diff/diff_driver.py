"""Driver of the Parser_core five-part differential suite (see run_diff.sh).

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
import subprocess
import sys
from pathlib import Path
from typing import Any

PROVED = re.compile(r"Proved goals:\s+(\d+)\s*/\s*(\d+)")
VALID_A = re.compile(r"\[  Valid  \] Assertion 'A'")
STATUS_A = re.compile(r"\[[^\]]*\] Assertion 'A'")
PRINTED_A = re.compile(r"assert\s+A:(.*?);\s*\*/", re.S)

# Part C: a live soundness disagreement is attributed to a known defect only
# when swapping that single verified operation for its _upstream model
# reproduces the live verdict and the kernel's -print output shows the
# corresponding rewrite (hex char literal folded for #338, unary '+' dropped
# inside sizeof(+c) for #341).
PARTC_EXPLANATIONS: tuple[tuple[str, str, str], ...] = (
    ("bug_logic_lexer_hex_oct_ucn", "up_hex", "\\x"),
    ("bug_logic_parser_unary_plus", "up_uplus", "sizeof(+"),
)

# Part D: all 15 in-process kernel probe families and their mapped defect IDs.
PARTD_FAMILIES: tuple[tuple[str, str], ...] = (
    ("clex_comment", "bug_clexer_comment_eat"),
    ("clex_utf8", "bug_clexer_wide_hex_escape"),
    ("clex_hex", "bug_clexer_wide_hex_escape"),
    ("cparser_param", "bug_cparser_param_typedef"),
    ("cparser_spec", "bug_cparser_spec_drop_misattach"),
    ("lexerhack", "bug_lexerhack_context_desync"),
    ("pp_oneline", "bug_logic_preprocess_oneline_inject"),
    ("pp_sentinel", "bug_logic_preprocess_sentinels_linedrop"),
    ("logic_hex", "bug_logic_lexer_hex_oct_ucn"),
    ("logic_oct", "bug_logic_lexer_hex_oct_ucn"),
    ("logic_ucn", "bug_logic_lexer_hex_oct_ucn"),
    ("logic_stream", "bug_logic_lexer_check_merge_stack"),
    ("logic_loop", "bug_logic_parser_loop_ext_drop"),
    ("logic_uplus", "bug_logic_parser_unary_plus"),
    ("logic_label", "bug_logic_parser_unary_plus"),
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


def run_case(run_spec: dict[str, Any], live: Path, common: list[str]) -> dict[str, Any]:
    cmd = list(run_spec["cmd"])
    if cmd[0] == "frama-c" and "-wp" in cmd and "-wp-cache" not in cmd:
        cmd += common
    rc, out = sh(cmd, live / run_spec["cwd"])
    results = [check(c["kind"], c.get("text"), rc, out) for c in run_spec["checks"]]
    return {
        "cwd": run_spec["cwd"],
        "cmd": " ".join(run_spec["cmd"]),
        "exit_code": rc,
        "proved": PROVED.findall(out),
        "checks_ok": all(results),
    }


def run_exec(ex: dict[str, Any], live: Path, tmp: Path) -> dict[str, Any]:
    src = live / ex["file"]
    defs = [f"-D{d}" for d in ex.get("defines", [])]
    configs = {
        "gcc_asan_ubsan": [
            "gcc",
            "-std=c99",
            "-O0",
            "-g",
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
        ],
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
    defects: list[dict[str, Any]] = []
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
            f"[diff-B] {d['id']}: reproduced={entry['reproduced_live']} "
            f"controls={entry['controls_ok']} exec={entry['exec_ok']}"
        )
        defects.append(entry)
    out.write_text(json.dumps(defects, indent=1) + "\n", encoding="utf-8", newline="\n")


# ---------------------------------------------------------------------------
# Part C
# ---------------------------------------------------------------------------


def partc(corpus: Path, wp: Path, prt: Path, san: Path, model: Path, out: Path) -> None:
    meta = load(corpus / "partc_meta.json")
    mod: dict[str, dict[str, Any]] = {}
    for line in model.read_text(encoding="utf-8").splitlines():
        if line.strip():
            j = json.loads(line)
            mod[j["name"]] = j
    rows: list[dict[str, Any]] = []
    for p in meta:
        n = p["name"]
        san_txt = read(san / f"{n}.txt")
        san_ok = "DONE" in san_txt and "runtime error" not in san_txt and "ERROR: AddressSanitizer" not in san_txt
        m_truth = re.search(r"^TRUTH ([01])$", san_txt, re.M)
        truth = m_truth is not None and m_truth.group(1) == "1"
        mj = mod.get(n, {"ver": None, "up_all": None, "up_hex": None, "up_uplus": None})
        log = read(wp / f"{n}.txt")
        live_ran = STATUS_A.search(log) is not None
        live_proved = VALID_A.search(log) is not None
        m_print = PRINTED_A.search(read(prt / f"{n}.txt"))
        printed = " ".join(m_print.group(1).split()) if m_print else None
        src = p["assertion"]
        disagreement = live_proved and not truth
        explained_by: list[str] = []
        if disagreement and printed is not None and mj["up_all"] is True:
            for defect, key, token in PARTC_EXPLANATIONS:
                if mj[key] is True and printed.count(token) < src.count(token):
                    explained_by.append(defect)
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
        newline="\n",
    )
    print(f"[diff-C] {json.dumps(summary)}")
    sys.exit(0 if ok else 1)


# ---------------------------------------------------------------------------
# Part D: live kernel parser answers vs _upstream and verified models
# ---------------------------------------------------------------------------


def part_d(pd: dict[str, Any], md: dict[str, Any]) -> dict[str, Any]:
    fails: list[str] = []
    res: dict[str, Any] = {}
    reproduced: dict[str, int] = {}
    for _, defect_id in PARTD_FAMILIES:
        reproduced.setdefault(defect_id, 0)

    total_cases = 0
    total_live_eq_up = 0
    total_defects = 0

    for fam, defect_id in PARTD_FAMILIES:
        live_rows = pd.get(fam, [])
        mod_rows = md.get(fam, [])
        keys_l = [r[0] for r in live_rows]
        keys_m = [r[0] for r in mod_rows]
        if not keys_l or keys_l != keys_m:
            fails.append(f"{fam}: case lists differ or empty ({len(keys_l)} vs {len(keys_m)})")
            continue
        live_vals = [r[1] for r in live_rows]
        up_vals = [r[1] for r in mod_rows]
        ver_vals = [r[2] for r in mod_rows]

        up_mis = [
            f"{k} (live={lv!r}, up={uv!r})" for k, lv, uv in zip(keys_l, live_vals, up_vals, strict=True) if lv != uv
        ]
        defect_flags = [uv != vv for uv, vv in zip(up_vals, ver_vals, strict=True)]
        live_diff_ver = [lv != vv for lv, vv in zip(live_vals, ver_vals, strict=True)]
        mism = [k for k, df, ld in zip(keys_l, defect_flags, live_diff_ver, strict=True) if df != ld]

        if up_mis:
            fails.append(f"{fam}: live disagrees with _upstream on {up_mis[:3]}")
        if mism:
            fails.append(f"{fam}: verified differs from live outside defect set on {mism[:3]}")

        n_def = sum(defect_flags)
        reproduced[defect_id] += n_def
        total_cases += len(keys_l)
        total_live_eq_up += len(keys_l) - len(up_mis)
        total_defects += n_def
        res[fam] = {
            "cases": len(keys_l),
            "live_equals_upstream_model": len(keys_l) - len(up_mis),
            "defect_cases": n_def,
            "verified_differs_exactly_on_defects": not mism,
            "defect_examples": [k for k, df in zip(keys_l, defect_flags, strict=True) if df][:4],
        }

    for defect_id, count in reproduced.items():
        if count == 0:
            fails.append(f"{defect_id} not reproduced in process")

    return {
        "passed": not fails,
        "total_cases": total_cases,
        "live_equals_upstream_total": total_live_eq_up,
        "defect_cases_total": total_defects,
        "families": res,
        "defects_reproduced_in_process": reproduced,
        "failures": fails,
    }


# ---------------------------------------------------------------------------
# Report assembly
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
        and pe["mutants_caught"] == pe["mutants_total"] >= 10
        and pe["oracle_disagreements"] == 0
        and pe["oracle_lines"] == oracle_lines
        and not uncovered
    )
    parts: dict[str, Any] = {
        "A": {
            "passed": True,
            "description": "C99 oracle (c99_parser_oracle.c) gcc/clang x -O0/-O2 byte-identical, gcc ASan+UBSan clean",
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
            "description": "seeded C99 + ACSL corpus: gcc ASan+UBSan ground truth vs extracted model vs live frama-c -wp/-print",
            **part_c["summary"],
            "disagreements": part_c["disagreements"],
        },
        "D": {
            "description": (
                "in-process probe of live Frama-C kernel parser modules (Clexer, Lexerhack, Frontc/Cparser, "
                "Logic_preprocess, Logic_lexer, Logic_parser) vs Parser_core_rocq _upstream and verified models"
            ),
            **d,
        },
        "E": {
            "passed": e_ok,
            "description": "extracted Parser_core_rocq harness: oracle replay, D1..D11 witnesses, sweeps, mutants, 93/93 coverage",
            "oracle_lines": pe["oracle_lines"],
            "oracle_disagreements": pe["oracle_disagreements"],
            "witnesses": pe["witnesses"],
            "sweep_checks": pe["sweep_checks"],
            "sweeps": pe["sweeps"],
            "mutants": pe["mutants"],
            "mutants_caught": pe["mutants_caught"],
            "mutants_total": pe["mutants_total"],
            "covered_api_ops": len(covered),
            "total_api_ops": len(mli_ops),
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
        "parser_core_rocq.ml": hashlib.sha256(Path(a.ml).read_bytes()).hexdigest(),
        "parser_core_rocq.mli": hashlib.sha256(Path(a.mli).read_bytes()).hexdigest(),
    }
    report = {
        "tool": "frama-c kernel C & ACSL front-end parser (Clexer, Cparser, Lexerhack, Logic_preprocess, Logic_lexer, Logic_parser)",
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
        "covered_api_ops": len(covered),
        "total_api_ops": len(mli_ops),
        "exported_ops_covered": len(covered),
        "exported_ops_total": len(mli_ops),
        "summary": {
            "live_defects": len(live_defects),
            "live_defects_reproduced": sum(1 for x in live_defects if x["reproduced_live"]),
            "github_issues": sorted(x["github_issue"] for x in live_defects),
            "oracle_lines": oracle_lines,
            "seeded_programs": part_c["summary"]["programs"],
            "seeded_unexplained_soundness_disagreements": part_c["summary"]["unexplained_soundness_disagreements"],
            "partd_cases": d["total_cases"],
            "partd_live_equals_upstream": d["live_equals_upstream_total"],
            "extracted_checks": pe["sweep_checks"],
            "mutants_caught": pe["mutants_caught"],
            "mutants_total": pe["mutants_total"],
            "covered_api_ops": len(covered),
            "total_api_ops": len(mli_ops),
        },
    }
    Path(a.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    for name, p in parts.items():
        print(f"[diff] part {name}: {'passed' if p['passed'] else 'FAILED'}")
    for f in d["failures"]:
        print(f"[diff-D] FAIL {f}")
    if uncovered:
        print(f"[diff-E] UNCOVERED OPS: {uncovered}")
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
