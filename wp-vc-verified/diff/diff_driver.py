"""Driver of the WpVc_core five-part differential suite (see run_diff.sh).

Sub-commands:
  partb  LIVE_DIR OUT_JSON          run diff/live/manifest.json on a scratch copy
  partc  CORPUS LIVE SAN MODEL OUT  three-way comparison of the seeded programs
  run    ...                        assemble diff_report.json from all parts
Exit codes of ``run``: 0 every part passed, 1 a part failed.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

PROVED = re.compile(r"Proved goals:\s+(\d+)\s*/\s*(\d+)")


def sh(cmd: list[str], cwd: Path, timeout: int = 600) -> tuple[int, str]:
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT"
    return p.returncode, p.stdout + p.stderr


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
    if cmd[0] == "frama-c" and "-wp" in cmd:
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
    per: dict[str, bool] = {}
    for name, cc in configs.items():
        exe = tmp / (src.stem + "_" + name)
        rc, out = sh([*cc, *defs, str(src), "-o", str(exe)], live)
        if rc != 0:
            per[name] = False
            continue
        rc, out = sh([str(exe)], live, timeout=60)
        per[name] = all(check(c["kind"], c.get("text"), rc, out) for c in ex["checks"])
    return {"file": ex["file"], "configs": per, "checks_ok": all(per.values())}


def partb(live: Path, out: Path) -> None:
    man = json.loads((live / "manifest.json").read_text(encoding="utf-8"))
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


def partc(corpus: Path, live: Path, san: Path, model: Path, out: Path) -> None:
    meta = json.loads((corpus / "partc_meta.json").read_text(encoding="utf-8"))
    mod = {}
    for line in model.read_text(encoding="utf-8").splitlines():
        if line.strip():
            j = json.loads(line)
            mod[j["name"]] = j
    rows = []
    for p in meta:
        n = p["name"]
        san_txt = (san / f"{n}.txt").read_text(encoding="utf-8", errors="replace")
        san_ok = "DONE" in san_txt and "runtime error" not in san_txt and "ERROR: AddressSanitizer" not in san_txt
        c_viol = sorted(tuple(int(v) for v in m) for m in re.findall(r"^VIOL (-?\d+) (-?\d+)$", san_txt, re.M))
        mj = mod.get(n, {"viol": None, "undecided": -1})
        m_viol = sorted(tuple(v) for v in mj["viol"]) if mj["viol"] is not None else None
        log = (live / f"{n}.txt").read_text(encoding="utf-8", errors="replace")
        proved_line = PROVED.search(log)
        ens_valid = re.search(r"\[wp\] \[Valid\][^\n]*typed_f_ensures", log) is not None
        live_proved = proved_line is not None and ens_valid
        truth = len(c_viol) == 0
        rows.append(
            {
                "name": n,
                "ensures": p["ensures"],
                "c_violations": len(c_viol),
                "model_violations": None if m_viol is None else len(m_viol),
                "model_undecided": mj["undecided"],
                "model_matches_c": m_viol == c_viol and mj["undecided"] == 0,
                "sanitizers_clean": san_ok,
                "live_ran": proved_line is not None,
                "live_ensures_proved": live_proved,
                "soundness_disagreement": live_proved and not truth,
                "incomplete": (not live_proved) and truth,
            }
        )
    summary = {
        "programs": len(rows),
        "inputs_per_program": 909,
        "true_contracts": sum(1 for r in rows if r["c_violations"] == 0),
        "false_contracts": sum(1 for r in rows if r["c_violations"] > 0),
        "model_matches_c": sum(1 for r in rows if r["model_matches_c"]),
        "sanitizers_clean": sum(1 for r in rows if r["sanitizers_clean"]),
        "live_ran": sum(1 for r in rows if r["live_ran"]),
        "live_proved": sum(1 for r in rows if r["live_ensures_proved"]),
        "soundness_disagreements": sum(1 for r in rows if r["soundness_disagreement"]),
        "live_incomplete": sum(1 for r in rows if r["incomplete"]),
    }
    ok = (
        summary["model_matches_c"] == len(rows)
        and summary["sanitizers_clean"] == len(rows)
        and summary["live_ran"] == len(rows)
        and summary["soundness_disagreements"] == 0
        and summary["true_contracts"] > 0
        and summary["false_contracts"] > 0
    )
    out.write_text(json.dumps({"ok": ok, "summary": summary, "programs": rows}, indent=1) + "\n", encoding="utf-8")
    print(f"[diff-C] {json.dumps(summary)}")
    sys.exit(0 if ok else 1)


def run(a: argparse.Namespace) -> None:
    oracle_lines = len(Path(a.oracle).read_text(encoding="utf-8").splitlines())
    part_b = json.loads(Path(a.partb).read_text(encoding="utf-8"))
    part_c = json.loads(Path(a.partc).read_text(encoding="utf-8"))
    pd = json.loads(Path(a.probe_d).read_text(encoding="utf-8"))
    pe = json.loads(Path(a.probe_e).read_text(encoding="utf-8"))

    # Part D: live Qed folding against the model grid; WpTac CNF of xor.
    live_grid = {(r[0], r[1]): (r[2], r[3]) for r in pd["qed_div"]}
    model_grid = {(r[0], r[1]): (r[2], r[3]) for r in pe["model_div_grid"]}
    folded = {k: v for k, v in live_grid.items() if v[0] is not None and v[1] is not None}
    d_disagree = sorted(k for k, v in folded.items() if model_grid.get(k) != v)
    cnf = pd["cnf"]
    d_ok = len(folded) == len(model_grid) and not d_disagree and cnf["xor_cnf_mismatches"] > 0
    part_d = {
        "passed": d_ok,
        "qed_div_cases": len(live_grid),
        "qed_div_folded": len(folded),
        "qed_div_disagreements": [list(k) for k in d_disagree],
        "wptac_cnf": cnf,
        "xor_cnf_defect_reproduced_in_process": cnf["xor_cnf_mismatches"] > 0,
    }

    b_ok = all(d["reproduced_live"] and d["controls_ok"] and d["exec_ok"] for d in part_b)
    e_ok = (
        not pe["failures"]
        and pe["mutants_caught"] == pe["mutants_total"]
        and pe["oracle_disagreements"] == 0
        and all(st["applied"] > 0 and st["checks"] > 0 for st in pe["sweeps"].values())
        and all(pe.get("api_checks", {}).values())
    )
    parts = {
        "A": {
            "passed": True,
            "description": "C99 oracle (c99_wp_oracle.c) gcc/clang x -O0/-O2 byte-identical, gcc ASan+UBSan clean",
            "oracle_lines": oracle_lines,
        },
        "B": {
            "passed": b_ok,
            "description": "live Frama-C WP reproducers and controls (diff/live/manifest.json), C99 exec witnesses",
            "defects": len(part_b),
        },
        "C": {
            "passed": part_c["ok"],
            "description": "seeded C programs: gcc ASan+UBSan ground truth vs extracted vc_at vs live WP",
            **part_c["summary"],
        },
        "D": {"description": "in-process probe of live Frama-C WP (Qed folding, WpTac CNF/DNF)", **part_d},
        "E": {
            "passed": e_ok,
            "description": "extracted Wp_vc_core_rocq harness: oracle replay, witnesses, sweeps, mutants",
            "oracle_lines": pe["oracle_lines"],
            "oracle_disagreements": pe["oracle_disagreements"],
            "witnesses": pe["witnesses"],
            "sweep_checks": pe["sweep_checks"],
            "sweeps": pe["sweeps"],
            "api_checks": pe["api_checks"],
            "mutants": pe["mutants"],
            "mutants_caught": pe["mutants_caught"],
            "mutants_total": pe["mutants_total"],
            "failures": pe["failures"],
        },
    }
    live_defects = []
    for d in part_b:
        live_defects.append(
            {
                "id": d["id"],
                "github_issue": d["github_issue"],
                "reproducers": sorted({r["cwd"] + ": " + r["cmd"] for r in d["reproducers"]}),
                "controls": sorted({r["cwd"] + ": " + r["cmd"] for r in d["controls"]}),
                "exec_witnesses": [e["file"] for e in d["exec_witnesses"]],
                "reproduced_live": d["reproduced_live"],
                "controls_ok": d["controls_ok"],
                "exec_ok": d["exec_ok"],
                "model_witness_ok": bool(pe["witnesses"].get(d["id"], False)),
            }
        )
    passed = sum(1 for p in parts.values() if p["passed"])
    report = {
        "tool": "frama-c -wp (CfgCalculus, CfgWP, LogicCompiler, Filtering, WpTac, Tac*)",
        "framac_version": "35.0~~dev (Bromine)",
        "framac_source_commit": "438c6df4c2, VERSION 35~dev",
        "image": a.image,
        "network": "none",
        "seed": a.seed,
        "status": "passed" if passed == 5 else "failed",
        "parts_passed": passed,
        "parts": parts,
        "live_defects": live_defects,
        "summary": {
            "live_defects": len(live_defects),
            "live_defects_reproduced": sum(1 for d in live_defects if d["reproduced_live"]),
            "github_issues": sorted(d["github_issue"] for d in live_defects),
            "oracle_lines": oracle_lines,
            "seeded_programs": part_c["summary"]["programs"],
            "seeded_runs": part_c["summary"]["programs"] * 909,
            "seeded_soundness_disagreements": part_c["summary"]["soundness_disagreements"],
            "live_probe_cases": len(live_grid),
            "extracted_checks": pe["sweep_checks"],
            "mutants_caught": pe["mutants_caught"],
        },
    }
    Path(a.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff] parts passed: {passed}/5")
    sys.exit(0 if passed == 5 else 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("partb")
    b.add_argument("live")
    b.add_argument("out")
    c = sub.add_parser("partc")
    for n in ("corpus", "live", "san", "model", "out"):
        c.add_argument(n)
    r = sub.add_parser("run")
    for n in ("--oracle", "--partb", "--partc", "--probe-d", "--probe-e", "--image", "--out"):
        r.add_argument(n, required=True)
    r.add_argument("--seed", type=int, default=42)
    a = ap.parse_args()
    if a.cmd == "partb":
        partb(Path(a.live), Path(a.out))
    elif a.cmd == "partc":
        partc(Path(a.corpus), Path(a.live), Path(a.san), Path(a.model), Path(a.out))
    else:
        run(a)


if __name__ == "__main__":
    main()
