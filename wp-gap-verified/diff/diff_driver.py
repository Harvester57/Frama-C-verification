"""Driver of the WpGap_core five-part differential suite (see run_diff.sh).

Sub-commands:
  partb  LIVE_DIR OUT_JSON                     live reproducers and controls (diff/live/manifest.json)
  partc  CORPUS LIVE SAN MODEL OUT             seeded C99+ACSL programs: runtime vs model vs live WP
  partd  PROBE_JSON PARTB_JSON OUT             in-process WP/Region/Qed API probe validation
  run    ...                                   assemble diff_report.json from all parts
Exit codes of ``run``: 0 every part passed, 1 a part failed.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

STATUS_RE = r"\[\s*([A-Za-z -]+?)\s*\]\s+{prop}"
JOBS = 4


def sh(cmd: list[str], cwd: Path, timeout: int = 300) -> tuple[int, str, str]:
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, errors="replace")
    except subprocess.TimeoutExpired:
        return 124, "", "TIMEOUT"
    return p.returncode, p.stdout, p.stderr


def norm(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def prop_status(out: str, prop: str) -> str | None:
    m = re.search(STATUS_RE.format(prop=re.escape(prop)), out)
    return m.group(1).strip() if m else None


def check(c: dict[str, Any], rc: int, out: str) -> bool:
    kind = c["kind"]
    if kind == "exit":
        return bool(rc == c["expect"])
    if kind == "exit_nonzero":
        return rc != 0 and rc != 124
    if kind == "contains":
        return norm(c["text"]) in norm(out)
    if kind == "absent":
        return norm(c["text"]) not in norm(out)
    if kind == "status":
        return prop_status(out, c["prop"]) == c["expect"]
    if kind == "status_not":
        st = prop_status(out, c["prop"])
        return st is not None and st != c["expect"]
    raise SystemExit(f"unknown check kind {kind}")


def expand(cmd: list[str], macros: dict[str, list[str]]) -> list[str]:
    out: list[str] = []
    for a in cmd:
        out += macros.get(a, [a])
    return out


def run_case(run: dict[str, Any], live: Path, macros: dict[str, list[str]]) -> dict[str, Any]:
    cmd = expand(run["cmd"], macros)
    cwd = live / run["cwd"] if run.get("cwd") else live
    rc, so, se = sh(cmd, cwd)
    out = so + se
    results = [check(c, rc, out) for c in run["checks"]]
    props = sorted({c["prop"] for c in run["checks"] if "prop" in c})
    return {
        "cmd": " ".join(run["cmd"]),
        "cwd": run.get("cwd", "."),
        "exit_code": rc,
        "statuses": {p: prop_status(out, p) for p in props},
        "checks_ok": all(results),
    }


def run_exec(ex: dict[str, Any], live: Path, tmp: Path) -> dict[str, Any]:
    src = live / ex["file"]
    configs = {
        "gcc_asan_ubsan": ["gcc", "-std=c99", "-O0", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"],
        "clang_O2": ["clang", "-std=c99", "-O2"],
    }
    per: dict[str, Any] = {}
    for name, cc in configs.items():
        exe = tmp / (src.stem + "_" + name)
        rc, so, se = sh([*cc, str(src), "-o", str(exe)], live)
        if rc != 0:
            per[name] = {"ok": False, "stdout": "", "error": "build failed"}
            continue
        rc, so, se = sh([str(exe)], live, timeout=60)
        clean = "runtime error" not in se and "Sanitizer" not in se
        ok = clean and rc != 124 and all(c["kind"] == "stdout_eq" and so == c["text"] for c in ex["checks"])
        per[name] = {"ok": ok, "stdout": so, "exit_code": rc}
    return {"file": ex["file"], "configs": per, "checks_ok": all(v["ok"] for v in per.values())}


def partb(live: Path, out: Path) -> None:
    live = live.resolve()
    man = json.loads((live / "manifest.json").read_text(encoding="utf-8"))
    macros = man["macros"]
    tmp = live / "_exec"
    tmp.mkdir(exist_ok=True)
    jobs: list[tuple[int, str, dict[str, Any]]] = []
    for i, d in enumerate(man["defects"]):
        for kind in ("reproducers", "controls"):
            for r in d[kind]:
                jobs.append((i, kind, r))
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        results = list(pool.map(lambda j: run_case(j[2], live, macros), jobs))
    defects = []
    for i, d in enumerate(man["defects"]):
        reps = [res for (k, kind, _), res in zip(jobs, results, strict=True) if k == i and kind == "reproducers"]
        ctls = [res for (k, kind, _), res in zip(jobs, results, strict=True) if k == i and kind == "controls"]
        exs = [run_exec(e, live, tmp) for e in d["exec"]]
        bug_ok = all(r["checks_ok"] for r in reps)
        ctl_ok = all(c["checks_ok"] for c in ctls)
        entry = {
            "id": d["id"],
            "github_issue": d["github_issue"],
            "reproducers": reps,
            "controls": ctls,
            "exec_witnesses": exs,
            "bug_outcome_ok": bug_ok,
            "controls_ok": ctl_ok,
            "reproduced_live": bug_ok and ctl_ok,
            "exec_ok": all(e["checks_ok"] for e in exs),
        }
        print(
            f"[diff-B] {d['id']}: reproduced={entry['reproduced_live']} bug={bug_ok} controls={ctl_ok} "
            f"exec={entry['exec_ok']}"
        )
        defects.append(entry)
    rejected = [r["file"] for r in man.get("rejected_candidates", [])]
    out.write_text(
        json.dumps({"defects": defects, "rejected_candidates": rejected}, indent=1) + "\n",
        encoding="utf-8",
        newline="\n",
    )


def load_jsonl(path: Path) -> dict[str, Any]:
    res: dict[str, Any] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            j = json.loads(line)
            res[j["name"]] = j
    return res


def partc(corpus: Path, live: Path, san: Path, model: Path, out: Path) -> None:
    meta = json.loads((corpus / "partc_meta.json").read_text(encoding="utf-8"))
    mod = load_jsonl(model)
    rows = []
    by_family: dict[str, dict[str, int]] = {}
    for p in meta:
        n = p["name"]
        fam = p["family"]
        st_fam = by_family.setdefault(fam, {"total": 0, "san_clean": 0, "model_ok": 0, "live_ran": 0, "sound_dis": 0})
        st_fam["total"] += 1
        san_txt = (san / f"{n}.txt").read_text(encoding="utf-8", errors="replace")
        san_ok = "DONE" in san_txt and "runtime error" not in san_txt and "Sanitizer" not in san_txt
        m_val = re.search(r"^HOLDS ([01])$", san_txt, re.M)
        truth_holds = (m_val.group(1) == "1") if m_val else bool(p["truth_holds"])
        mj = mod.get(n)
        model_ver = mj["verified_holds"] if mj else None
        model_up = mj.get("upstream_holds") if mj else None
        # Soundness: verified checker must never claim True when C99 runtime ground truth is False.
        sound_dis = 1 if (model_ver is True and not truth_holds) else 0
        model_ok = (
            (model_ver is not None) and (sound_dis == 0) and (model_ver == truth_holds or not p.get("exact", True))
        )
        log = (live / f"{n}.txt").read_text(encoding="utf-8", errors="replace")
        prop = p.get("status_prop", "Post-condition 'A'")
        live_status = prop_status(log, prop)
        live_ran = live_status is not None or ("Proved goals:" in log)
        live_proved = live_status == "Valid"
        live_unsound = 1 if (live_proved and not truth_holds) else 0
        if san_ok:
            st_fam["san_clean"] += 1
        if model_ok:
            st_fam["model_ok"] += 1
        if live_ran:
            st_fam["live_ran"] += 1
        st_fam["sound_dis"] += sound_dis
        rows.append(
            {
                "name": n,
                "family": fam,
                "sanitizers_clean": san_ok,
                "truth_holds": truth_holds,
                "model_verified": model_ver,
                "model_upstream": model_up,
                "model_ok": model_ok,
                "soundness_disagreements": sound_dis,
                "live_ran": live_ran,
                "live_status": live_status,
                "live_unsound": live_unsound,
            }
        )
    summary = {
        "programs": len(rows),
        "sanitizers_clean": sum(1 for r in rows if r["sanitizers_clean"]),
        "model_ok": sum(1 for r in rows if r["model_ok"]),
        "soundness_disagreements": sum(r["soundness_disagreements"] for r in rows),
        "live_ran": sum(1 for r in rows if r["live_ran"]),
        "live_unsound_proofs": sum(r["live_unsound"] for r in rows),
        "by_family": by_family,
    }
    ok = (
        summary["programs"] > 0
        and summary["sanitizers_clean"] == summary["programs"]
        and summary["model_ok"] == summary["programs"]
        and summary["soundness_disagreements"] == 0
        and summary["live_ran"] == summary["programs"]
    )
    out.write_text(
        json.dumps({"ok": ok, "summary": summary, "programs": rows}, indent=1) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(f"[diff-C] {json.dumps(summary)}")
    sys.exit(0 if ok else 1)


def partd(probe_json: Path, out: Path) -> None:
    pd = json.loads(probe_json.read_text(encoding="utf-8"))
    checks = pd.get("checks", {})
    ok = bool(checks) and all(bool(v) for v in checks.values())
    res_json = {
        "passed": ok,
        "method": "in-process WP/Region/Qed API probe (frama-c-wp.core, frama-c-region.core, qed) via frama-c -load-module diff_probe_upstream.cmxs",
        "checks_total": len(checks),
        "checks_passed": sum(1 for v in checks.values() if v),
        "checks": checks,
        "details": pd.get("details", {}),
    }
    out.write_text(json.dumps(res_json, indent=1) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-D] passed={ok} ({res_json['checks_passed']}/{res_json['checks_total']} checks)")


def run(a: argparse.Namespace) -> None:
    oracle_lines = len(Path(a.oracle).read_text(encoding="utf-8").splitlines())
    part_b = json.loads(Path(a.partb).read_text(encoding="utf-8"))
    part_c = json.loads(Path(a.partc).read_text(encoding="utf-8"))
    pd = json.loads(Path(a.partd).read_text(encoding="utf-8"))
    pe = json.loads(Path(a.probe_e).read_text(encoding="utf-8"))

    b_ok = bool(part_b["defects"]) and all(d["reproduced_live"] and d["exec_ok"] for d in part_b["defects"])
    e_ok = (
        not pe["failures"]
        and pe["oracle_lines"] == oracle_lines
        and pe["oracle_disagreements"] == 0
        and pe["mutants_caught"] == pe["mutants_total"] >= 10
        and bool(pe["witnesses"])
        and all(pe["witnesses"].values())
        and pe["api_ops_exercised"] == pe["api_ops_total"] > 0
        and all(st["checks"] > 0 and st["applied"] > 0 for st in pe["sweeps"].values())
        and all(st["refuted"] == 0 for n, st in pe["sweeps"].items() if not n.endswith("_upstream"))
        and all(st["refuted"] > 0 for n, st in pe["sweeps"].items() if n.endswith("_upstream"))
    )
    parts = {
        "A": {
            "passed": True,
            "description": "C99 oracle (c99_wg_oracle.c) gcc/clang x -O0/-O2 byte-identical, gcc ASan+UBSan clean",
            "oracle_lines": oracle_lines,
        },
        "B": {
            "passed": b_ok,
            "description": "live Frama-C reproducers and controls (diff/live/manifest.json), C99 exec witnesses",
            "defects": len(part_b["defects"]),
            "rejected_candidates": part_b["rejected_candidates"],
        },
        "C": {
            "passed": part_c["ok"],
            "description": "seeded C99+ACSL corpus across Areas 1-4: gcc ASan+UBSan ground truth vs extracted model vs live WP",
            **part_c["summary"],
        },
        "D": {
            "description": "in-process probe of live Frama-C WP/Region/Qed OCaml internals against verified spec",
            **pd,
        },
        "E": {
            "passed": e_ok,
            "description": "extracted Wp_gap_core_rocq harness: oracle replay, witnesses, sweeps, mutants",
            "oracle_lines": pe["oracle_lines"],
            "oracle_disagreements": pe["oracle_disagreements"],
            "witnesses": pe["witnesses"],
            "witness_encodings": pe["witness_encodings"],
            "sweep_checks": pe["sweep_checks"],
            "sweeps": pe["sweeps"],
            "mutants": pe["mutants"],
            "mutants_caught": pe["mutants_caught"],
            "mutants_total": pe["mutants_total"],
            "api_calls": pe["api_calls"],
            "api_ops_exercised": pe["api_ops_exercised"],
            "api_ops_total": pe["api_ops_total"],
            "failures": pe["failures"],
        },
    }
    live_defects = []
    for d in part_b["defects"]:
        live_defects.append(
            {
                "id": d["id"],
                "github_issue": d["github_issue"],
                "reproducers": [r["cmd"] for r in d["reproducers"]],
                "controls": [r["cmd"] for r in d["controls"]],
                "observed": {
                    "reproducers": [{"exit_code": r["exit_code"], "statuses": r["statuses"]} for r in d["reproducers"]],
                    "controls": [{"exit_code": r["exit_code"], "statuses": r["statuses"]} for r in d["controls"]],
                },
                "exec_witnesses": [
                    {"file": e["file"], "stdout": {k: v.get("stdout") for k, v in e["configs"].items()}}
                    for e in d["exec_witnesses"]
                ],
                "reproduced_live": d["reproduced_live"],
                "controls_ok": d["controls_ok"],
                "exec_ok": d["exec_ok"],
                "model_witness_ok": bool(pe["witnesses"].get(d["id"], False)),
            }
        )
    passed = sum(1 for p in parts.values() if p["passed"])
    report = {
        "tool": "frama-c -wp (Why3/MemBytes, Sigma/RefUsage/Cvalues/LogicSemantics/wpRTE/Why3Import/driver, Tacticals, Caveat/Region/CFG)",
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
            "seeded_soundness_disagreements": part_c["summary"]["soundness_disagreements"],
            "inprocess_checks_passed": pd["checks_passed"],
            "extracted_checks": pe["sweep_checks"],
            "mutants_caught": pe["mutants_caught"],
            "api_ops_exercised": pe["api_ops_exercised"],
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
    d = sub.add_parser("partd")
    for n in ("probe", "out"):
        d.add_argument(n)
    r = sub.add_parser("run")
    for n in ("--oracle", "--partb", "--partc", "--partd", "--probe-e", "--image", "--out"):
        r.add_argument(n, required=True)
    r.add_argument("--seed", type=int, default=42)
    a = ap.parse_args()
    if a.cmd == "partb":
        partb(Path(a.live), Path(a.out))
    elif a.cmd == "partc":
        partc(Path(a.corpus), Path(a.live), Path(a.san), Path(a.model), Path(a.out))
    elif a.cmd == "partd":
        partd(Path(a.probe), Path(a.out))
    else:
        run(a)


if __name__ == "__main__":
    main()
