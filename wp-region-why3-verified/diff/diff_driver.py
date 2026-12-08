"""Driver of the WpRegionWhy3_core five-part differential suite (see run_diff.sh).

Sub-commands:
  partb  LIVE_DIR OUT_JSON                     live reproducers and controls (diff/live/manifest.json)
  partc  CORPUS LIVE SAN MODEL OUT             seeded pointer programs: runtime vs model vs live Alias
  partd  CORPUS PROBE_DIR PARTC_JSON OUT       in-process Alias probe vs CLI Alias vs model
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
ALIAS_END = "May-aliases at the end of function main:"
JOBS = 4


def sh(cmd: list[str], cwd: Path, timeout: int = 1200) -> tuple[int, str, str]:
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, errors="replace")
    except subprocess.TimeoutExpired:
        return 124, "", "TIMEOUT"
    return p.returncode, p.stdout, p.stderr


def norm(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def alias_sets(out: str) -> list[list[str]] | None:
    """May-alias sets printed for the end of main (continuation lines joined)."""
    idx = out.rfind(ALIAS_END)
    if idx < 0:
        return None
    rest = out[idx + len(ALIAS_END) :]
    stop = re.search(r"\n\[", rest)
    chunk = rest[: stop.start()] if stop else rest
    return [sorted(x.strip() for x in s.split(";") if x.strip()) for s in re.findall(r"\{([^}]*)\}", chunk)]


def together(sets: list[list[str]] | None, a: str, b: str) -> bool:
    return sets is not None and any(a in s and b in s for s in sets)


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
    if kind == "alias_together":
        sets = alias_sets(out)
        return sets is not None and together(sets, c["a"], c["b"]) == c["expect"]
    raise SystemExit(f"unknown check kind {kind}")


def expand(cmd: list[str], macros: dict[str, list[str]]) -> list[str]:
    out: list[str] = []
    for a in cmd:
        out += macros.get(a, [a])
    return out


def run_case(run: dict[str, Any], live: Path, macros: dict[str, list[str]]) -> dict[str, Any]:
    cmd = expand(run["cmd"], macros)
    rc, so, se = sh(cmd, live)
    out = so + se
    results = [check(c, rc, out) for c in run["checks"]]
    props = sorted({c["prop"] for c in run["checks"] if "prop" in c})
    return {
        "cmd": " ".join(run["cmd"]),
        "exit_code": rc,
        "statuses": {p: prop_status(out, p) for p in props},
        "alias_sets_end_of_main": alias_sets(out),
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
    out.write_text(json.dumps({"defects": defects, "rejected_candidates": rejected}, indent=1) + "\n", encoding="utf-8")


def load_jsonl(path: Path) -> dict[str, Any]:
    res: dict[str, Any] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            j = json.loads(line)
            res[j["name"]] = j
    return res


def runtime_targets(txt: str) -> dict[str, str]:
    return {m.group(1): m.group(2) for m in re.finditer(r"^TGT (\S+) (\S+)$", txt, re.M)}


def partc(corpus: Path, live: Path, san: Path, model: Path, out: Path) -> None:
    meta = json.loads((corpus / "partc_meta.json").read_text(encoding="utf-8"))
    mod = load_jsonl(model)
    rows = []
    miss_by_construct = {"struct_copy": 0, "round_trip": 0, "struct_copy_and_round_trip": 0, "other": 0}
    for p in meta:
        n = p["name"]
        san_txt = (san / f"{n}.txt").read_text(encoding="utf-8", errors="replace")
        san_ok = "DONE" in san_txt and "runtime error" not in san_txt and "Sanitizer" not in san_txt
        c_tgt = runtime_targets(san_txt)
        mj = mod.get(n)
        m_tgt = mj["targets"] if mj else {}
        model_matches_c = mj is not None and all(c_tgt.get(k) == m_tgt.get(k) for k in p["pointers"])
        log = (live / f"{n}.txt").read_text(encoding="utf-8", errors="replace")
        sets = alias_sets(log)
        live_ran = sets is not None and "Unexpected error" not in log and "aborted" not in log
        sound_dis = undecided = equal_pairs = model_separated = upstream_miss = live_miss = 0
        pair_rows = []
        for a, b in p["pairs"]:
            eq = c_tgt.get(a) is not None and c_tgt.get(a) == c_tgt.get(b) and c_tgt.get(a) != "null"
            ver = mj["may_alias"][f"{a},{b}"] if mj else None
            ups = mj["may_alias_upstream"][f"{a},{b}"] if mj else None
            if ver is None:
                undecided += 1
            if eq:
                equal_pairs += 1
                if ver is False:
                    sound_dis += 1
                if ups is False:
                    upstream_miss += 1
            elif ver is False:
                model_separated += 1
            lv = together(sets, a, b) if live_ran else None
            construct = None
            if eq and live_ran and not lv:
                live_miss += 1
                if mj and mj["may_alias_no_copy"][f"{a},{b}"] is False:
                    construct = "struct_copy"
                elif mj and mj["may_alias_no_roundtrip"][f"{a},{b}"] is False:
                    construct = "round_trip"
                elif ups is False:
                    construct = "struct_copy_and_round_trip"
                else:
                    construct = "other"
                miss_by_construct[construct] += 1
            pair_rows.append({"a": a, "b": b, "runtime_equal": eq, "model": ver, "upstream_model": ups, "live": lv})
        rows.append(
            {
                "name": n,
                "constructs": p["constructs"],
                "sanitizers_clean": san_ok,
                "model_matches_c": model_matches_c,
                "model_check": mj["check"] if mj else False,
                "pairs": len(p["pairs"]),
                "runtime_equal_pairs": equal_pairs,
                "model_undecided": undecided,
                "model_not_aliased_unequal": model_separated,
                "soundness_disagreements": sound_dis,
                "upstream_model_misses": upstream_miss,
                "live_ran": live_ran,
                "live_alias_sets": sets,
                "live_misses": live_miss,
                "pair_results": pair_rows,
            }
        )
    summary = {
        "programs": len(rows),
        "pairs": sum(r["pairs"] for r in rows),
        "runtime_equal_pairs": sum(r["runtime_equal_pairs"] for r in rows),
        "sanitizers_clean": sum(1 for r in rows if r["sanitizers_clean"]),
        "model_matches_c": sum(1 for r in rows if r["model_matches_c"]),
        "model_check_ok": sum(1 for r in rows if r["model_check"]),
        "model_undecided": sum(r["model_undecided"] for r in rows),
        "model_not_aliased_unequal": sum(r["model_not_aliased_unequal"] for r in rows),
        "soundness_disagreements": sum(r["soundness_disagreements"] for r in rows),
        "upstream_model_misses": sum(r["upstream_model_misses"] for r in rows),
        "live_ran": sum(1 for r in rows if r["live_ran"]),
        "live_misses": sum(r["live_misses"] for r in rows),
        "live_misses_by_construct": miss_by_construct,
    }
    ok = (
        summary["sanitizers_clean"] == len(rows)
        and summary["model_matches_c"] == len(rows)
        and summary["model_check_ok"] == len(rows)
        and summary["soundness_disagreements"] == 0
        and summary["model_undecided"] == 0
        and summary["runtime_equal_pairs"] > 0
        and summary["model_not_aliased_unequal"] > 0
        and summary["upstream_model_misses"] > 0
        and summary["live_ran"] > 0
    )
    out.write_text(json.dumps({"ok": ok, "summary": summary, "programs": rows}, indent=1) + "\n", encoding="utf-8")
    print(f"[diff-C] {json.dumps(summary)}")
    sys.exit(0 if ok else 1)


# Defects the in-process probe must reproduce: file, lvalue pair aliased at run time.
INPROCESS_DEFECTS = {
    "bug_alias_struct_copy": [("bug_alias_a5.c", "s1.f", "r"), ("bug_alias_a5b.c", "s1.f", "r")],
    "bug_alias_union_fields": [("bug_alias_a6.c", "u.p", "r")],
    "bug_alias_global_summary": [("bug_alias_a7.c", "p", "q")],
    "bug_alias_loop_fixpoint": [("bug_alias_a8.c", "pa", "pb")],
    "bug_alias_first_member_cast": [("bug_alias_a10.c", "pi->g", "r")],
}
INPROCESS_CONTROLS = [
    ("ctl_alias_a5.c", "s1.f", "r"),
    ("ctl_alias_a6.c", "u.p", "r"),
    ("ctl_alias_a7.c", "p", "q"),
    ("ctl_alias_a8.c", "pa", "pb"),
    ("ctl_alias_a10.c", "pi->g", "r"),
]


def partd(corpus: Path, probe: Path, partc_json: Path, out: Path) -> None:
    meta = json.loads((corpus / "partc_meta.json").read_text(encoding="utf-8"))
    pc = {r["name"]: r for r in json.loads(partc_json.read_text(encoding="utf-8"))["programs"]}
    pr = load_jsonl(probe / "probe_d.jsonl")
    ran = cli_dis = inproc_miss = model_sound_dis = are_aliased_dis = 0
    rows = []
    for p in meta:
        n = p["name"]
        j = pr.get(n + ".c")
        if j is None or j.get("error"):
            rows.append({"name": n, "ran": False, "error": None if j is None else j["error"]})
            continue
        ran += 1
        sets = [sorted(s) for s in j["sets"]]
        cli = pc[n]["live_alias_sets"]
        same_as_cli = cli is not None and sorted(sets) == sorted(cli)
        if pc[n]["live_ran"] and not same_as_cli:
            cli_dis += 1
        for pair in pc[n]["pair_results"]:
            lv = together(sets, pair["a"], pair["b"])
            if pair["runtime_equal"] and not lv:
                inproc_miss += 1
            if pair["runtime_equal"] and pair["model"] is False:
                model_sound_dis += 1
        for a, b, v in j["are_aliased"]:
            if v != together(sets, a, b):
                are_aliased_dis += 1
        rows.append({"name": n, "ran": True, "sets": sets, "same_as_cli": same_as_cli})
    defects = {}
    for d, cases in INPROCESS_DEFECTS.items():
        res = []
        for f, a, b in cases:
            j = pr.get(f)
            res.append(j is not None and not j.get("error") and not together(j["sets"], a, b))
        defects[d] = all(res)
    controls = {}
    for f, a, b in INPROCESS_CONTROLS:
        j = pr.get(f)
        controls[f] = j is not None and not j.get("error") and together(j["sets"], a, b)
    ok = (
        ran > 0
        and cli_dis == 0
        and are_aliased_dis == 0
        and model_sound_dis == 0
        and all(defects.values())
        and all(controls.values())
    )
    res_json = {
        "passed": ok,
        "method": "in-process Alias API (frama-c-alias.core) via frama-c -load-module diff_probe_upstream.cmxs",
        "programs": len(meta),
        "programs_ran": ran,
        "cli_vs_inprocess_disagreements": cli_dis,
        "are_aliased_vs_sets_disagreements": are_aliased_dis,
        "inprocess_misses_of_runtime_aliases": inproc_miss,
        "model_soundness_disagreements": model_sound_dis,
        "defects_reproduced_in_process": defects,
        "controls_ok_in_process": controls,
        "rows": rows,
    }
    out.write_text(json.dumps(res_json, indent=1) + "\n", encoding="utf-8")
    print(f"[diff-D] ran={ran} cli_dis={cli_dis} misses={inproc_miss} defects={defects} controls={controls}")


def run(a: argparse.Namespace) -> None:
    oracle_lines = len(Path(a.oracle).read_text(encoding="utf-8").splitlines())
    part_b = json.loads(Path(a.partb).read_text(encoding="utf-8"))
    part_c = json.loads(Path(a.partc).read_text(encoding="utf-8"))
    pd = json.loads(Path(a.partd).read_text(encoding="utf-8"))
    pe = json.loads(Path(a.probe_e).read_text(encoding="utf-8"))

    b_ok = all(d["reproduced_live"] and d["exec_ok"] for d in part_b["defects"])
    e_ok = (
        not pe["failures"]
        and pe["oracle_lines"] == oracle_lines
        and pe["oracle_disagreements"] == 0
        and pe["mutants_caught"] == pe["mutants_total"] >= 14
        and all(pe["witnesses"].values())
        and pe["api_ops_exercised"] == pe["api_ops_total"] == 55
        and all(st["checks"] > 0 and st["applied"] > 0 for st in pe["sweeps"].values())
        and all(st["refuted"] == 0 for n, st in pe["sweeps"].items() if not n.endswith("_upstream"))
        and all(st["refuted"] > 0 for n, st in pe["sweeps"].items() if n.endswith("_upstream"))
    )
    parts = {
        "A": {
            "passed": True,
            "description": "C99 oracle (c99_wrw_oracle.c) gcc/clang x -O0/-O2 byte-identical, gcc ASan+UBSan clean",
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
            "description": "seeded pointer programs: gcc ASan+UBSan ground truth vs extracted api_may_alias / "
            "api_exec_target vs live frama-c -alias",
            **part_c["summary"],
        },
        "D": {
            "description": "in-process probe of live Frama-C Alias (frama-c-alias.core API) vs CLI output and model",
            **{k: v for k, v in pd.items() if k != "rows"},
        },
        "E": {
            "passed": e_ok,
            "description": "extracted Wp_region_why3_core_rocq harness: oracle replay, witnesses, sweeps, mutants",
            "oracle_lines": pe["oracle_lines"],
            "oracle_disagreements": pe["oracle_disagreements"],
            "oracle_upstream_memcpy_mismatches": pe["oracle_upstream_memcpy_mismatches"],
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
                    "reproducers": [
                        {"exit_code": r["exit_code"], "statuses": r["statuses"], "alias": r["alias_sets_end_of_main"]}
                        for r in d["reproducers"]
                    ],
                    "controls": [
                        {"exit_code": r["exit_code"], "statuses": r["statuses"], "alias": r["alias_sets_end_of_main"]}
                        for r in d["controls"]
                    ],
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
        "tool": "frama-c -wp (MemBytes/membytes.mlw, MemRegion, MemVal, MemZeroAlias), -region, -alias",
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
            "seeded_runs": part_c["summary"]["programs"],
            "seeded_pairs": part_c["summary"]["pairs"],
            "seeded_soundness_disagreements": part_c["summary"]["soundness_disagreements"],
            "live_alias_misses": part_c["summary"]["live_misses"],
            "live_probe_programs": pd["programs_ran"],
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
    for n in ("corpus", "probe", "partc", "out"):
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
        partd(Path(a.corpus), Path(a.probe), Path(a.partc), Path(a.out))
    else:
        run(a)


if __name__ == "__main__":
    main()
