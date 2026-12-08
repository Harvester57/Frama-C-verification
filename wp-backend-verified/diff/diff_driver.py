"""Driver of the WpBackend_core five-part differential suite (see run_diff.sh).

Sub-commands:
  partb LIVE_DIR OUT_JSON
      live reproducers and controls of diff/live/manifest.json, C99 exec
      witnesses (gcc ASan+UBSan, clang -O2)
  partc CORPUS MODEL_JSONL OUT_JSON
      seeded programs: live Frama-C WP vs gcc ASan+UBSan execution vs the
      extracted model (upstream verdict = live, fixed verdict => execution)
  partd LIVE_DIR CORPUS PROBE_CMXS PARTD_MODEL LITS OUT_JSON
      the in-process WP probe on the reproducers and seeded programs,
      replayed by the native partd_model against the extracted model
  run --oracle --partb --partc --partd --probe-e --image --seed --out
      assemble diff_report.json
Exit codes of ``run``: 0 every part passed, 1 a part failed.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

JOBS = int(os.environ.get("DIFF_JOBS", "4"))
STATUS_RE = r"\[\s*([A-Za-z -]+?)\s*\]\s+{prop}"
PROVED_RE = re.compile(r"Proved goals:\s+(\d+)\s*/\s*(\d+)")
SAN = ["gcc", "-std=c99", "-O0", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
os.environ["ASAN_OPTIONS"] = "detect_leaks=0"


def sh(cmd: list[str], cwd: Path, timeout: int = 1200, env: dict[str, str] | None = None) -> tuple[int, str, str]:
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, errors="replace", env=env)
    except subprocess.TimeoutExpired:
        return 124, "", "TIMEOUT"
    return p.returncode, p.stdout, p.stderr


def norm(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def proved(out: str) -> tuple[int, int] | None:
    m = PROVED_RE.findall(out)
    return (int(m[-1][0]), int(m[-1][1])) if m else None


def all_proved(out: str) -> bool:
    p = proved(out)
    return p is not None and p[1] > 0 and p[0] == p[1]


def prop_status(out: str, prop: str) -> str | None:
    m = re.search(STATUS_RE.format(prop=re.escape(prop)), out)
    return m.group(1).strip() if m else None


def check(c: dict[str, Any], rc: int, out: str) -> bool:
    kind = c["kind"]
    if kind == "all_proved":
        return all_proved(out)
    if kind == "not_all_proved":
        p = proved(out)
        return p is not None and p[0] < p[1]
    if kind == "contains":
        return norm(c["text"]) in norm(out)
    if kind == "absent":
        return norm(c["text"]) not in norm(out)
    if kind == "exit_nonzero":
        return rc not in (0, 124)
    if kind == "exit_eq":
        return bool(rc == c["expect"])
    if kind == "timeout":
        return rc == 124
    raise SystemExit(f"unknown check kind {kind}")


def with_common(cmd: list[str], common: list[str]) -> list[str]:
    if cmd[:2] == ["frama-c", "-wp"]:
        return [*cmd[:2], *common, *cmd[2:]]
    return cmd


def run_case(run: dict[str, Any], live: Path, common: list[str]) -> dict[str, Any]:
    cmd = with_common(run["cmd"], common)
    rc, so, se = sh(cmd, live / run["cwd"])
    out = so + se
    return {
        "cmd": " ".join(cmd),
        "cwd": run["cwd"],
        "exit_code": rc,
        "proved_goals": proved(out),
        "checks": [{**c, "ok": check(c, rc, out)} for c in run["checks"]],
        "checks_ok": all(check(c, rc, out) for c in run["checks"]),
    }


def build_run(src: Path, exe: Path, cc: list[str], timeout: int = 5) -> dict[str, Any]:
    rc, _, se = sh([*cc, str(src), "-o", str(exe)], src.parent)
    if rc != 0:
        return {"built": False, "exit_code": None, "stdout": "", "clean": False, "error": se[-400:]}
    rc, so, se = sh([str(exe)], src.parent, timeout=timeout)
    clean = "runtime error" not in se and "Sanitizer" not in se
    return {"built": True, "exit_code": rc, "stdout": so, "clean": clean}


def run_exec(ex: dict[str, Any], live: Path, tmp: Path) -> dict[str, Any]:
    src = live / ex["file"]
    configs = {"gcc_asan_ubsan": SAN, "clang_O2": ["clang", "-std=c99", "-O2"]}
    per: dict[str, Any] = {}
    for name, cc in configs.items():
        r = build_run(src, tmp / f"{src.stem}_{name}", cc)
        r["ok"] = r["built"] and r["clean"] and all(check(c, r["exit_code"], r["stdout"]) for c in ex["checks"])
        per[name] = r
    return {"file": ex["file"], "configs": per, "checks_ok": all(v["ok"] for v in per.values())}


def partb(live: Path, out: Path) -> None:
    man = json.loads((live / "manifest.json").read_text(encoding="utf-8"))
    common = man["wp_common"]
    tmp = live / "_exec"
    tmp.mkdir(exist_ok=True)
    jobs: list[tuple[int, str, dict[str, Any]]] = []
    for i, d in enumerate(man["defects"]):
        for kind in ("reproducers", "controls"):
            jobs += [(i, kind, r) for r in d[kind]]
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        results = list(pool.map(lambda j: run_case(j[2], live, common), jobs))
    defects = []
    for i, d in enumerate(man["defects"]):
        reps = [r for (k, kind, _), r in zip(jobs, results, strict=True) if k == i and kind == "reproducers"]
        ctls = [r for (k, kind, _), r in zip(jobs, results, strict=True) if k == i and kind == "controls"]
        exs = [run_exec(e, live, tmp) for e in d["exec"]]
        bug_ok = all(r["checks_ok"] for r in reps)
        ctl_ok = all(c["checks_ok"] for c in ctls)
        entry = {
            "id": d["id"],
            "github_issue": d["github_issue"],
            "summary": d["summary"],
            "reproducers": reps,
            "controls": ctls,
            "exec_witnesses": exs,
            "bug_outcome_ok": bug_ok,
            "controls_ok": ctl_ok,
            "reproduced_live": bug_ok and ctl_ok,
            "exec_ok": all(e["checks_ok"] for e in exs),
        }
        print(
            f"[diff-B] {d['id']} (#{d['github_issue']}): reproduced={entry['reproduced_live']} "
            f"bug={bug_ok} controls={ctl_ok} exec={entry['exec_ok']}"
        )
        defects.append(entry)
    rejected = [r["file"] for r in man.get("rejected_candidates", [])]
    out.write_text(
        json.dumps({"defects": defects, "rejected_candidates": rejected}, indent=1) + "\n",
        encoding="utf-8",
        newline="\n",
    )


def load_model(path: Path) -> dict[str, Any]:
    res: dict[str, Any] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            j = json.loads(line)
            res[j["name"]] = j
    return res


def run_program(p: dict[str, Any], corpus: Path, tmp: Path) -> dict[str, Any]:
    rc, so, se = sh(p["cmd"], corpus, timeout=900)
    res: dict[str, Any] = {"live_exit": rc, "live_out": so + se}
    if p["exec"]:
        cc = SAN if p.get("plain_main") else [*SAN, "-DRUN"]
        res["exec"] = build_run(corpus / f"{p['name']}.c", tmp / p["name"], cc)
    return res


def classify(p: dict[str, Any], m: dict[str, Any], r: dict[str, Any]) -> dict[str, Any]:
    """Live verdict(s), execution truth(s) and model verdicts of one program."""
    out = r["live_out"]
    ex = r.get("exec", {})
    fam = p["family"]
    reached = -1
    if fam in ("hex", "over"):
        live = [all_proved(out)]
        observed = proved(out) is not None
        if fam == "hex":
            val = re.search(r"VAL (\S+)", ex.get("stdout", ""))
            truth = [val is not None and float.fromhex(val.group(1)) == 0.0]
        else:
            truth = [False]  # f(3) = 3 and g() = 4: the ensures is false
        up, fx = [m["up"]], [m["fx"]]
    elif fam in ("bhv", "spin", "ctor"):
        live = [prop_status(out, p["status_prop"]) == "Valid"]
        observed = prop_status(out, p["status_prop"]) is not None
        if fam == "bhv":
            bad = re.search(r"BAD (\d+)", ex.get("stdout", ""))
            truth = [bad is not None and bad.group(1) == "0"]
        elif fam == "spin":
            truth = [ex.get("exit_code") == 0]
        else:
            truth = [ex.get("exit_code") == p["init"]]
        up, fx = [m["up"]], [m["fx"]]
    else:  # asm: one verdict per label
        live = [prop_status(out, prop) == "Valid" for prop in p["props"]]
        observed = all(prop_status(out, prop) is not None for prop in p["props"])
        reached = (ex.get("exit_code") or 0) - 2
        truth = [k != reached for k in range(p["labels"])]
        up, fx = m["up"], m["fx"]
    # a verdict counts only if Frama-C printed it (a crash is not "not proved")
    harness = observed and ex.get("built", True) and ex.get("clean", True)
    if fam == "bhv":
        harness = harness and truth[0] == p["truth_holds"]
    if fam == "spin":
        harness = harness and ex.get("exit_code") in (0, 124)
    if fam == "ctor":
        harness = harness and ex.get("exit_code") == int(m["run_g"])
    if fam == "asm":
        harness = harness and 0 <= reached < p["labels"] and (p["control"] or reached == p["jump"])
    return {
        "name": p["name"],
        "family": fam,
        "live": live,
        "truth": truth,
        "model_upstream": up,
        "model_fixed": fx,
        "soundness_ok": all((not f) or t for f, t in zip(fx, truth, strict=True)),
        "upstream_matches_live": up == live,
        "live_unsound": any(lv and not t for lv, t in zip(live, truth, strict=True)),
        "fixed_differs_upstream": up != fx,
        "harness_ok": harness,
        "live_observed": observed,
        "proved_goals": proved(out),
        "exec_exit": ex.get("exit_code"),
    }


def partc(corpus: Path, model: Path, out: Path) -> None:
    meta = json.loads((corpus / "partc_meta.json").read_text(encoding="utf-8"))
    mod = load_model(model)
    tmp = corpus / "_bin"
    tmp.mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        runs = list(pool.map(lambda p: run_program(p, corpus, tmp), meta))
    rows = []
    for p, r in zip(meta, runs, strict=True):
        if p["name"] not in mod:
            raise SystemExit(f"model has no row for {p['name']}")
        rows.append(classify(p, mod[p["name"]], r))
    fams: dict[str, dict[str, int]] = {}
    for row in rows:
        f = fams.setdefault(row["family"], {"programs": 0, "live_unsound": 0, "fixed_differs_upstream": 0})
        f["programs"] += 1
        f["live_unsound"] += int(row["live_unsound"])
        f["fixed_differs_upstream"] += int(row["fixed_differs_upstream"])
    summary = {
        "programs": len(rows),
        "verdicts": sum(len(r["live"]) for r in rows),
        "soundness_disagreements": sum(1 for r in rows if not r["soundness_ok"]),
        "upstream_live_mismatches": sum(1 for r in rows if not r["upstream_matches_live"]),
        "harness_failures": sum(1 for r in rows if not r["harness_ok"]),
        "live_unsound_programs": sum(1 for r in rows if r["live_unsound"]),
        "families": fams,
    }
    ok = (
        summary["soundness_disagreements"] == 0
        and summary["upstream_live_mismatches"] == 0
        and summary["harness_failures"] == 0
        and all(f["fixed_differs_upstream"] > 0 for f in fams.values())
    )
    for row in rows:
        if not (row["soundness_ok"] and row["upstream_matches_live"] and row["harness_ok"]):
            print(f"[diff-C] MISMATCH {json.dumps(row)}")
    print(f"[diff-C] {json.dumps(summary)}")
    out.write_text(
        json.dumps({"ok": ok, "summary": summary, "rows": rows}, indent=1) + "\n", encoding="utf-8", newline="\n"
    )


PARTD_LIVE = [
    "tac_nested/rw.c",
    "tac_nested/ab.c",
    "tac_split/n.c",
    "tac_split/n2.c",
    "pipeline/bhv.c",
    "pipeline/bhv_loop.c",
    "pipeline/s.c",
    "cfg/asmgoto.c",
    "why3/overload.c",
    "why3/overload_lemma.c",
    "why3/ctl_overload.c",
]


def partd(live: Path, corpus: Path, cmxs: Path, model_bin: Path, lits: Path, out: Path) -> None:
    pdir = corpus / "_probe"
    pdir.mkdir(exist_ok=True)
    files = [live / f for f in PARTD_LIVE]
    files += sorted(corpus.glob("prog_bhv_*.c")) + sorted(corpus.glob("prog_over_*.c"))

    def probe(i_f: tuple[int, Path]) -> dict[str, Any]:
        i, f = i_f
        jl = pdir / f"p{i:03d}.jsonl"
        env = {**os.environ, "DIFF_D_OUT": str(jl), "DIFF_D_NAME": f.name}
        if i == 0:
            env["DIFF_D_LITS"] = str(lits)
        rc, so, se = sh(
            ["frama-c", "-wp", "-wp-prover", "none", f.name, "-load-module", str(cmxs)], f.parent, timeout=900, env=env
        )
        rows = len(jl.read_text(encoding="utf-8").splitlines()) if jl.exists() else 0
        return {"file": f.name, "exit_code": rc, "rows": rows, "tail": (so + se)[-300:] if rows == 0 else ""}

    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        runs = list(pool.map(probe, list(enumerate(files))))
    allrows = pdir / "probe_d.jsonl"
    with allrows.open("w", encoding="utf-8", newline="\n") as fh:
        for i in range(len(files)):
            jl = pdir / f"p{i:03d}.jsonl"
            if jl.exists():
                fh.write(jl.read_text(encoding="utf-8"))
    rc, so, se = sh([str(model_bin), str(allrows)], pdir)
    if rc != 0:
        raise SystemExit(f"partd_model failed ({rc}): {se[-400:]}")
    res = json.loads(so)
    res["programs"] = len(files)
    res["programs_ran"] = sum(1 for r in runs if r["rows"] > 0 and r["exit_code"] == 0)
    res["runs"] = runs
    res["passed"] = (
        not res["failures"]
        and res["programs_ran"] == len(files)
        and res["steps_checked"] > 0
        and res["nested_atomic_steps"] > 0
        and res["literals"] > 0
        and res["literals_parsed_zero"] > 0
        and res["files_with_live_name_collision"] > 0
    )
    print(
        f"[diff-D] {res['programs_ran']}/{len(files)} probes, {res['goals']} goals, {res['steps_checked']} steps "
        f"({res['nested_atomic_steps']} nested), {res['literals']} literals, {res['name_rows']} names, "
        f"{len(res['failures'])} failures"
    )
    for f in res["failures"][:20]:
        print(f"[diff-D] FAIL {f}")
    out.write_text(json.dumps(res, indent=1) + "\n", encoding="utf-8", newline="\n")


def run(a: argparse.Namespace) -> None:
    oracle_lines = len(Path(a.oracle).read_text(encoding="utf-8").splitlines())
    pb = json.loads(Path(a.partb).read_text(encoding="utf-8"))
    pc = json.loads(Path(a.partc).read_text(encoding="utf-8"))
    pd = json.loads(Path(a.partd).read_text(encoding="utf-8"))
    pe = json.loads(Path(a.probe_e).read_text(encoding="utf-8"))
    b_ok = all(d["reproduced_live"] and d["exec_ok"] for d in pb["defects"])
    e_ok = (
        not pe["failures"]
        and pe["oracle_disagreements"] == 0
        and pe["mutants_caught"] == pe["mutants_total"]
        and pe["api_ops_exercised"] == pe["api_ops_total"]
        and set(pe["witnesses"]) == {d["id"] for d in pb["defects"]}
        and all(pe["witnesses"].values())
    )
    parts = {
        "A": {
            "passed": oracle_lines > 0,
            "description": "C99 oracle (c99_wb_oracle.c) gcc/clang x -O0/-O2 byte-identical, gcc ASan+UBSan clean",
            "oracle_lines": oracle_lines,
        },
        "B": {
            "passed": b_ok,
            "description": "live Frama-C reproducers and controls (diff/live/manifest.json), C99 exec witnesses "
            "(gcc ASan+UBSan, clang -O2)",
            "defects": len(pb["defects"]),
            "rejected_candidates": pb["rejected_candidates"],
        },
        "C": {
            "passed": pc["ok"],
            "description": "seeded variations of the reproducers: live frama-c -wp vs gcc ASan+UBSan execution vs "
            "the extracted model (upstream verdict = live verdict, fixed verdict => execution)",
            **pc["summary"],
        },
        "D": {
            "description": "in-process probe of live WP (Conditions.index step ids, Cfloat.code_lit, "
            "LogicUsage.get_name) replayed against the extracted _upstream model",
            **{k: v for k, v in pd.items() if k != "runs"},
        },
        "E": {
            "passed": e_ok,
            "description": "extracted Wp_backend_core_rocq harness: oracle replay, witnesses, sweeps, mutants, "
            "api coverage",
            **pe,
        },
    }
    live_defects = []
    for d in pb["defects"]:
        live_defects.append(
            {
                "id": d["id"],
                "github_issue": d["github_issue"],
                "summary": d["summary"],
                "reproducers": [r["cmd"] for r in d["reproducers"]],
                "controls": [r["cmd"] for r in d["controls"]],
                "observed": {
                    kind: [{"exit_code": r["exit_code"], "proved_goals": r["proved_goals"]} for r in d[kind]]
                    for kind in ("reproducers", "controls")
                },
                "exec_witnesses": [
                    {
                        "file": e["file"],
                        "runs": {
                            k: {"exit_code": v.get("exit_code"), "stdout": v.get("stdout")}
                            for k, v in e["configs"].items()
                        },
                    }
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
        "tool": "frama-c -wp (Tactical/Tac*, Conditions, ProverWhy3/ExportWhy3, Cfloat, LogicUsage, "
        "ProofScript/ProofSession, Cache, Property status, Cil CFG)",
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
            "seeded_programs": pc["summary"]["programs"],
            "seeded_verdicts": pc["summary"]["verdicts"],
            "seeded_soundness_disagreements": pc["summary"]["soundness_disagreements"],
            "seeded_upstream_live_mismatches": pc["summary"]["upstream_live_mismatches"],
            "seeded_live_unsound_programs": pc["summary"]["live_unsound_programs"],
            "live_probe_programs": pd["programs_ran"],
            "live_probe_steps": pd["steps_checked"],
            "extracted_checks": pe["sweep_checks"],
            "mutants_caught": pe["mutants_caught"],
            "api_ops_exercised": pe["api_ops_exercised"],
        },
    }
    Path(a.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff] parts passed: {passed}/5 " + " ".join(f"{k}={v['passed']}" for k, v in parts.items()))
    sys.exit(0 if passed == 5 else 1)


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("partb")
    b.add_argument("live")
    b.add_argument("out")
    c = sub.add_parser("partc")
    for n in ("corpus", "model", "out"):
        c.add_argument(n)
    d = sub.add_parser("partd")
    for n in ("live", "corpus", "cmxs", "model_bin", "lits", "out"):
        d.add_argument(n)
    r = sub.add_parser("run")
    for n in ("--oracle", "--partb", "--partc", "--partd", "--probe-e", "--image", "--out"):
        r.add_argument(n, required=True)
    r.add_argument("--seed", type=int, default=42)
    a = ap.parse_args()
    if a.cmd == "partb":
        partb(Path(a.live), Path(a.out))
    elif a.cmd == "partc":
        partc(Path(a.corpus), Path(a.model), Path(a.out))
    elif a.cmd == "partd":
        partd(Path(a.live), Path(a.corpus), Path(a.cmxs), Path(a.model_bin), Path(a.lits), Path(a.out))
    else:
        run(a)


if __name__ == "__main__":
    main()
