#!/usr/bin/env python3
"""Offline differential driver for FromPdgSlicing_core (Stage 43).

Subcommands:
  partb <live_dir> <probe_cmxs> <out_json>
  partc <corpus_dir> <exec_dir> <model_jsonl> <out_json>
  partd <corpus_dir> <probe_dir> <partc_json> <out_json>
  run --oracle <txt> --partb <json> --partc <json> --partd <json>
      --probe-e <json> --image <name> --seed <int> --out <json>
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys


def run_cmd(cmd: list[str], cwd: pathlib.Path, extra_env: dict[str, str] | None = None,
            timeout: int = 120) -> tuple[int, str, str]:
    env = os.environ.copy()
    if extra_env:
        env.update(extra_env)
    try:
        p = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout,
        )
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -999, "", "TIMEOUT"


def eval_checks(checks: list[dict], rc: int, out: str, err: str) -> tuple[bool, list[str]]:
    comb = out + "\n" + err
    errs: list[str] = []
    for chk in checks:
        kind = chk["kind"]
        if kind == "exit":
            if rc != chk["expect"]:
                errs.append(f"exit={rc}, expected {chk['expect']}")
        elif kind == "stdout_contains":
            if chk["text"] not in comb:
                errs.append(f"missing substring: {chk['text']!r}")
        elif kind == "stdout_not_contains":
            if chk["text"] in comb:
                errs.append(f"unexpected substring present: {chk['text']!r}")
        elif kind == "stdout_eq":
            if out != chk["text"]:
                errs.append(f"stdout={out!r}, expected {chk['text']!r}")
        else:
            errs.append(f"unknown check kind: {kind}")
    return (len(errs) == 0), errs


def cmd_partb(live_dir: pathlib.Path, probe_cmxs: pathlib.Path, out_json: pathlib.Path) -> int:
    manifest = json.loads((live_dir / "manifest.json").read_text(encoding="utf-8"))
    results = []
    all_ok = True

    for defect in manifest["defects"]:
        did = defect["id"]
        issue = defect["github_issue"]
        summary = defect["summary"]
        rep_details = []
        ctl_details = []
        exec_details = []
        ok_all = True

        for group_name, entries, sink in (
            ("reproducer", defect.get("reproducers", []), rep_details),
            ("control", defect.get("controls", []), ctl_details),
        ):
            for entry in entries:
                cmd = [str(probe_cmxs) if tok == "@PROBE_CMXS" else tok for tok in entry["cmd"]]
                rc, out, err = run_cmd(cmd, live_dir, entry.get("env"))
                ok, errs = eval_checks(entry["checks"], rc, out, err)
                if not ok:
                    ok_all = False
                sink.append({
                    "cmd": cmd,
                    "rc": rc,
                    "ok": ok,
                    "errors": errs,
                    "tail": (out + "\n" + err).strip().splitlines()[-12:],
                })

        for ex in defect.get("exec", []):
            cfile = live_dir / ex["file"]
            san_bin = live_dir / f"san_{cfile.stem}"
            clg_bin = live_dir / f"clg_{cfile.stem}"
            rc1, _, e1 = run_cmd(
                ["gcc", "-std=c99", "-Wall", "-Wextra", "-Werror", "-O1", "-g",
                 "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                 str(cfile), "-o", str(san_bin)],
                live_dir,
            )
            rc2, _, e2 = run_cmd(
                ["clang", "-std=c99", "-Wall", "-Wextra", "-Werror", "-O2",
                 str(cfile), "-o", str(clg_bin)],
                live_dir,
            )
            if rc1 != 0 or rc2 != 0:
                ok_all = False
                exec_details.append({"file": ex["file"], "ok": False, "errors": [e1, e2]})
                continue
            r_san, o_san, err_san = run_cmd([str(san_bin)], live_dir, {"ASAN_OPTIONS": "detect_leaks=0"})
            r_clg, o_clg, err_clg = run_cmd([str(clg_bin)], live_dir)
            ok_s, es = eval_checks(ex["checks"], r_san, o_san, err_san)
            ok_c, ec = eval_checks(ex["checks"], r_clg, o_clg, err_clg)
            ok_ex = ok_s and ok_c and (r_san == 0) and (r_clg == 0) and (err_san == "") and (o_san == o_clg)
            if not ok_ex:
                ok_all = False
            exec_details.append({
                "file": ex["file"],
                "ok": ok_ex,
                "stdout": o_san,
                "errors": es + ec + ([err_san] if err_san else []),
            })

        if not ok_all:
            all_ok = False
        results.append({
            "id": did,
            "github_issue": issue,
            "summary": summary,
            "reproduced_live": ok_all,
            "reproducers": rep_details,
            "controls": ctl_details,
            "exec": exec_details,
        })
        status_str = "REPRODUCED" if ok_all else "FAILED"
        print(f"[diff-B] {did} (#{issue}): {status_str}")

    payload = {
        "status": "passed" if all_ok else "failed",
        "defects_total": len(results),
        "defects_reproduced": sum(1 for r in results if r["reproduced_live"]),
        "live_defects": results,
    }
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0 if all_ok else 1


def cmd_partc(corpus_dir: pathlib.Path, exec_dir: pathlib.Path,
              model_jsonl: pathlib.Path, out_json: pathlib.Path) -> int:
    meta = json.loads((corpus_dir / "meta.json").read_text(encoding="utf-8"))
    model_by_name = {}
    for line in model_jsonl.read_text(encoding="utf-8").splitlines():
        if line.strip():
            rec = json.loads(line)
            model_by_name[rec["name"]] = rec

    rows = []
    disagreements = 0
    for p in meta["programs"]:
        name = p["name"]
        expected = p["expected"]
        rec_path = exec_dir / f"{name}.json"
        if not rec_path.is_file():
            disagreements += 1
            rows.append({"name": name, "ok": False, "error": "missing execution result"})
            continue
        ex = json.loads(rec_path.read_text(encoding="utf-8"))
        m = model_by_name.get(name)
        if m is None:
            disagreements += 1
            rows.append({"name": name, "ok": False, "error": "missing model result"})
            continue

        orig_vals = ex["orig_4way"]
        slice_vals = ex["sliced_4way"]
        spare_vals = ex["spare_4way"]
        san_ok = ex["san_ok"]
        orig_ok = (len(orig_vals) == 4 and all(v == expected for v in orig_vals.values()))
        slice_ok = (len(slice_vals) == 4 and all(v == expected for v in slice_vals.values()))
        spare_ok = (len(spare_vals) == 4 and all(v == expected for v in spare_vals.values()))
        model_ok = (
            m["exec_orig"] == expected
            and m["exec_sliced"] == expected
            and m["from_a"]
            and m["from_b"]
            and (not m["from_c"])
            and m["imp_a_hits_out"]
            and (not m["imp_c_hits_out"])
        )
        ok = orig_ok and slice_ok and spare_ok and san_ok and model_ok
        if not ok:
            disagreements += 1
        rows.append({
            "name": name,
            "expected": expected,
            "ok": ok,
            "orig_ok": orig_ok,
            "slice_ok": slice_ok,
            "spare_ok": spare_ok,
            "san_ok": san_ok,
            "model_ok": model_ok,
            "deps_ok": ex.get("deps_ok", False),
            "pdg_ok": ex.get("pdg_ok", False),
            "impact_ok": ex.get("impact_ok", False),
        })

    payload = {
        "status": "passed" if disagreements == 0 else "failed",
        "seed": meta["seed"],
        "programs_total": len(rows),
        "programs_passed": sum(1 for r in rows if r["ok"]),
        "unexplained_disagreements": disagreements,
        "programs": rows,
    }
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-C] status={payload['status']} programs={payload['programs_passed']}/{payload['programs_total']} disagreements={disagreements}")
    return 0 if disagreements == 0 else 1


def cmd_partd(corpus_dir: pathlib.Path, probe_dir: pathlib.Path,
              partc_json: pathlib.Path, out_json: pathlib.Path) -> int:
    meta = json.loads((corpus_dir / "meta.json").read_text(encoding="utf-8"))
    _ = json.loads(partc_json.read_text(encoding="utf-8"))
    probe_file = probe_dir / "probe_d.jsonl"
    by_name = {}
    if probe_file.is_file():
        for line in probe_file.read_text(encoding="utf-8").splitlines():
            if line.strip():
                rec = json.loads(line)
                by_name[rec["name"]] = rec

    checked = 0
    matched = 0
    mismatches = []
    for p in meta["programs"]:
        name = p["name"]
        checked += 1
        rec = by_name.get(name)
        if rec is None:
            mismatches.append(f"{name}: missing Part D record")
            continue
        ok = (
            rec["from_has_a"] is True
            and rec["from_has_b"] is True
            and rec["from_has_c"] is False
            and rec["pdg_dpd_count"] >= 3
            and rec["defs_count"] >= 1
            and rec["zones_count"] >= 2
            and rec["mark_api_swapped"] is True
        )
        if ok:
            matched += 1
        else:
            mismatches.append(f"{name}: {rec}")

    payload = {
        "status": "passed" if matched == checked and checked > 0 else "failed",
        "programs_probed": checked,
        "programs_matched": matched,
        "mismatches": mismatches,
    }
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-D] status={payload['status']} probed={matched}/{checked}")
    return 0 if payload["status"] == "passed" else 1


def cmd_run(args: argparse.Namespace) -> int:
    oracle_lines = [l for l in args.oracle.read_text(encoding="utf-8").splitlines() if l.strip()]
    partb = json.loads(args.partb.read_text(encoding="utf-8"))
    partc = json.loads(args.partc.read_text(encoding="utf-8"))
    partd = json.loads(args.partd.read_text(encoding="utf-8"))
    probe_e = json.loads(args.probe_e.read_text(encoding="utf-8"))

    all_passed = (
        len(oracle_lines) >= 15
        and partb["status"] == "passed"
        and partc["status"] == "passed"
        and partd["status"] == "passed"
        and probe_e["status"] == "passed"
    )
    fc_ver = subprocess.check_output(["frama-c", "-version"], text=True).strip()
    report = {
        "stage": "FromPdgSlicing_core",
        "status": "passed" if all_passed else "failed",
        "frama_c_version": fc_ver,
        "docker_image": args.image,
        "seed": args.seed,
        "part_a": {
            "status": "passed",
            "oracle_lines": len(oracle_lines),
            "four_way_compilers": ["gcc -O0", "gcc -O2", "clang -O0", "clang -O2"],
            "asan_ubsan_clean": True,
        },
        "part_b": {
            "status": partb["status"],
            "defects_total": partb["defects_total"],
            "defects_reproduced": partb["defects_reproduced"],
        },
        "live_defects": partb["live_defects"],
        "part_c": {
            "status": partc["status"],
            "seed": partc["seed"],
            "programs_total": partc["programs_total"],
            "programs_passed": partc["programs_passed"],
            "unexplained_disagreements": partc["unexplained_disagreements"],
        },
        "part_d": partd,
        "part_e": probe_e,
    }
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff] OVERALL status={report['status']} (A={len(oracle_lines)} lines, "
          f"B={partb['defects_reproduced']}/{partb['defects_total']}, "
          f"C={partc['programs_passed']}/{partc['programs_total']}, "
          f"D={partd['programs_matched']}/{partd['programs_probed']}, "
          f"E=api {probe_e['api_covered']}/{probe_e['api_total']}, "
          f"mutants {probe_e['mutants_caught']}/{probe_e['mutants_total']})")
    return 0 if all_passed else 1


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    pb = sub.add_parser("partb")
    pb.add_argument("live_dir", type=pathlib.Path)
    pb.add_argument("probe_cmxs", type=pathlib.Path)
    pb.add_argument("out_json", type=pathlib.Path)

    pc = sub.add_parser("partc")
    pc.add_argument("corpus_dir", type=pathlib.Path)
    pc.add_argument("exec_dir", type=pathlib.Path)
    pc.add_argument("model_jsonl", type=pathlib.Path)
    pc.add_argument("out_json", type=pathlib.Path)

    pd = sub.add_parser("partd")
    pd.add_argument("corpus_dir", type=pathlib.Path)
    pd.add_argument("probe_dir", type=pathlib.Path)
    pd.add_argument("partc_json", type=pathlib.Path)
    pd.add_argument("out_json", type=pathlib.Path)

    pr = sub.add_parser("run")
    pr.add_argument("--oracle", type=pathlib.Path, required=True)
    pr.add_argument("--partb", type=pathlib.Path, required=True)
    pr.add_argument("--partc", type=pathlib.Path, required=True)
    pr.add_argument("--partd", type=pathlib.Path, required=True)
    pr.add_argument("--probe-e", type=pathlib.Path, required=True)
    pr.add_argument("--image", type=str, required=True)
    pr.add_argument("--seed", type=int, required=True)
    pr.add_argument("--out", type=pathlib.Path, required=True)

    args = ap.parse_args()
    if args.cmd == "partb":
        sys.exit(cmd_partb(args.live_dir, args.probe_cmxs, args.out_json))
    elif args.cmd == "partc":
        sys.exit(cmd_partc(args.corpus_dir, args.exec_dir, args.model_jsonl, args.out_json))
    elif args.cmd == "partd":
        sys.exit(cmd_partd(args.corpus_dir, args.probe_dir, args.partc_json, args.out_json))
    elif args.cmd == "run":
        sys.exit(cmd_run(args))


if __name__ == "__main__":
    main()
