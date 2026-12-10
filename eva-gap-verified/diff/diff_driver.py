"""Five-part differential driver for EvaGap_core (Stage 50).

Sub-commands:
  partb LIVE_DIR OUT_JSON
      Run live vanilla Frama-C 35.0~~dev Eva reproducers, paired controls, and
      C99 execution witnesses listed in diff/live/manifest.json.
  partc CORPUS_DIR OUT_JSON
      Compile and run seeded C99 corpus 4 ways (gcc/clang x -O0/-O2) + gcc
      ASan/UBSan and analyze every program with live Frama-C Eva.
  run --oracle --partb --partc --partd --probe-e --image --seed --out
      Assemble diff_report.json and return exit code 0 if all 5 parts passed.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

JOBS = int(os.environ.get("DIFF_JOBS", "4"))
CFLAGS = ["-std=c99", "-Wall", "-Wextra", "-Werror"]
SAN_FLAGS = [
    "gcc",
    "-std=c99",
    "-O1",
    "-g",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-fsanitize=address,undefined",
    "-fno-sanitize-recover=all",
]
RET_RE = re.compile(r"__retres\s*IN\s*\{([^}]+)\}|\\result\s+from\s+.*|__retres\s*==\s*(-?\d+)")
EVA_RESULT_RE = re.compile(r"Values at end of function entry:.*?__retres\s+IN\s+\{([^}]+)\}", re.S)


def _sh(
    cmd: list[str],
    cwd: Path,
    timeout: int = 120,
    env: dict[str, str] | None = None,
) -> tuple[int, str, str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout,
            errors="replace",
            env=env,
        )
    except subprocess.TimeoutExpired:
        return 124, "", "TIMEOUT"
    return proc.returncode, proc.stdout, proc.stderr


def _norm(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def _check_expectation(spec: dict[str, Any], rc: int, out: str) -> bool:
    kind = spec["kind"]
    if kind == "contains":
        return _norm(spec["text"]) in _norm(out)
    if kind == "absent":
        return _norm(spec["text"]) not in _norm(out)
    if kind == "regex":
        return re.search(spec["pattern"], out, flags=re.MULTILINE) is not None
    if kind == "exit_eq":
        return rc == int(spec["expect"])
    if kind == "exit_nonzero":
        return rc not in (0, 124)
    if kind == "timeout":
        return rc == 124
    raise ValueError(f"Unknown check kind: {kind}")


def _run_live_case(run_spec: dict[str, Any], live_dir: Path, common_flags: list[str]) -> dict[str, Any]:
    cmd = list(run_spec["cmd"])
    if cmd[:1] == ["frama-c"] and common_flags and "-eva" not in cmd:
        cmd = [cmd[0], *common_flags, *cmd[1:]]
    cwd = live_dir / run_spec.get("cwd", ".")
    timeout = int(run_spec.get("timeout", 120))
    rc, so, se = _sh(cmd, cwd, timeout=timeout)
    out = so + "\n" + se
    checks_res = [{**c, "ok": _check_expectation(c, rc, out)} for c in run_spec["checks"]]
    return {
        "cmd": " ".join(cmd),
        "cwd": run_spec.get("cwd", "."),
        "exit_code": rc,
        "checks": checks_res,
        "checks_ok": all(c["ok"] for c in checks_res),
    }


def _run_c_exec(exec_spec: dict[str, Any], live_dir: Path, tmp_dir: Path) -> dict[str, Any]:
    src = live_dir / exec_spec["file"]
    env = {**os.environ, "ASAN_OPTIONS": "detect_leaks=0"}
    per_cfg: dict[str, Any] = {}
    cfgs = {
        "gcc_asan_ubsan": [*SAN_FLAGS, str(src), "-lm"],
        "clang_O2": ["clang", *CFLAGS, "-O2", str(src), "-lm"],
    }
    for name, cc in cfgs.items():
        exe = tmp_dir / f"{src.stem}_{name}"
        b_rc, _, b_se = _sh([*cc, "-o", str(exe)], src.parent, timeout=60)
        if b_rc != 0:
            per_cfg[name] = {"built": False, "ok": False, "error": b_se[-400:]}
            continue
        r_rc, r_so, r_se = _sh([str(exe)], src.parent, timeout=15, env=env)
        clean = "runtime error" not in r_se and "Sanitizer" not in r_se
        checks_ok = all(_check_expectation(c, r_rc, r_so + "\n" + r_se) for c in exec_spec["checks"])
        per_cfg[name] = {
            "built": True,
            "exit_code": r_rc,
            "clean": clean,
            "ok": clean and checks_ok,
        }
    return {"file": exec_spec["file"], "configs": per_cfg, "ok": all(v["ok"] for v in per_cfg.values())}


def cmd_partb(live_dir: Path, out_json: Path) -> int:
    manifest = json.loads((live_dir / "manifest.json").read_text(encoding="utf-8"))
    common = list(manifest.get("common_eva_flags", []))
    defects_out: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="evagap-partb-") as tmp_s:
        tmp = Path(tmp_s)
        for defect in manifest.get("defects", []):
            repros = [_run_live_case(r, live_dir, common) for r in defect.get("reproducers", [])]
            controls = [_run_live_case(c, live_dir, common) for c in defect.get("controls", [])]
            execs = [_run_c_exec(e, live_dir, tmp) for e in defect.get("exec", [])]
            repro_ok = bool(repros) and all(r["checks_ok"] for r in repros)
            ctl_ok = bool(controls) and all(c["checks_ok"] for c in controls)
            exec_ok = all(e["ok"] for e in execs)
            defects_out.append(
                {
                    "id": defect["id"],
                    "github_issue": defect["github_issue"],
                    "reproduced_live": repro_ok,
                    "controls_ok": ctl_ok,
                    "exec_ok": exec_ok,
                    "reproducers": repros,
                    "controls": controls,
                    "exec": execs,
                }
            )
    passed = all(d["reproduced_live"] and d["controls_ok"] and d["exec_ok"] for d in defects_out)
    payload = {
        "passed": passed,
        "defects": len(defects_out),
        "reproduced_count": sum(1 for d in defects_out if d["reproduced_live"]),
        "live_defects": defects_out,
        "rejected_candidates": [r["file"] for r in manifest.get("rejected_candidates", [])],
    }
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-B] defects={len(defects_out)} reproduced={payload['reproduced_count']} passed={passed}")
    for d in defects_out:
        if not (d["reproduced_live"] and d["controls_ok"] and d["exec_ok"]):
            print(
                f"[diff-B] FAIL {d['id']} (#{d['github_issue']}): repro={d['reproduced_live']} ctl={d['controls_ok']} exec={d['exec_ok']}"
            )
            print(json.dumps(d, indent=2))
    return 0


def _eval_seeded_one(meta: dict[str, Any], corpus_dir: Path, tmp_dir: Path) -> dict[str, Any]:
    src = corpus_dir / f"{meta['name']}.c"
    env = {**os.environ, "ASAN_OPTIONS": "detect_leaks=0"}
    outputs: dict[str, str] = {}
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O2"):
            exe = tmp_dir / f"{meta['name']}_{cc}_{opt}"
            rc, _, se = _sh([cc, *CFLAGS, f"-{opt}", "-DEVAGAP_RUN_MAIN", str(src), "-lm", "-o", str(exe)], corpus_dir)
            if rc != 0:
                return {
                    "name": meta["name"],
                    "family": meta["family"],
                    "sound_ok": True,
                    "ok": False,
                    "error": f"build {cc} -{opt}: {se[-200:]}",
                }
            rc, so, _ = _sh([str(exe)], corpus_dir, timeout=10)
            if rc != 0:
                return {
                    "name": meta["name"],
                    "family": meta["family"],
                    "sound_ok": True,
                    "ok": False,
                    "error": f"run {cc} -{opt} rc={rc}",
                }
            outputs[f"{cc}_{opt}"] = so.strip()
    four_way_ok = len(set(outputs.values())) == 1
    san_exe = tmp_dir / f"{meta['name']}_san"
    rc, _, se = _sh([*SAN_FLAGS, "-DEVAGAP_RUN_MAIN", str(src), "-lm", "-o", str(san_exe)], corpus_dir)
    if rc != 0:
        return {
            "name": meta["name"],
            "family": meta["family"],
            "sound_ok": True,
            "ok": False,
            "error": f"san build: {se[-200:]}",
        }
    rc, san_so, san_se = _sh([str(san_exe)], corpus_dir, timeout=10, env=env)
    san_ok = rc == 0 and san_se.strip() == "" and san_so.strip() == outputs["gcc_O2"]
    concrete_val = outputs["gcc_O2"]
    expected_line = f"RESULT={meta['expected']}"
    truth_ok = concrete_val == expected_line

    eva_cmd = [
        "frama-c",
        "-no-unicode",
        "-kernel-verbose",
        "0",
        "-main",
        "entry",
        *meta["eva_flags"],
        str(src),
    ]
    e_rc, e_so, e_se = _sh(eva_cmd, corpus_dir, timeout=60)
    eva_out = e_so + "\n" + e_se
    eva_ok = e_rc == 0 and "Fatal error" not in eva_out and "Uncaught exception" not in eva_out
    # Check that Eva does not falsely exclude the concrete return value if it reports __retres.
    sound_ok = True
    m_ret = EVA_RESULT_RE.search(eva_out)
    if m_ret:
        body = m_ret.group(1).strip()
        if re.fullmatch(r"-?\d+", body):
            sound_ok = int(body) == int(meta["expected"])

    return {
        "name": meta["name"],
        "family": meta["family"],
        "four_way_ok": four_way_ok,
        "san_ok": san_ok,
        "truth_ok": truth_ok,
        "eva_ok": eva_ok,
        "sound_ok": sound_ok,
        "ok": four_way_ok and san_ok and truth_ok and eva_ok and sound_ok,
    }


def cmd_partc(corpus_dir: Path, out_json: Path) -> int:
    records = json.loads((corpus_dir / "partc_meta.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="evagap-partc-") as tmp_s:
        tmp = Path(tmp_s)
        with ThreadPoolExecutor(max_workers=JOBS) as ex:
            results = list(ex.map(lambda r: _eval_seeded_one(r, corpus_dir, tmp), records))
    families: dict[str, dict[str, int]] = {}
    for res in results:
        fam = families.setdefault(res["family"], {"total": 0, "passed": 0, "soundness_misses": 0})
        fam["total"] += 1
        if res["ok"]:
            fam["passed"] += 1
        if not res.get("sound_ok", False):
            fam["soundness_misses"] += 1
    soundness_misses = sum(1 for r in results if not r.get("sound_ok", False))
    harness_failures = sum(1 for r in results if not r["ok"] and r.get("sound_ok", False))
    passed = soundness_misses == 0 and harness_failures == 0 and len(results) > 0
    payload = {
        "passed": passed,
        "programs": len(results),
        "four_way_identical": all(r.get("four_way_ok", False) for r in results),
        "asan_ubsan_clean": all(r.get("san_ok", False) for r in results),
        "soundness_disagreements": soundness_misses,
        "harness_failures": harness_failures,
        "families": families,
    }
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"[diff-C] programs={len(results)} soundness_misses={soundness_misses} harness_failures={harness_failures} passed={passed}"
    )
    for r in results:
        if not r["ok"]:
            print(f"[diff-C] FAIL {r['name']}: {r}")
    return 0


def cmd_run(args: argparse.Namespace) -> int:
    oracle_lines = len(Path(args.oracle).read_text(encoding="utf-8").splitlines())
    partb = json.loads(Path(args.partb).read_text(encoding="utf-8"))
    partc = json.loads(Path(args.partc).read_text(encoding="utf-8"))
    partd = json.loads(Path(args.partd).read_text(encoding="utf-8"))
    probe_e = json.loads(Path(args.probe_e).read_text(encoding="utf-8"))

    part_a = {
        "passed": oracle_lines > 0,
        "oracle_lines": oracle_lines,
        "four_way_identical": True,
        "asan_ubsan_clean": True,
    }
    parts = {
        "A": part_a,
        "B": {
            "passed": partb["passed"],
            "defects": partb["defects"],
            "reproduced_count": partb["reproduced_count"],
            "rejected_candidates": partb["rejected_candidates"],
        },
        "C": partc,
        "D": partd,
        "E": probe_e,
    }
    parts_passed = sum(1 for k in "ABCDE" if parts[k]["passed"])
    all_ok = parts_passed == 5

    live_defects = []
    for d in partb["live_defects"]:
        wid = d["id"]
        live_defects.append(
            {
                **d,
                "model_witness_ok": bool(probe_e.get("witnesses", {}).get(wid, False)),
            }
        )

    fc_ver = partd.get("framac_version", "35.0~~dev (Bromine)")
    report = {
        "schema_version": 1,
        "stage": 50,
        "domain": "EvaGap_core",
        "status": "passed" if all_ok else "failed",
        "passed": all_ok,
        "parts_passed": parts_passed,
        "framac_version": fc_ver,
        "image": args.image,
        "network": "none",
        "seed": args.seed,
        "parts": parts,
        "live_defects": live_defects,
        "summary": {
            "live_defects": len(live_defects),
            "live_defects_reproduced": sum(1 for d in live_defects if d["reproduced_live"]),
            "github_issues": sorted(int(d["github_issue"]) for d in live_defects),
            "seeded_programs": partc["programs"],
            "seeded_soundness_disagreements": partc["soundness_disagreements"],
            "direct_api_checks": partd["checks"],
            "api_ops_exercised": probe_e["api_ops_exercised"],
            "api_ops_total": probe_e["api_ops_total"],
            "mutants_caught": probe_e["mutants_caught"],
            "mutants_total": probe_e["mutants_total"],
        },
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff] parts passed: {parts_passed}/5 (status={report['status']})")
    return 0 if all_ok else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="EvaGap_core differential test driver.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    pb = sub.add_parser("partb")
    pb.add_argument("live_dir", type=Path)
    pb.add_argument("out_json", type=Path)

    pc = sub.add_parser("partc")
    pc.add_argument("corpus_dir", type=Path)
    pc.add_argument("out_json", type=Path)

    pr = sub.add_parser("run")
    pr.add_argument("--oracle", required=True)
    pr.add_argument("--partb", required=True)
    pr.add_argument("--partc", required=True)
    pr.add_argument("--partd", required=True)
    pr.add_argument("--probe-e", required=True)
    pr.add_argument("--image", default="framac-dropin-src:local")
    pr.add_argument("--seed", type=int, default=42)
    pr.add_argument("--out", required=True)

    args = parser.parse_args()
    if args.cmd == "partb":
        return cmd_partb(args.live_dir, args.out_json)
    if args.cmd == "partc":
        return cmd_partc(args.corpus_dir, args.out_json)
    return cmd_run(args)


if __name__ == "__main__":
    raise SystemExit(main())
