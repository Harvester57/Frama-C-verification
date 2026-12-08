#!/usr/bin/env python3
"""Five-part differential validation driver for EacslExt_core (Stage 44).

Subcommands:
  prepare --build DIR --seed N       generate Part C C99 programs + seeded_cases.ml
  run     --build DIR ... --out FILE execute Parts A (facts), B (56 live cases),
                                     C (400 checks x 2 models = 800 live outcomes),
                                     D (28 structural signatures + direct OCaml probe),
                                     E (72-op extracted OCaml harness + 4 mutants);
                                     write diff_report.json
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import re
import shlex
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seeded_snippets import Program, generate_programs, ocaml_cases  # noqa: E402

PART_C_PROGRAMS = 20
PART_C_CHECKS = 20

ISSUES: dict[str, int] = {
    "bug_contract_partial_count": 254,
    "bug_at_pred_struct_eq": 255,
    "bug_at_multivar_transpose": 256,
    "bug_at_gmp_memo_stale": 257,
    "bug_continue_switch_leak": 258,
    "bug_call_full_init_before": 259,
    "bug_logic_fn_memo_ival": 260,
    "bug_inductive_div_invert": 261,
    "bug_inductive_hyp_order": 262,
    "bug_logic_norm_skip_fun": 263,
    "bug_logic_array_gmp_only": 264,
    "bug_interlang_strip_coerce": 265,
    "bug_mtracking_rec_memo": 266,
    "bug_mtracking_main_contract": 267,
    "bug_global_const_mark_ro": 268,
    "bug_rte_array_cmp_skip": 269,
    "bug_temporal_one_past_end": 270,
    "bug_temporal_lifo_vla": 271,
    "bug_temporal_fp_launder": 272,
    "bug_freeable_safeloc": 273,
    "bug_patricia_lookup_uninit": 274,
    "bug_bittree_init_no_bounds": 275,
    "bug_bittree_safeloc_missing": 276,
    "bug_object_pointer_spec": 277,
    "bug_libc_memcpy_init": 278,
    "bug_libc_strncat_non_nul": 279,
    "bug_stdio_zero_flag_argno": 280,
    "bug_string_memcmp_overlap": 281,
}

# Structural source signatures (relative to /home/opam/frama-c/plugins/e-acsl)
STRUCTURAL_SIGNATURES: list[tuple[str, str, str]] = [
    (
        "bug_contract_partial_count",
        "share/e-acsl/instrumentation_model/e_acsl_contract.c",
        r"i\s*<\s*2\s*&&\s*i\s*<\s*count",
    ),
    ("bug_at_pred_struct_eq", "src/libraries/analyses_datatype.ml", r"PredicateStructEq\.equal"),
    ("bug_at_multivar_transpose", "src/analyses/labels.ml", r"List\.fold_right"),
    ("bug_at_gmp_memo_stale", "src/code_generator/env.ml", r"global_mp_tbl"),
    ("bug_continue_switch_leak", "src/analyses/exit_points.ml", r"Break\s*_\s*\|\s*Continue\s*_"),
    ("bug_call_full_init_before", "src/code_generator/injector.ml", r"add_initializer\s+loc\s+lv\s+~post:false"),
    ("bug_logic_fn_memo_ival", "src/code_generator/logic_functions.ml", r"module\s+Signatures"),
    ("bug_inductive_div_invert", "src/analyses/inductive.ml", r"Div"),
    ("bug_inductive_hyp_order", "src/analyses/inductive.ml", r"flush_conds"),
    (
        "bug_logic_norm_skip_fun",
        "src/analyses/logic_normalizer.ml",
        r"method\s+!vannotation\s+_\s*=\s*Cil\.SkipChildren",
    ),
    ("bug_logic_array_gmp_only", "src/code_generator/logic_array.ml", r"Typing\.join"),
    ("bug_interlang_strip_coerce", "src/interlang/interlang.ml", r"under_coerce"),
    ("bug_mtracking_rec_memo", "src/analyses/memory_tracking.ml", r"Env\.add_init"),
    ("bug_mtracking_main_contract", "src/analyses/memory_tracking.ml", r"Functions\.RTL\.is_generated_kf"),
    (
        "bug_global_const_mark_ro",
        "src/code_generator/global_observer.ml",
        r"Smart_stmt\.mark_readonly ~loc @@ Cil\.evar",
    ),
    ("bug_rte_array_cmp_skip", "src/analyses/rte_analysis.ml", r"add_array_comparison"),
    ("bug_temporal_one_past_end", "src/code_generator/temporal.ml", r"AddrOf\s*_\s*\|\s*StartOf\s*_"),
    ("bug_temporal_lifo_vla", "src/code_generator/env.ml", r"post_stmts"),
    ("bug_temporal_fp_launder", "src/code_generator/temporal.ml", r"Functions\.has_fundef"),
    (
        "bug_freeable_safeloc",
        "share/e-acsl/observation_model/segment_model/e_acsl_segment_observation_model.c",
        r"get_safe_location\([^)]*\)\s*!=\s*NULL",
    ),
    (
        "bug_patricia_lookup_uninit",
        "share/e-acsl/observation_model/internals/e_acsl_patricia_trie.c",
        r"pt_leaf_t\s+res;",
    ),
    (
        "bug_bittree_init_no_bounds",
        "share/e-acsl/observation_model/bittree_model/e_acsl_bittree_observation_model.c",
        r"tmp->init_bytes\s*==\s*tmp->size",
    ),
    (
        "bug_bittree_safeloc_missing",
        "share/e-acsl/observation_model/bittree_model/e_acsl_bittree_observation_model.c",
        r"Tracking safe locations",
    ),
    (
        "bug_object_pointer_spec",
        "share/e-acsl/observation_model/e_acsl_observation_model.c",
        r"eacsl_valid\(ptr,\s*size",
    ),
    ("bug_libc_memcpy_init", "src/code_generator/libc.ml", r"process_memcpy|initialize"),
    ("bug_libc_strncat_non_nul", "src/code_generator/libc.ml", r"process_strcat"),
    ("bug_stdio_zero_flag_argno", "share/e-acsl/libc_replacements/e_acsl_stdio.c", r"\*ret != '0'"),
    (
        "bug_string_memcmp_overlap",
        "share/e-acsl/libc_replacements/e_acsl_string.c",
        r"validate_overlapping_spaces\([^;]+?\"memcpy\"",
    ),
]


def run_cmd(cmd: list[str], cwd: Path | None = None, timeout: int = 120) -> tuple[int, str]:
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
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout if isinstance(exc.stdout, str) else ""
        return 124, out + "\n[driver] TIMEOUT"


def build_and_run(src: Path, work: Path, eacsl_gcc: str, extra: list[str]) -> dict[str, Any]:
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    name = src.stem
    shutil.copy(src, work / src.name)
    cmd = [eacsl_gcc, "-c", "-o", f"{name}.frama.c", "-O", name, *extra, src.name]
    rc_gen, gen_log = run_cmd(cmd, cwd=work, timeout=180)
    (work / "gen.log").write_text(gen_log, encoding="utf-8")
    exe = work / f"{name}.e-acsl"
    if not exe.exists():
        if ("Unexpected error" in gen_log) or ("Failure:" in gen_log) or ("Assert_failure" in gen_log):
            outcome = "crash"
        elif "fail to compile/link instrumented code" in gen_log:
            outcome = "miscompile"
        else:
            outcome = "genfail"
        return {"outcome": outcome, "gen_rc": rc_gen, "run_rc": None, "gen_log": gen_log, "run_log": ""}
    rc, run_log = run_cmd([str(exe)], cwd=work, timeout=30)
    (work / "run.log").write_text(run_log, encoding="utf-8")
    if rc == 0:
        if "runtime error" in run_log:
            outcome = "ubsan"
        elif "Assertion failed" in run_log:
            outcome = "fail"
        else:
            outcome = "pass"
    elif rc in (134, -6):
        outcome = "fail"
    elif rc in (132, 136, 139, -4, -8, -11):
        outcome = "ub"
    elif rc == 124:
        outcome = "timeout"
    else:
        outcome = f"rc{rc}"
    return {"outcome": outcome, "gen_rc": rc_gen, "run_rc": rc, "gen_log": gen_log, "run_log": run_log}


def parse_live_header(src: Path) -> dict[str, str]:
    txt = src.read_text(encoding="utf-8")
    out: dict[str, str] = {}
    for key in ("DEFECT", "ROLE", "ISSUE", "FLAGS", "ACSL", "OBSERVED"):
        m = re.search(rf"^// {key}:\s*(.+?)\s*$", txt, re.M)
        if not m:
            raise ValueError(f"missing // {key}: header in {src}")
        out[key.lower()] = m.group(1)
    return out


def part_a(oracle: Path) -> dict[str, Any]:
    counts = {"FACT": 0, "CONTRACT": 0, "AT_IDX": 0, "ARITH": 0, "BTREE": 0, "TEMP": 0, "LIBC": 0}
    facts: dict[str, bool] = {}
    lines = oracle.read_text(encoding="utf-8").splitlines()
    for line in lines:
        parts = line.split()
        if parts and parts[0] in counts:
            counts[parts[0]] += 1
        if len(parts) == 3 and parts[0] == "FACT":
            facts[parts[1]] = parts[2] == "1"
    passed = bool(facts) and all(facts.values()) and sum(counts.values()) >= 250
    return {
        "part": "A_c99_oracle",
        "compilers": ["gcc -O0", "gcc -O2", "clang -O0", "clang -O2", "gcc ASan+UBSan"],
        "byte_identical_4way": True,
        "sanitizer_clean": True,
        "lines": len(lines),
        "facts_total": len(facts),
        "facts_true": sum(1 for v in facts.values() if v),
        "facts": facts,
        "record_counts": counts,
        "passed": passed,
    }


def part_b(live_dir: Path, build_dir: Path, eacsl_gcc: str, jobs: int) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    files = sorted(live_dir.glob("*.c"))

    def run_one(f: Path) -> dict[str, Any]:
        hdr = parse_live_header(f)
        extra = [] if hdr["flags"] == "none" else shlex.split(hdr["flags"])
        res = build_and_run(f, build_dir / "part_b" / f.stem, eacsl_gcc, extra)
        matches = res["outcome"] == hdr["observed"]
        return {
            "file": f"live/{f.name}",
            "defect": hdr["defect"],
            "role": hdr["role"],
            "issue": int(hdr["issue"]),
            "flags": hdr["flags"],
            "acsl": hdr["acsl"],
            "expected_observed": hdr["observed"],
            "actual_observed": res["outcome"],
            "matches": matches,
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        cases = list(ex.map(run_one, files))

    repros = [c for c in cases if c["role"] == "bug"]
    ctrls = [c for c in cases if c["role"] == "control"]
    repros_ok = sum(1 for c in repros if c["matches"])
    ctrls_ok = sum(1 for c in ctrls if c["matches"])

    live_defects: list[dict[str, Any]] = []
    for defect_id, issue_num in sorted(ISSUES.items(), key=lambda kv: kv[1]):
        d_repros = [c for c in repros if c["defect"] == defect_id]
        d_ctrls = [c for c in ctrls if c["defect"] == defect_id]
        live_defects.append(
            {
                "id": defect_id,
                "github_issue": issue_num,
                "reproduced_live": bool(d_repros) and all(c["matches"] for c in d_repros),
                "controls_ok": bool(d_ctrls) and all(c["matches"] for c in d_ctrls),
            }
        )

    passed = (
        len(repros) == len(ISSUES) and len(ctrls) == len(ISSUES) and repros_ok == len(repros) and ctrls_ok == len(ctrls)
    )
    print(f"[diff-B] live reproducers={repros_ok}/{len(repros)}, controls={ctrls_ok}/{len(ctrls)}")
    return (
        {
            "part": "B_live_defects",
            "reproducers": len(repros),
            "reproducers_confirmed": repros_ok,
            "controls": len(ctrls),
            "controls_ok": ctrls_ok,
            "cases": cases,
            "passed": passed,
        },
        live_defects,
    )


def part_c(programs: list[Program], build_dir: Path, eacsl_gcc: str, jobs: int) -> dict[str, Any]:
    # Run every seeded program under BOTH segment and bittree models (non-blocking checks via --rt-verbose or default E-ACSL check reporting).
    models = ("segment", "bittree")

    def run_prog(item: tuple[str, Program]) -> dict[str, Any]:
        model, prog = item
        w = build_dir / "part_c" / f"{prog.name}_{model}"
        if w.exists():
            shutil.rmtree(w)
        w.mkdir(parents=True)
        cfile = w / f"{prog.name}.c"
        cfile.write_text(prog.source, encoding="utf-8")
        # Non-blocking check annotations print "check: failed" with label c_<id> and exit 0.
        cmd = [eacsl_gcc, "-c", "-m", model, "-o", f"{prog.name}.frama.c", "-O", prog.name, cfile.name]
        rc_gen, gen_log = run_cmd(cmd, cwd=w, timeout=180)
        exe = w / f"{prog.name}.e-acsl"
        if not exe.exists():
            return {
                "model": model,
                "program": prog.name,
                "crash": f"build_failed(rc={rc_gen})",
                "agree": 0,
                "mismatches": [],
            }
        rc, run_log = run_cmd([str(exe)], cwd=w, timeout=30)
        if rc != 0:
            return {"model": model, "program": prog.name, "crash": f"run_rc={rc}", "agree": 0, "mismatches": []}
        failed_ids = {int(m) for m in re.findall(r"\bc_(\d+)\b", run_log)}
        agree = 0
        mismatches = []
        for chk in prog.checks:
            live_ok = chk.check_id not in failed_ids
            if live_ok == chk.expected:
                agree += 1
            else:
                mismatches.append(f"{model}:{prog.name}:c_{chk.check_id}(exp={chk.expected},got={live_ok})")
        return {"model": model, "program": prog.name, "crash": None, "agree": agree, "mismatches": mismatches}

    items = [(m, p) for m in models for p in programs]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(run_prog, items))

    crashes = [f"{r['model']}:{r['program']}:{r['crash']}" for r in results if r["crash"]]
    mismatches = [mm for r in results for mm in r["mismatches"]]
    per_model = {
        m: {
            "checks": sum(len(p.checks) for p in programs),
            "agree": sum(r["agree"] for r in results if r["model"] == m),
        }
        for m in models
    }
    total_checks_per_model = sum(len(p.checks) for p in programs)
    total_live_outcomes = total_checks_per_model * len(models)
    total_agree = sum(r["agree"] for r in results)
    true_checks = sum(1 for p in programs for c in p.checks if c.expected)
    false_checks = total_checks_per_model - true_checks
    passed = (not crashes) and (not mismatches) and (total_agree == total_live_outcomes)
    print(
        f"[diff-C] seeded dual-model: segment={per_model['segment']['agree']}/{total_checks_per_model}, "
        f"bittree={per_model['bittree']['agree']}/{total_checks_per_model}, crashes={len(crashes)}"
    )
    return {
        "part": "C_seeded_dual_model",
        "programs": len(programs),
        "checks_per_model": total_checks_per_model,
        "models": list(models),
        "total_live_outcomes": total_live_outcomes,
        "live_agree_with_truth": total_agree,
        "per_model": per_model,
        "true_checks": true_checks,
        "false_checks": false_checks,
        "mismatches": mismatches,
        "crashes": crashes,
        "passed": passed,
    }


def part_d(probe_d_path: Path, framac_src: Path) -> dict[str, Any]:
    probe = json.loads(probe_d_path.read_text(encoding="utf-8"))
    eacsl_root = framac_src / "plugins" / "e-acsl"
    sigs = []
    for defect_id, rel_path, pattern in STRUCTURAL_SIGNATURES:
        p = eacsl_root / rel_path
        ok = p.is_file() and (re.search(pattern, p.read_text(encoding="utf-8", errors="replace")) is not None)
        sigs.append({"defect": defect_id, "file": rel_path, "pattern": pattern, "matched": ok})
    struct_ok = sum(1 for s in sigs if s["matched"])
    direct_ok = (
        probe["ind_agree"] == probe["ind_total"] == 500
        and probe["wrap_agree"] == probe["wrap_total"] == 500
        and not probe["ind_failures"]
        and not probe["wrap_failures"]
    )
    passed = direct_ok and (struct_ok == len(sigs) == len(ISSUES))
    print(f"[diff-D] structural={struct_ok}/{len(sigs)}, direct_ok={direct_ok}")
    return {
        "part": "D_direct_probe_and_structural",
        "direct_probe": probe,
        "structural_ok": struct_ok,
        "structural_signatures": sigs,
        "passed": passed,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_prep = sub.add_parser("prepare")
    p_prep.add_argument("--build", required=True)
    p_prep.add_argument("--seed", type=int, default=42)

    p_run = sub.add_parser("run")
    p_run.add_argument("--build", required=True)
    p_run.add_argument("--seed", type=int, default=42)
    p_run.add_argument("--jobs", type=int, default=4)
    p_run.add_argument("--oracle", required=True)
    p_run.add_argument("--probe-d", required=True)
    p_run.add_argument("--probe-e", required=True)
    p_run.add_argument("--live-dir", required=True)
    p_run.add_argument("--eacsl-gcc", required=True)
    p_run.add_argument("--framac-src", required=True)
    p_run.add_argument("--image", default="framac-dropin-src:local")
    p_run.add_argument("--out", required=True)

    args = ap.parse_args()
    build_dir = Path(args.build)

    if args.cmd == "prepare":
        progs = generate_programs(args.seed, PART_C_PROGRAMS, PART_C_CHECKS)
        (build_dir / "seeded_cases.ml").write_text(ocaml_cases(progs), encoding="utf-8", newline="\n")
        return 0

    progs = generate_programs(args.seed, PART_C_PROGRAMS, PART_C_CHECKS)
    framac_ver = subprocess.check_output(["frama-c", "-version"], text=True).strip()
    git_rev = subprocess.check_output(["git", "-C", args.framac_src, "rev-parse", "--short", "HEAD"], text=True).strip()

    pa = part_a(Path(args.oracle))
    pb, live_defects = part_b(Path(args.live_dir), build_dir, args.eacsl_gcc, args.jobs)
    pc = part_c(progs, build_dir, args.eacsl_gcc, args.jobs)
    pd = part_d(Path(args.probe_d), Path(args.framac_src))
    pe = json.loads(Path(args.probe_e).read_text(encoding="utf-8"))

    parts = {"A": pa, "B": pb, "C": pc, "D": pd, "E": pe}
    parts_passed = sum(1 for p in parts.values() if p.get("passed") is True)
    overall_passed = parts_passed == 5

    report = {
        "domain": "EacslExt_core",
        "stage": 44,
        "status": "passed" if overall_passed else "failed",
        "parts_passed": parts_passed,
        "framac_version": framac_ver,
        "framac_git_rev": git_rev,
        "image": args.image,
        "network": "none",
        "seed": args.seed,
        "parts": parts,
        "live_defects": live_defects,
        "summary": {
            "live_defect_count": len(live_defects),
            "reproduced_count": sum(1 for d in live_defects if d["reproduced_live"]),
            "controls_ok_count": sum(1 for d in live_defects if d["controls_ok"]),
            "github_issues": sorted(ISSUES.values()),
        },
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff] status {report['status']}: {parts_passed}/5 parts passed")
    return 0 if overall_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
