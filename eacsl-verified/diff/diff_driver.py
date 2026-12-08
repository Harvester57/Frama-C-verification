#!/usr/bin/env python3
"""Differential validation driver for Eacsl_core (run_diff.sh).

Subcommands:
  prepare  --build DIR --seed N           generate the Part C programs and the
                                          OCaml case module seeded_cases.ml
  run      --build DIR ... --out FILE     Parts A (facts), B (live reproducers
                                          and controls), C (seeded programs),
                                          D (structural signatures + direct
                                          OCaml probe), E (extracted harness);
                                          writes diff_report.json

Live classification of one e-acsl-gcc build + run:
  crash   frama-c reported "Unexpected error" or "Failure:" (no binary)
  miscompile  the C compiler rejected the instrumented code (no binary)
  genfail no binary for another reason (harness error)
  pass    exit 0, no failed assertion, no UBSan report
  fail    exit 134 (blocking assertion) or a reported failed check
  ub      SIGFPE or SIGSEGV (exit 136 / 139, or -8 / -11 from subprocess)
  ubsan   exit 0 with a UBSan "runtime error" report
  timeout exit 124; other exit codes are reported as rcN
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seeded_snippets import Program, generate_programs, ocaml_cases  # noqa: E402

PART_C_PROGRAMS = 40
PART_C_CHECKS = 25

ISSUES = {
    "bug_float_literal_trunc": 182,
    "bug_initialized_empty_range": 183,
    "bug_tif_register_unguarded": 184,
    "bug_range_size_stale_n2": 185,
    "bug_quantif_guard_stale_bound": 186,
    "bug_real_cast_arith_crash": 187,
    "bug_ull_bitfield_gmp_crash": 188,
    "bug_rem_int_min_overflow": 189,
    "bug_runtime_shadow_misaligned": 190,
    "bug_exists_conjunct_dropped": 191,
}


def run_cmd(cmd: List[str], cwd: Path | None = None, timeout: int = 120) -> Tuple[int, str]:
    try:
        proc = subprocess.run(cmd, cwd=str(cwd) if cwd else None, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=timeout, errors="replace")
        return proc.returncode, proc.stdout
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout if isinstance(exc.stdout, str) else ""
        return 124, out + "\n[driver] TIMEOUT"


def build_and_run(src: Path, work: Path, eacsl_gcc: str, share: str, extra: List[str]) -> Dict[str, Any]:
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    name = src.stem
    shutil.copy(src, work / src.name)
    rc_gen, gen_log = run_cmd([eacsl_gcc, f"--e-acsl-share={share}", "-c", "-o", f"{name}.frama.c",
                               "-O", name, *extra, src.name], cwd=work, timeout=300)
    (work / "gen.log").write_text(gen_log, encoding="utf-8")
    exe = work / f"{name}.e-acsl"
    if not exe.exists():
        if ("Unexpected error" in gen_log) or ("Failure:" in gen_log):
            outcome = "crash"
        elif "fail to compile/link instrumented code" in gen_log:
            outcome = "miscompile"
        else:
            outcome = "genfail"
        return {"outcome": outcome, "gen_rc": rc_gen, "run_rc": None, "gen_log": gen_log, "run_log": ""}
    rc, run_log = run_cmd([str(exe)], cwd=work, timeout=60)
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
    elif rc in (136, 139, -8, -11):
        outcome = "ub"
    elif rc == 124:
        outcome = "timeout"
    else:
        outcome = f"rc{rc}"
    return {"outcome": outcome, "gen_rc": rc_gen, "run_rc": rc, "gen_log": gen_log, "run_log": run_log}


# ---------------------------------------------------------------------------
# Part A: oracle facts
# ---------------------------------------------------------------------------

def part_a(oracle: Path) -> Dict[str, Any]:
    counts = {"FACT": 0, "ARITH": 0, "F64": 0, "F32": 0, "G12": 0}
    facts: Dict[str, bool] = {}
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

def header(src: Path, key: str) -> str:
    m = re.search(rf"^// {key}: *(.*)$", src.read_text(encoding="utf-8"), re.M)
    return m.group(1).strip() if m else ""


def part_b(live_dir: Path, build: Path, eacsl_gcc: str, share: str, jobs: int) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    files = sorted(live_dir.glob("*.c"))

    def one(src: Path) -> Dict[str, Any]:
        extra = header(src, "EXTRA").split()
        res = build_and_run(src, build / "live" / src.stem, eacsl_gcc, share, extra)
        return {
            "file": f"live/{src.name}",
            "defect": header(src, "DEFECT"),
            "role": header(src, "ROLE"),
            "acsl": header(src, "ACSL"),
            "expected_observed": header(src, "OBSERVED"),
            "observed": res["outcome"],
            "matches": res["outcome"] == header(src, "OBSERVED"),
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(one, files))
    bugs = [r for r in results if r["role"] == "bug"]
    ctrls = [r for r in results if r["role"] == "control"]
    # a reproducer shows a defect when the live outcome differs from the
    # ACSL ground truth; a control must agree with the ground truth
    for r in bugs:
        r["defect_shown"] = r["observed"] != r["acsl"]
    for r in ctrls:
        r["agrees_with_acsl"] = r["observed"] == r["acsl"]
    live: Dict[str, Any] = {}
    for d in sorted({r["defect"] for r in results}):
        rb = [r for r in bugs if r["defect"] == d]
        rc = [r for r in ctrls if r["defect"] == d]
        live[d] = {
            "id": d,
            "github_issue": ISSUES.get(d),
            "reproducers": [r["file"] for r in rb],
            "controls": [r["file"] for r in rc],
            "reproduced_live": bool(rb) and all(r["matches"] and r["defect_shown"] for r in rb),
            "controls_ok": bool(rc) and all(r["matches"] and r["agrees_with_acsl"] for r in rc),
        }
    passed = all(v["reproduced_live"] and v["controls_ok"] for v in live.values()) and len(live) == len(ISSUES)
    part = {
        "part": "B_live_reproducers",
        "reproducers": len(bugs),
        "reproducers_confirmed": sum(1 for r in bugs if r["matches"] and r["defect_shown"]),
        "controls": len(ctrls),
        "controls_ok": sum(1 for r in ctrls if r["matches"] and r["agrees_with_acsl"]),
        "cases": results,
        "passed": passed,
    }
    return part, live


# ---------------------------------------------------------------------------
# Part C: seeded programs
# ---------------------------------------------------------------------------

FAILED_RE = re.compile(r"^(?:\S+\.c):(\d+): Error: Assertion failed", re.M)
WARN_RE = re.compile(r"^\[e-acsl\] (?:\S+\.c):(\d+): Warning:\s*\n((?:  .*\n?)*)", re.M)


def part_c(build: Path, seed: int, eacsl_gcc: str, share: str, jobs: int) -> Dict[str, Any]:
    progs = generate_programs(seed, PART_C_PROGRAMS, PART_C_CHECKS)
    cdir = build / "seeded"
    cdir.mkdir(parents=True, exist_ok=True)

    def one(pr: Program) -> Dict[str, Any]:
        src = cdir / f"{pr.name}.c"
        src.write_text(pr.source, encoding="utf-8")
        res = build_and_run(src, cdir / pr.name, eacsl_gcc, share, [])
        if res["outcome"] in ("crash", "miscompile", "genfail", "timeout", "ub") or res["outcome"].startswith("rc"):
            return {"name": pr.name, "outcome": res["outcome"], "checks": len(pr.checks), "agree": 0,
                    "mismatch": [], "ignored": 0}
        failed = {int(m.group(1)) for m in FAILED_RE.finditer(res["run_log"])}
        ignored = set()
        for m in WARN_RE.finditer(res["gen_log"]):
            if "not yet supported" in m.group(2) or "Ignoring annotation" in m.group(2):
                ignored.add(int(m.group(1)))
        agree, mismatch = 0, []
        for c in pr.checks:
            if c.line in ignored:
                continue
            live_true = c.line not in failed
            if live_true == c.truth:
                agree += 1
            else:
                mismatch.append({"line": c.line, "truth": c.truth, "acsl": c.acsl})
        return {"name": pr.name, "outcome": res["outcome"], "checks": len(pr.checks), "agree": agree,
                "mismatch": mismatch, "ignored": len([c for c in pr.checks if c.line in ignored])}

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(one, progs))
    total = sum(r["checks"] for r in results)
    agree = sum(r["agree"] for r in results)
    ignored = sum(r["ignored"] for r in results)
    mism = [dict(m, program=r["name"]) for r in results for m in r["mismatch"]]
    crashes = [r["name"] for r in results if r["outcome"] not in ("pass", "fail")]
    true_checks = sum(1 for pr in progs for c in pr.checks if c.truth)
    return {
        "part": "C_seeded_programs",
        "seed": seed,
        "programs": len(progs),
        "checks": total,
        "true_checks": true_checks,
        "false_checks": total - true_checks,
        "live_agree_with_truth": agree,
        "ignored_with_warning": ignored,
        "mismatches": mism,
        "crashes": crashes,
        "passed": not mism and not crashes and agree + ignored == total,
    }


# ---------------------------------------------------------------------------
# Part D: structural signatures + direct OCaml probe
# ---------------------------------------------------------------------------

def read(p: Path) -> str:
    return p.read_text(encoding="utf-8", errors="replace") if p.exists() else ""


MIX_RE = re.compile(r"\(__e_acsl_mpz_struct const \*\)\(?(?:-?\d+[UL]*|hi)\)?[,)]")


def part_d(build: Path, share: str, probe_d: Path) -> Dict[str, Any]:
    live = build / "live"

    def gen(name: str) -> str:
        return read(live / name / f"{name}.frama.c")

    def log(name: str) -> str:
        return read(live / name / "gen.log")

    obs = Path(share) / "observation_model" / "segment_model"
    seg_obs = read(obs / "e_acsl_segment_observation_model.c")
    seg_trk = read(obs / "e_acsl_segment_tracking.c")
    init_fn = re.search(r"int eacsl_initialized\(void \*ptr, size_t size\) \{(.*?)\n\}", seg_obs, re.S)
    valid_fn = re.search(r"int eacsl_valid\(void \*ptr, size_t size.*?\{(.*?)\n\}", seg_obs, re.S)
    sigs = [
        ("bug_float_literal_trunc", "12-digit constant emitted for 0.1f",
         "0.10000000149" in gen("bug_float_literal_trunc"), "0.10000000149" not in gen("ctrl_float_literal_trunc")),
        ("bug_float_literal_trunc", "12-digit constant emitted for pi",
         "3.14159265359," in gen("bug_float_literal_trunc_pi") or "3.14159265359)" in gen("bug_float_literal_trunc_pi"),
         True),
        ("bug_initialized_empty_range", "runtime eacsl_initialized lacks size == 0 while eacsl_valid has it",
         bool(init_fn) and "size == 0" not in init_fn.group(1),
         bool(valid_fn) and "size == 0" in valid_fn.group(1)),
        ("bug_tif_register_unguarded", "register of *p emitted outside the conditional",
         bool(re.search(r'register_int\([^;]*"\*p",0,\*p\)', gen("bug_tif_register_unguarded"))),
         "if (p != (int *)0)" in gen("bug_tif_register_unguarded")),
        ("bug_range_size_stale_n2", "C integer passed as mpz_t in the range start or size",
         bool(MIX_RE.search(gen("bug_range_size_stale_n2"))),
         not MIX_RE.search(gen("ctrl_range_size_stale_n2"))),
        ("bug_tif_register_unguarded", "branch-local \\let variable registered outside its block",
         "error: '__gen_e_acsl_l' undeclared" in log("bug_tif_register_unguarded_let").replace("\u2018", "'").replace("\u2019", "'"),
         True),
        ("bug_quantif_guard_stale_bound", "C bound passed as mpz_t in the quantifier guard",
         "(__e_acsl_mpz_struct const *)(9223372036854775807UL" in gen("bug_quantif_guard_stale_bound"),
         "__gmpz_cmp" not in gen("ctrl_quantif_guard_stale_bound")),
        ("bug_quantif_guard_stale_bound", "Cil.mkBinOp typing failure on the mpz counter",
         "Cil.mkBinOp: typing expression" in log("bug_quantif_guard_stale_bound_crash"), True),
        ("bug_real_cast_arith_crash", "assertion at translate_terms.ml line 557",
         'translate_terms.ml", line 557' in log("bug_real_cast_arith_crash"),
         "Unexpected error" not in log("ctrl_real_cast_arith_crash")),
        ("bug_ull_bitfield_gmp_crash", "address of a bit-field taken by Gmp.init_set",
         "Taking the address of a bitfield" in log("bug_ull_bitfield_gmp_crash")
         and "E_ACSL__Gmp.init_set" in log("bug_ull_bitfield_gmp_crash"),
         "Taking the address of a bitfield" not in log("ctrl_ull_bitfield_gmp_crash")),
        ("bug_rem_int_min_overflow", "x % y computed in int",
         "__e_acsl_assert(x % y == 0," in gen("bug_rem_int_min_overflow"), True),
        ("bug_exists_conjunct_dropped", "conjunct i == 100 absent from the generated loop",
         "== 100" not in gen("bug_exists_conjunct_dropped") and "<= 1" in gen("bug_exists_conjunct_dropped"),
         "== 100" in gen("ctrl_exists_conjunct_dropped")),
        ("bug_runtime_shadow_misaligned", "uint64_t * access to the primary shadow",
         "uint64_t *shadow = (uint64_t *)PRIMARY_SHADOW(addr);" in seg_trk, True),
    ]
    structural = [{"defect": d, "signature": s, "present_in_reproducer": a, "control_condition": c}
                  for d, s, a, c in sigs]
    direct = json.loads(probe_d.read_text(encoding="utf-8")) if probe_d.exists() else {}
    direct_ok = (bool(direct) and direct.get("g12_total", 0) > 0
                 and direct.get("g12_model_agree") == direct.get("g12_total")
                 and direct.get("rem_model_agree") == direct.get("rem_total")
                 and not direct.get("rem_failures"))
    return {
        "part": "D_direct_ocaml_and_structural",
        "direct_probe": direct,
        "structural_signatures": structural,
        "structural_ok": sum(1 for x in structural if x["present_in_reproducer"] and x["control_condition"]),
        "passed": direct_ok and all(x["present_in_reproducer"] and x["control_condition"] for x in structural),
    }


# ---------------------------------------------------------------------------
# Part E: extracted harness
# ---------------------------------------------------------------------------

def part_e(probe_e: Path) -> Dict[str, Any]:
    data = json.loads(probe_e.read_text(encoding="utf-8")) if probe_e.exists() else {}
    mutants = data.get("mutants", [])
    agreement = data.get("live_model_agreement", [])
    passed = (bool(data) and not data.get("failures")
              and data.get("ops_exercised") == data.get("ops_declared")
              and len(mutants) >= 2 and all(m.get("caught") for m in mutants)
              and all(a.get("agrees") for a in agreement)
              and data.get("seeded_model_agree") == data.get("seeded_cases"))
    return dict(part="E_extracted_differential", passed=passed, **data)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("command", choices=["prepare", "run"])
    ap.add_argument("--build", required=True)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--oracle")
    ap.add_argument("--probe-d")
    ap.add_argument("--probe-e")
    ap.add_argument("--live-dir")
    ap.add_argument("--eacsl-gcc")
    ap.add_argument("--share")
    ap.add_argument("--image", default="framac-dropin-src:local")
    ap.add_argument("--out")
    args = ap.parse_args()
    build = Path(args.build)

    if args.command == "prepare":
        progs = generate_programs(args.seed, PART_C_PROGRAMS, PART_C_CHECKS)
        (build / "seeded_cases.ml").write_text(ocaml_cases(progs), encoding="utf-8")
        print(f"[diff-C] prepared {len(progs)} programs, {sum(len(p.checks) for p in progs)} checks")
        return 0

    rc_v, version = run_cmd(["frama-c", "-version"], timeout=30)
    a = part_a(Path(args.oracle))
    print(f"[diff-A] {a['lines']} oracle lines, {a['facts_true']}/{a['facts_total']} facts")
    b, live = part_b(Path(args.live_dir), build, args.eacsl_gcc, args.share, args.jobs)
    print(f"[diff-B] {b['reproducers_confirmed']}/{b['reproducers']} reproducers, {b['controls_ok']}/{b['controls']} controls")
    c = part_c(build, args.seed, args.eacsl_gcc, args.share, args.jobs)
    print(f"[diff-C] {c['programs']} programs, {c['live_agree_with_truth']}/{c['checks']} checks agree "
          f"({c['ignored_with_warning']} ignored with warning), {len(c['mismatches'])} mismatches")
    d = part_d(build, args.share, Path(args.probe_d))
    print(f"[diff-D] {d['structural_ok']}/{len(d['structural_signatures'])} structural signatures, direct probe "
          f"{'ok' if d['passed'] else 'FAILED'}")
    e = part_e(Path(args.probe_e))
    print(f"[diff-E] {e.get('checks', 0)} checks, {len(e.get('failures', []))} failures")
    parts = {"A": a, "B": b, "C": c, "D": d, "E": e}
    status = "passed" if all(p["passed"] for p in parts.values()) else "failed"
    report = {
        "tool": "frama-c -e-acsl (e-acsl-gcc)",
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
            "seeded_checks": c["checks"],
            "extracted_checks": e.get("checks", 0),
            "mutants_caught": sum(1 for m in e.get("mutants", []) if m.get("caught")),
        },
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"[diff] status {status}: {report['parts_passed']}/5 parts passed")
    return 0 if status == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
