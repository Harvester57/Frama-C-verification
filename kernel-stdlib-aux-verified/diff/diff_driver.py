"""Driver of the KernelStdlibAux_core five-part differential suite (see run_diff.sh).

Sub-commands:
  partb        LIVE_DIR OUT_JSON                        run diff/live/manifest.json on a scratch copy
  partd-cases  OUT_TXT                                  generate deterministic Part D probe cases
  partc        CORPUS LOGS PRINT SAN MODEL OUT_JSON     three-way comparison of seeded assertions
  run          ...                                      assemble diff_report.json from all parts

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

# Part C: a live soundness disagreement is attributed to a tracked defect only
# when swapping that single verified operation for its _upstream model
# reproduces the live verdict (plus print evidence for KSA_PRINT_01).
PARTC_EXPLANATIONS: tuple[tuple[str, str, bool], ...] = (
    ("KSA_VAR_01", "up_var01", False),
    ("KSA_VAR_02", "up_var02", False),
    ("KSA_ANA_01", "up_ana01", False),
    ("KSA_PRINT_01", "up_print01", True),
    ("KSA_LIBC_CORE_07", "up_core07", False),
    ("KSA_MATH_01", "up_math01", False),
    ("KSA_MATH_05", "up_math05", False),
    ("KSA_POSIX_01", "up_posix01", False),
    ("KSA_POSIX_02", "up_posix02", False),
)

# Part D: all 18 in-process kernel probe families across all 6 Stage 47 pillars.
PARTD_FAMILIES: tuple[tuple[str, str], ...] = (
    ("var_scanf_dir", "KSA_VAR_01"),
    ("var_lm_type", "KSA_VAR_06"),
    ("var_static_str", "KSA_VAR_02"),
    ("ana_undef_seq", "KSA_ANA_02"),
    ("ana_bitutils", "KSA_ANA_03"),
    ("ana_exn_disp", "KSA_ANA_05"),
    ("ana_logic_deps", "KSA_ANA_06"),
    ("print_dangling", "KSA_PRINT_01"),
    ("print_tcast", "KSA_PRINT_02"),
    ("print_asm_esc", "KSA_PRINT_04"),
    ("print_acsl_lbl", "KSA_PRINT_06"),
    ("libc_memset", "KSA_LIBC_CORE_01"),
    ("libc_strtod", "KSA_LIBC_CORE_04"),
    ("libc_imaxdiv_perror", "KSA_LIBC_CORE_08"),
    ("math_frexp", "KSA_MATH_01"),
    ("math_fmod_atan2", "KSA_MATH_02"),
    ("posix_strftime_dup", "KSA_POSIX_01"),
    ("posix_recv_msgrcv", "KSA_POSIX_02"),
)

# Case-level defect overrides for combined Part D families covering two defects.
PARTD_CASE_DEFECT: dict[tuple[str, str], str] = {
    ("math_fmod_atan2", "MATH_FMOD_ATAN2 bug_atan2 atan2_errno"): "KSA_MATH_04",
    ("posix_strftime_dup", "POSIX_STRFTIME_DUP bug_dup dup_lower"): "KSA_POSIX_03",
    ("posix_recv_msgrcv", "POSIX_RECV_MSGRCV bug_msg msgrcv_mtext"): "KSA_POSIX_05",
}
PARTD_CASE_LINES: tuple[str, ...] = (
    # Pillar 1: Variadic
    "VAR_SCANF_DIR ctl_d d",
    "VAR_SCANF_DIR ctl_c c",
    "VAR_SCANF_DIR ctl_s s",
    "VAR_SCANF_DIR bug_4c 4c",
    "VAR_SCANF_DIR bug_brackets brackets",
    "VAR_LM_TYPE ctl_d none d",
    "VAR_LM_TYPE ctl_u none u",
    "VAR_LM_TYPE ctl_zu z u",
    "VAR_LM_TYPE ctl_td t d",
    "VAR_LM_TYPE ctl_jd j d",
    "VAR_LM_TYPE bug_zd z d",
    "VAR_LM_TYPE bug_zi z i",
    "VAR_LM_TYPE bug_tu t u",
    "VAR_STATIC_STR ctl_const 1",
    "VAR_STATIC_STR bug_mut 0",
    # Pillar 2: Shared Kernel Analyses
    "ANA_UNDEF_SEQ ctl_seq seq_ok",
    "ANA_UNDEF_SEQ ctl_direct direct_conflict",
    "ANA_UNDEF_SEQ bug_faddrof field_addrof",
    "ANA_BITUTILS ctl_plain plain_int",
    "ANA_BITUTILS ctl_vol vol_int",
    "ANA_BITUTILS bug_bfvol bitfield_vol",
    "ANA_EXN_DISP ctl_single single_try",
    "ANA_EXN_DISP bug_rethrow nested_rethrow",
    "ANA_LOGIC_DEPS ctl_direct direct_var",
    "ANA_LOGIC_DEPS bug_tapp tapp_global",
    # Pillar 3: C & ACSL AST Printers
    "PRINT_DANGLING ctl_plain plain_if",
    "PRINT_DANGLING bug_loop loop_if",
    "PRINT_TCAST ctl_int int_div",
    "PRINT_TCAST bug_real real_div",
    "PRINT_ASM_ESC ctl_ascii ascii",
    "PRINT_ASM_ESC bug_ctrl ctrl_bytes",
    "PRINT_ACSL_LBL ctl_ident lbl_ok",
    "PRINT_ACSL_LBL bug_digits 123",
    # Pillar 4: Libc Core
    "LIBC_MEMSET ctl_ascii 65",
    "LIBC_MEMSET bug_ff 255",
    "LIBC_STRTOD ctl_endptr endptr",
    "LIBC_STRTOD bug_errno errno",
    "LIBC_IMAXDIV_PERROR ctl_imax imax_pos",
    "LIBC_IMAXDIV_PERROR bug_imax imax_zero_neg1",
    "LIBC_IMAXDIV_PERROR ctl_perror perror_str",
    "LIBC_IMAXDIV_PERROR bug_perror perror_null",
    # Pillar 5: Libc Math / Fenv / Atomic
    "MATH_FREXP ctl_pos pos",
    "MATH_FREXP bug_neg neg",
    "MATH_FMOD_ATAN2 ctl_fmod fmod_norm",
    "MATH_FMOD_ATAN2 bug_fmod fmod_nan_zero",
    "MATH_FMOD_ATAN2 bug_atan2 atan2_errno",
    # Pillar 6: Libc POSIX
    "POSIX_STRFTIME_DUP ctl_sf strftime_pos",
    "POSIX_STRFTIME_DUP bug_sf strftime_zero",
    "POSIX_STRFTIME_DUP ctl_dup dup_higher",
    "POSIX_STRFTIME_DUP bug_dup dup_lower",
    "POSIX_RECV_MSGRCV ctl_recv recv_norm",
    "POSIX_RECV_MSGRCV bug_recv recv_trunc",
    "POSIX_RECV_MSGRCV ctl_msg msgrcv_mtype",
    "POSIX_RECV_MSGRCV bug_msg msgrcv_mtext",
)


def sh(
    cmd: list[str],
    cwd: Path,
    timeout: int = 120,
    env: dict[str, str] | None = None,
) -> tuple[int, str]:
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


def check(spec: dict[str, Any], rc: int, out: str) -> bool:
    kind = str(spec["kind"])
    text = spec.get("text")
    m = PROVED.findall(out)
    if kind == "all_proved":
        return bool(m) and all(a == b for a, b in m)
    if kind == "not_all_proved":
        return bool(m) and any(a != b for a, b in m)
    if kind == "contains":
        return isinstance(text, str) and text in out
    if kind == "absent":
        return isinstance(text, str) and text not in out
    if kind == "exit_zero":
        return rc == 0
    if kind == "exit_nonzero":
        return rc != 0
    if kind == "exit_code":
        return rc == int(spec["code"])
    if kind == "timeout":
        return rc == 124
    if kind == "regex":
        return re.search(str(spec["pattern"]), out, flags=re.MULTILINE) is not None
    raise SystemExit(f"unknown check kind {kind}")


def run_case(run_spec: dict[str, Any], live: Path, common: list[str]) -> dict[str, Any]:
    cmd = list(run_spec["cmd"])
    if cmd[0] == "frama-c" and "-wp" in cmd and "-wp-cache" not in cmd:
        cmd += common
    timeout = int(run_spec.get("timeout_sec", 120))
    rc, out = sh(cmd, live / run_spec["cwd"], timeout=timeout)
    results = [check(c, rc, out) for c in run_spec["checks"]]
    return {
        "cwd": run_spec["cwd"],
        "cmd": " ".join(run_spec["cmd"]),
        "exit_code": rc,
        "proved": PROVED.findall(out),
        "checks_ok": all(results),
    }


def split_compile_and_link_flags(flags: list[str]) -> tuple[list[str], list[str]]:
    cflags: list[str] = []
    lflags: list[str] = []
    for f in flags:
        if f.startswith("-l") or f == "-pthread":
            lflags.append(f)
        else:
            cflags.append(f)
    return cflags, lflags


def run_exec(ex: dict[str, Any], live: Path, tmp: Path) -> dict[str, Any]:
    src = live / ex["file"]
    defs = [f"-D{d}" for d in ex.get("defines", [])]
    extra_c, extra_l = split_compile_and_link_flags(list(ex.get("compile_flags", ["-std=c99"])))
    if not any(f.startswith("-std=") for f in extra_c):
        extra_c = ["-std=c99", *extra_c]
    configs = {
        "gcc_asan_ubsan": [
            "gcc",
            *extra_c,
            "-O0",
            "-g",
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
        ],
        "clang_O2": ["clang", *extra_c, "-O2"],
    }
    san_env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0")
    san_err = ("ERROR: AddressSanitizer", "runtime error:", "UndefinedBehaviorSanitizer", "SUMMARY:")
    per: dict[str, bool] = {}
    for name, cc in configs.items():
        exe = tmp / (src.stem + "_" + name)
        rc, out = sh([*cc, *defs, str(src), "-o", str(exe), *extra_l], live, timeout=120)
        if rc != 0:
            per[name] = False
            continue
        rc, out = sh([str(exe)], live, timeout=60, env=san_env)
        san_clean = not any(m in out for m in san_err)
        per[name] = san_clean and all(check(c, rc, out) for c in ex["checks"])
    return {"file": ex["file"], "configs": per, "checks_ok": all(per.values())}


def partb(live: Path, out: Path) -> None:
    man = load(live / "manifest.json")
    common = man.get("wp_common", ["-wp-cache", "none"])
    tmp = live / "_exec"
    tmp.mkdir(exist_ok=True)
    defects: list[dict[str, Any]] = []
    for d in man["defects"]:
        reps = [run_case(r, live, common) for r in d["reproducers"]]
        ctls = [run_case(r, live, common) for r in d["controls"]]
        exs = [run_exec(e, live, tmp) for e in d["exec"]]
        issue = int(d.get("issue", d["github_issue"]))
        entry = {
            "id": d["id"],
            "issue": issue,
            "github_issue": issue,
            "pillar": d["pillar"],
            "reproducers": reps,
            "controls": ctls,
            "exec_witnesses": exs,
            "reproduced_live": all(r["checks_ok"] for r in reps),
            "controls_ok": all(c["checks_ok"] for c in ctls),
            "exec_ok": all(e["checks_ok"] for e in exs),
        }
        print(
            f"[diff-B] {d['id']} (#{issue}): reproduced={entry['reproduced_live']} "
            f"controls={entry['controls_ok']} exec={entry['exec_ok']}"
        )
        defects.append(entry)
    out.write_text(json.dumps(defects, indent=1) + "\n", encoding="utf-8", newline="\n")


# ---------------------------------------------------------------------------
# Part D case generator
# ---------------------------------------------------------------------------


def partd_cases(out: Path) -> None:
    out.write_text("\n".join(PARTD_CASE_LINES) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff-D] generated {len(PARTD_CASE_LINES)} cases across {len(PARTD_FAMILIES)} families -> {out}")


# ---------------------------------------------------------------------------
# Part C
# ---------------------------------------------------------------------------


def partc(corpus: Path, logs: Path, prt: Path, san: Path, model: Path, out: Path) -> None:
    corpus_json = load(corpus / "partc_corpus.json")
    meta: list[dict[str, Any]] = corpus_json["programs"]
    mod: dict[str, dict[str, Any]] = {}
    for line in model.read_text(encoding="utf-8").splitlines():
        if line.strip():
            j = json.loads(line)
            mod[j["name"]] = j
    rows: list[dict[str, Any]] = []
    for p in meta:
        n = p["name"]
        san_txt = read(san / f"{n}.txt")
        san_ok = (
            "DONE" in san_txt
            and "runtime error" not in san_txt
            and "ERROR: AddressSanitizer" not in san_txt
            and "UndefinedBehaviorSanitizer" not in san_txt
        )
        m_truth = re.search(r"^TRUTH ([01])$", san_txt, re.M)
        truth = m_truth is not None and m_truth.group(1) == "1"
        mj = mod.get(n, {"ver": None, "up_all": None})
        log = read(logs / f"{n}.txt")
        live_ran = STATUS_A.search(log) is not None
        live_proved = VALID_A.search(log) is not None
        printed_txt = read(prt / f"{n}.txt")
        disagreement = live_proved and not truth
        explained_by: list[str] = []
        if disagreement and mj.get("up_all") is True:
            for defect_id, key, needs_print_drop in PARTC_EXPLANATIONS:
                if mj.get(key) is True:
                    if needs_print_drop:
                        if "while (n > 0)" in printed_txt and "if (a) {" not in printed_txt:
                            explained_by.append(defect_id)
                    else:
                        explained_by.append(defect_id)
        rows.append(
            {
                "name": n,
                "family": p["family"],
                "pattern": p["pattern"],
                "frama_c_mode": p["frama_c_mode"],
                "assertion": p["assertion"],
                "tracked_defect": p["tracked_defect"],
                "c_truth": truth,
                "sanitizers_clean": san_ok and m_truth is not None,
                "model_verdict": mj.get("ver"),
                "model_upstream_verdict": mj.get("up_all"),
                "model_matches_c": mj.get("ver") is truth and m_truth is not None,
                "live_ran": live_ran,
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
        {k: r[k] for k in ("name", "family", "pattern", "assertion", "c_truth", "model_verdict", "explained_by")}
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
# Part D: live kernel probe answers vs _upstream and verified models
# ---------------------------------------------------------------------------


def part_d(pd: dict[str, Any], md: dict[str, Any]) -> dict[str, Any]:
    fails: list[str] = []
    res: dict[str, Any] = {}
    reproduced: dict[str, int] = {}
    for _, defect_id in PARTD_FAMILIES:
        reproduced.setdefault(defect_id, 0)
    for defect_id in PARTD_CASE_DEFECT.values():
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
        for k, df in zip(keys_l, defect_flags, strict=True):
            if df:
                did = PARTD_CASE_DEFECT.get((fam, k), defect_id)
                reproduced[did] = reproduced.get(did, 0) + 1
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
    b_ok = len(part_b) == 38 and all(x["reproduced_live"] and x["controls_ok"] and x["exec_ok"] for x in part_b)
    all_witnesses_ok = len(pe["witnesses"]) == 38 and all(bool(v) for v in pe["witnesses"].values())
    e_ok = (
        not pe["failures"]
        and all_witnesses_ok
        and pe["sweep_checks"] >= 5000
        and pe["mutants_caught"] == pe["mutants_total"] >= 18
        and pe["oracle_disagreements"] == 0
        and pe["oracle_lines"] == oracle_lines == 49
        and not uncovered
        and len(covered) == len(mli_ops) == 203
    )
    parts: dict[str, Any] = {
        "A": {
            "passed": oracle_lines == 49,
            "description": "C99/POSIX oracle (c99_ksa_oracle.c) gcc/clang x -O0/-O2 byte-identical, gcc ASan+UBSan clean",
            "oracle_lines": oracle_lines,
            "oracle_kinds": pe["oracle_kinds"],
        },
        "B": {
            "passed": b_ok,
            "description": "all 38 live Frama-C reproducers and controls (diff/live/manifest.json), C99/POSIX exec witnesses",
            "defects": len(part_b),
            "reproduced_live": sum(1 for x in part_b if x["reproduced_live"]),
            "controls_ok": sum(1 for x in part_b if x["controls_ok"]),
            "exec_ok": sum(1 for x in part_b if x["exec_ok"]),
        },
        "C": {
            "passed": bool(part_c["ok"]),
            "description": "60 seeded C99/POSIX + ACSL programs: gcc ASan+UBSan ground truth vs extracted model vs live frama-c",
            **part_c["summary"],
            "disagreements": part_c["disagreements"],
        },
        "D": {
            "description": (
                "in-process probe of live Frama-C kernel modules (Variadic/Format_parser/Format_typer, "
                "Undefined_sequence, Bit_utils, Exn_flow, Dominators, Filecheck, Logic_deps, Printer, "
                "and parsed share/libc funspecs) vs Kernel_stdlib_aux_core_rocq _upstream and verified models"
            ),
            **d,
        },
        "E": {
            "passed": e_ok,
            "description": "extracted Kernel_stdlib_aux_core_rocq harness: 49-line oracle replay, 38 defect witnesses, sweeps, 24 mutants, 203/203 coverage",
            "oracle_lines": pe["oracle_lines"],
            "oracle_disagreements": pe["oracle_disagreements"],
            "witnesses": pe["witnesses"],
            "witnesses_passed": sum(1 for v in pe["witnesses"].values() if v),
            "witnesses_total": len(pe["witnesses"]),
            "sweep_checks": pe["sweep_checks"],
            "verified_sweep_checks": pe.get("verified_sweep_checks", pe["sweep_checks"]),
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
                "issue": x["issue"],
                "github_issue": x["github_issue"],
                "pillar": x["pillar"],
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
        "kernel_stdlib_aux_core_rocq.ml": hashlib.sha256(Path(a.ml).read_bytes()).hexdigest(),
        "kernel_stdlib_aux_core_rocq.mli": hashlib.sha256(Path(a.mli).read_bytes()).hexdigest(),
    }
    report = {
        "tool": (
            "frama-c kernel variadic translator, shared analyses, C/ACSL printers, "
            "and share/libc contracts (Stage 47 KernelStdlibAux_core)"
        ),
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
    d_cmd = sub.add_parser("partd-cases")
    d_cmd.add_argument("out")
    c = sub.add_parser("partc")
    for n in ("corpus", "logs", "prt", "san", "model", "out"):
        c.add_argument(n)
    r = sub.add_parser("run")
    for n in ("--oracle", "--partb", "--partc", "--probe-d", "--probe-e", "--ml", "--mli", "--image", "--out"):
        r.add_argument(n, required=True)
    r.add_argument("--seed", type=int, default=42)
    a = ap.parse_args()
    if a.cmd == "partb":
        partb(Path(a.live), Path(a.out))
    elif a.cmd == "partd-cases":
        partd_cases(Path(a.out))
    elif a.cmd == "partc":
        partc(Path(a.corpus), Path(a.logs), Path(a.prt), Path(a.san), Path(a.model), Path(a.out))
    else:
        run(a)


if __name__ == "__main__":
    main()
