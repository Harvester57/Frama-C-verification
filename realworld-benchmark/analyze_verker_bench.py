#!/usr/bin/env python3
"""Offline VerKer WP + RTE + E-ACSL + isolated Eva benchmark runner and comparator.

Compares vanilla Frama-C 35.0~~dev against frama-c-verified on the pinned
evdenis/verker Linux kernel library corpus (35 WP-proved functions + 4 documented
WP-hard fixtures) across three strictly isolated profiles:
  1. wp-rte-proved: WP + RTE + WP_UNSOUND diagnostic gate + isolated -wp-smoke-tests
  2. wp-hard-fixtures: expected-incomplete Typed/indirect-call/table fixtures
  3. eacsl-and-eva-isolated: native DUMMY_MAIN boundary tests, E-ACSL translation,
     and standalone Eva on FUZZ_MAIN (never chained into WP).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import pathlib
import re
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any

if sys.platform != "win32":
    import resource as _resource
else:
    _resource = None  # type: ignore[assignment]

WP_UNSOUND_PATTERNS: tuple[str, ...] = (
    r"might be unsound",
    r"not yet supported \(skipped\)",
    r"Missing RTE guards",
    r"annot:missing-spec",
    r"interpreted as reads nothing",
    r"using unguarded behavior assigns",
    r"using complete behaviors assigns",
    r"Memory model hypotheses for function",
)
_WP_UNSOUND_RE = re.compile("|".join(WP_UNSOUND_PATTERNS))

SMOKE_ONLY_PROP = (
    "-@lemma,-@requires,-@assigns,-@ensures,-@exits,-@assert,-@invariant,"
    "-@variant,-@breaks,-@continues,-@returns,-@complete_behaviors,"
    "-@disjoint_behaviors,-@terminates,-@decreases,-@check"
)


def scan_wp_unsound_diagnostics(log_text: str) -> list[str]:
    """Return unique WP diagnostic lines matching soundness-degrading patterns."""
    hits: list[str] = []
    seen: set[str] = set()
    for line in log_text.splitlines():
        if _WP_UNSOUND_RE.search(line):
            stripped = line.strip()
            if stripped not in seen:
                seen.add(stripped)
                hits.append(stripped)
    return hits


def parse_wp_json_report(raw_json_path: pathlib.Path) -> dict[str, Any]:
    """Parse Frama-C -wp-report-json output (list or dict schema)."""
    if not raw_json_path.is_file():
        return {"goals_total": 0, "goals_valid": 0, "goals_non_valid": 0, "verdicts": {}}
    raw = json.loads(raw_json_path.read_text(encoding="utf-8"))
    goals: list[dict[str, Any]] = []
    if isinstance(raw, list):
        goals = [g for g in raw if isinstance(g, dict)]
    elif isinstance(raw, dict):
        for gid, info in raw.items():
            if isinstance(info, dict):
                entry = dict(info)
                entry.setdefault("goal", gid)
                goals.append(entry)

    verdicts: dict[str, int] = {}
    non_valid = 0
    for g in goals:
        if g.get("smoke", False):
            continue
        verdict = str(g.get("verdict") or g.get("status") or "unknown").lower()
        verdicts[verdict] = verdicts.get(verdict, 0) + 1
        if verdict not in ("valid", "proved"):
            non_valid += 1
    non_smoke_total = sum(verdicts.values())
    return {
        "goals_total": non_smoke_total,
        "goals_valid": non_smoke_total - non_valid,
        "goals_non_valid": non_valid,
        "verdicts": verdicts,
    }


def parse_smoke_results(smoke_json_path: pathlib.Path, smoke_log: str) -> dict[str, Any]:
    """Parse isolated -wp-smoke-tests JSON and log output (fail-closed on doomed goals)."""
    total = 0
    passed = 0
    failed = 0
    failed_goals: list[str] = []
    if smoke_json_path.is_file():
        raw = json.loads(smoke_json_path.read_text(encoding="utf-8"))
        items = raw if isinstance(raw, list) else list(raw.values()) if isinstance(raw, dict) else []
        for sg in items:
            if not isinstance(sg, dict) or not sg.get("smoke", False):
                continue
            total += 1
            if sg.get("passed", False) is True and int(sg.get("failed", 0) or 0) == 0:
                passed += 1
            else:
                failed += 1
                failed_goals.append(str(sg.get("goal") or sg.get("property") or "unknown"))
    log_doomed = "Failed smoke-test" in smoke_log or "(Doomed)" in smoke_log
    if total == 0:
        status = "no_goals" if not log_doomed else "failed"
    elif failed == 0 and not log_doomed:
        status = "passed"
    else:
        status = "failed"
    return {
        "status": status,
        "smoke_goals_total": total,
        "smoke_goals_passed": passed,
        "smoke_goals_failed": failed,
        "failed_goals": failed_goals[:10],
    }


def parse_wp_log_summary(log_text: str) -> dict[str, Any]:
    """Extract Proved goals N / M and prover counts from Frama-C WP log."""
    m = re.search(r"Proved goals:\s*(\d+)\s*/\s*(\d+)", log_text)
    proved = int(m.group(1)) if m else None
    total = int(m.group(2)) if m else None
    provers: dict[str, int] = {}
    if m:
        for ln in log_text[m.end() :].splitlines():
            pm = re.match(r"^\s{2}([A-Za-z0-9._ -]+?):\s+(\d+)\b", ln)
            if pm:
                provers[pm.group(1).strip()] = int(pm.group(2))
    return {"log_proved": proved, "log_total": total, "provers": provers}


def parse_eva_log_summary(log_text: str) -> dict[str, Any]:
    """Extract reached statements and alarms from standalone Eva stdout."""
    info: dict[str, Any] = {
        "functions_analyzed": 0,
        "functions_total": 0,
        "statements_reached": 0,
        "statements_total": 0,
        "alarms": 0,
    }
    m_fn = re.search(r"(\d+)\s+functions?\s+analyzed\s+\(out of (\d+)\)", log_text)
    if m_fn:
        info["functions_analyzed"] = int(m_fn.group(1))
        info["functions_total"] = int(m_fn.group(2))
    m_st = re.search(r"In these functions,\s+(\d+)\s+statements?\s+reached\s+\(out of (\d+)\)", log_text)
    if m_st:
        info["statements_reached"] = int(m_st.group(1))
        info["statements_total"] = int(m_st.group(2))
    m_al = re.search(r"(\d+)\s+alarms?\s+generated by the analysis", log_text)
    if m_al:
        info["alarms"] = int(m_al.group(1))
    return info


def _run_cmd(
    cmd: list[str],
    *,
    cwd: pathlib.Path,
    timeout_sec: int,
) -> tuple[int, str, str, float, float]:
    """Execute a command and return (rc, stdout, stderr, wall_s, child_peak_rss_mib)."""
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
            check=False,
        )
        wall = round(time.monotonic() - t0, 3)
        rss_kb = _resource.getrusage(_resource.RUSAGE_CHILDREN).ru_maxrss if _resource is not None else 0
        return proc.returncode, proc.stdout, proc.stderr, wall, round(rss_kb / 1024.0, 2)
    except subprocess.TimeoutExpired as exc:
        wall = round(time.monotonic() - t0, 3)
        out = exc.stdout if isinstance(exc.stdout, str) else ""
        err = exc.stderr if isinstance(exc.stderr, str) else ""
        return 124, out, f"TIMEOUT after {timeout_sec}s\n{err}", wall, 0.0


def _framac_common_flags(verker_dir: pathlib.Path, extra_define: str = "-DSPEC") -> list[str]:
    src_dir = verker_dir / "src"
    return [
        "-pp-annot",
        "-no-unicode",
        "-machdep",
        "gcc_x86_64",
        f"-cpp-extra-args=-CC -I{src_dir} {extra_define}",
    ]


def _run_one_wp_target(
    fc_bin: str,
    verker_dir: pathlib.Path,
    entry: dict[str, Any],
    *,
    wp_timeout: int,
    run_smoke: bool,
) -> dict[str, Any]:
    fn_id = str(entry["id"])
    src_rel = str(entry["source"])
    with tempfile.TemporaryDirectory(prefix=f"verker_wp_{fn_id}_") as td:
        tmp = pathlib.Path(td)
        wp_json = tmp / f"{fn_id}.json"
        cmd = [
            fc_bin,
            *_framac_common_flags(verker_dir, "-DSPEC"),
            "-wp",
            "-wp-rte",
            "-wp-model",
            "Typed",
            "-wp-split",
            "-wp-timeout",
            str(wp_timeout),
            "-wp-prover",
            "alt-ergo,cvc5,z3",
            "-wp-cache",
            "none",
            "-wp-report-json",
            str(wp_json),
            str(verker_dir / src_rel),
        ]
        rc, out, err, wall_s, _ = _run_cmd(cmd, cwd=verker_dir, timeout_sec=max(120, wp_timeout * 20))
        combined = out + "\n" + err
        json_stats = parse_wp_json_report(wp_json)
        log_stats = parse_wp_log_summary(combined)
        unsound = scan_wp_unsound_diagnostics(combined)

        smoke_info: dict[str, Any] = {
            "status": "skipped",
            "smoke_goals_total": 0,
            "smoke_goals_passed": 0,
            "smoke_goals_failed": 0,
            "failed_goals": [],
        }
        smoke_wall_s = 0.0
        if run_smoke:
            smoke_json = tmp / f"{fn_id}_smoke.json"
            smoke_cmd = [
                fc_bin,
                *_framac_common_flags(verker_dir, "-DSPEC"),
                "-wp",
                "-wp-rte",
                "-wp-model",
                "Typed",
                "-wp-smoke-tests",
                "-wp-smoke-timeout",
                "2",
                f"-wp-prop={SMOKE_ONLY_PROP}",
                "-wp-prover",
                "alt-ergo,cvc5,z3",
                "-wp-cache",
                "none",
                "-wp-report-json",
                str(smoke_json),
                str(verker_dir / src_rel),
            ]
            s_rc, s_out, s_err, smoke_wall_s, _ = _run_cmd(smoke_cmd, cwd=verker_dir, timeout_sec=120)
            smoke_info = parse_smoke_results(smoke_json, s_out + "\n" + s_err)
            smoke_info["exit_code"] = s_rc
            smoke_info["elapsed_seconds"] = smoke_wall_s

        all_proved = (
            rc == 0
            and log_stats["log_total"] is not None
            and log_stats["log_total"] > 0
            and log_stats["log_proved"] == log_stats["log_total"]
            and json_stats["goals_non_valid"] == 0
            and len(unsound) == 0
        )
        return {
            "id": fn_id,
            "source": src_rel,
            "uses_unproved_axioms": bool(entry.get("uses_unproved_axioms", False)),
            "exit_code": rc,
            "all_proved": all_proved,
            "goals_total_json": json_stats["goals_total"],
            "goals_valid_json": json_stats["goals_valid"],
            "goals_non_valid_json": json_stats["goals_non_valid"],
            "log_proved": log_stats["log_proved"],
            "log_total": log_stats["log_total"],
            "provers": log_stats["provers"],
            "unsound_diagnostic_count": len(unsound),
            "unsound_diagnostics": unsound[:10],
            "error_tail": (err.strip() or out.strip())[-300:] if rc != 0 else "",
            "smoke_tests": smoke_info,
            "elapsed_seconds": wall_s,
        }


def _run_one_eacsl_eva_target(
    fc_bin: str,
    verker_dir: pathlib.Path,
    entry: dict[str, Any],
) -> dict[str, Any]:
    fn_id = str(entry["id"])
    src_path = verker_dir / str(entry["source"])
    link_deps = [verker_dir / "src" / f"{dep}.c" for dep in entry.get("link_deps", [])]
    result: dict[str, Any] = {"id": fn_id, "source": str(entry["source"])}

    with tempfile.TemporaryDirectory(prefix=f"verker_ee_{fn_id}_") as td:
        tmp = pathlib.Path(td)
        # 1. Native DUMMY_MAIN concrete boundary oracle (compile link_deps to .o without -DDUMMY_MAIN)
        if entry.get("has_dummy_main", False):
            bin_path = tmp / fn_id
            dep_objs: list[str] = []
            dep_fail: tuple[int, str] | None = None
            for dep_c in link_deps:
                obj_path = tmp / f"{dep_c.stem}.o"
                d_rc, _, d_err, _, _ = _run_cmd(
                    [
                        "gcc",
                        "-Wall",
                        "-Werror",
                        "-fno-builtin",
                        f"-I{verker_dir / 'src'}",
                        "-c",
                        str(dep_c),
                        "-o",
                        str(obj_path),
                    ],
                    cwd=verker_dir,
                    timeout_sec=30,
                )
                if d_rc != 0:
                    dep_fail = (d_rc, d_err[-200:])
                    break
                dep_objs.append(str(obj_path))
            if dep_fail is not None:
                result["dummy_main"] = {"compiled": False, "exit_code": dep_fail[0], "error": dep_fail[1]}
            else:
                gcc_cmd = [
                    "gcc",
                    "-Wall",
                    "-Werror",
                    "-fno-builtin",
                    "-DDUMMY_MAIN",
                    f"-I{verker_dir / 'src'}",
                    str(src_path),
                    *dep_objs,
                    "-o",
                    str(bin_path),
                ]
                c_rc, _, c_err, _, _ = _run_cmd(gcc_cmd, cwd=verker_dir, timeout_sec=30)
                if c_rc == 0:
                    r_rc, _, r_err, r_wall, _ = _run_cmd([str(bin_path)], cwd=tmp, timeout_sec=15)
                    result["dummy_main"] = {
                        "compiled": True,
                        "exit_code": r_rc,
                        "elapsed_seconds": r_wall,
                        "error": r_err[-200:] if r_rc != 0 else "",
                    }
                else:
                    result["dummy_main"] = {"compiled": False, "exit_code": c_rc, "error": c_err[-200:]}

        # 2. E-ACSL translation check (over DUMMY_MAIN, isolated from WP)
        eacsl_out = tmp / f"{fn_id}_eacsl.c"
        eacsl_cmd = [
            fc_bin,
            "-pp-annot",
            "-no-unicode",
            "-machdep",
            "gcc_x86_64",
            f"-cpp-extra-args=-CC -I{verker_dir / 'src'} -DDUMMY_MAIN",
            "-e-acsl",
            str(src_path),
            *[str(d) for d in link_deps],
            "-then-last",
            "-print",
            "-ocode",
            str(eacsl_out),
        ]
        e_rc, e_out, e_err, e_wall, _ = _run_cmd(eacsl_cmd, cwd=verker_dir, timeout_sec=60)
        result["eacsl"] = {
            "exit_code": e_rc,
            "generated": eacsl_out.is_file() and eacsl_out.stat().st_size > 0,
            "generated_bytes": eacsl_out.stat().st_size if eacsl_out.is_file() else 0,
            "elapsed_seconds": e_wall,
            "error_tail": (e_err.strip() or e_out.strip())[-200:] if e_rc != 0 else "",
        }

        # 3. Standalone Eva over FUZZ_MAIN (strictly never chained into WP)
        if entry.get("has_fuzz_main", False):
            eva_cmd = [
                fc_bin,
                "-pp-annot",
                "-no-unicode",
                "-machdep",
                "gcc_x86_64",
                f"-cpp-extra-args=-CC -I{verker_dir / 'src'} -DFUZZ_MAIN",
                "-eva",
                "-eva-no-builtins-auto",
                "-main",
                "LLVMFuzzerTestOneInput",
                str(src_path),
                *[str(d) for d in link_deps],
            ]
            v_rc, v_out, v_err, v_wall, _ = _run_cmd(eva_cmd, cwd=verker_dir, timeout_sec=60)
            eva_stats = parse_eva_log_summary(v_out + "\n" + v_err)
            result["eva_isolated"] = {
                "exit_code": v_rc,
                "elapsed_seconds": v_wall,
                **eva_stats,
            }
        else:
            result["eva_isolated"] = None

    return result


def run_phase(
    mode: str,
    fc_bin: str,
    manifest: dict[str, Any],
    verker_dir: pathlib.Path,
    out_path: pathlib.Path,
    *,
    jobs: int,
    wp_timeout: int,
) -> dict[str, Any]:
    """Run all three isolated VerKer profiles for one Frama-C binary (vanilla or verified)."""
    t0 = time.monotonic()
    ver_rc, ver_out, _, _, _ = _run_cmd([fc_bin, "-version"], cwd=verker_dir, timeout_sec=15)
    fc_version = ver_out.splitlines()[0].strip() if ver_rc == 0 and ver_out.strip() else f"unknown(rc={ver_rc})"

    proved_entries: list[dict[str, Any]] = list(manifest["proved_functions"])
    hard_entries: list[dict[str, Any]] = list(manifest["wp_hard_fixtures"])

    print(
        f"[verker-bench:{mode}] running wp-rte-proved ({len(proved_entries)} functions, jobs={jobs}, timeout={wp_timeout}s)..."
    )
    wp_proved: list[dict[str, Any]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [
            ex.submit(_run_one_wp_target, fc_bin, verker_dir, e, wp_timeout=wp_timeout, run_smoke=True)
            for e in proved_entries
        ]
        for fut in futs:
            wp_proved.append(fut.result())
    wp_proved.sort(key=lambda r: r["id"])

    print(f"[verker-bench:{mode}] running wp-hard-fixtures ({len(hard_entries)} fixtures)...")
    wp_hard: list[dict[str, Any]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [
            ex.submit(_run_one_wp_target, fc_bin, verker_dir, e, wp_timeout=min(wp_timeout, 10), run_smoke=False)
            for e in hard_entries
        ]
        for fut in futs:
            res = fut.result()
            res["obstacle"] = next(h["obstacle"] for h in hard_entries if h["id"] == res["id"])
            wp_hard.append(res)
    wp_hard.sort(key=lambda r: r["id"])

    print(f"[verker-bench:{mode}] running eacsl-and-eva-isolated ({len(proved_entries)} functions)...")
    eacsl_eva: list[dict[str, Any]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(_run_one_eacsl_eva_target, fc_bin, verker_dir, e) for e in proved_entries]
        for fut in futs:
            eacsl_eva.append(fut.result())
    eacsl_eva.sort(key=lambda r: r["id"])

    payload = {
        "mode": mode,
        "tool": fc_bin,
        "frama_c_version": fc_version,
        "elapsed_seconds": round(time.monotonic() - t0, 3),
        "wp_rte_proved": wp_proved,
        "wp_hard_fixtures": wp_hard,
        "eacsl_and_eva_isolated": eacsl_eva,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes((json.dumps(payload, indent=2) + "\n").encode("utf-8"))
    proved_ok = sum(1 for r in wp_proved if r["all_proved"])
    print(f"[verker-bench:{mode}] done in {payload['elapsed_seconds']}s: wp-rte-proved={proved_ok}/{len(wp_proved)}")
    return payload


def compare_phases(
    manifest: dict[str, Any],
    vanilla: dict[str, Any],
    verified: dict[str, Any],
    *,
    vanilla_commit: str,
    verified_commit: str,
) -> dict[str, Any]:
    """Build head-to-head vanilla vs. verified VerKer comparison report."""
    van_wp = {r["id"]: r for r in vanilla["wp_rte_proved"]}
    ver_wp = {r["id"]: r for r in verified["wp_rte_proved"]}
    van_hard = {r["id"]: r for r in vanilla["wp_hard_fixtures"]}
    ver_hard = {r["id"]: r for r in verified["wp_hard_fixtures"]}
    van_ee = {r["id"]: r for r in vanilla["eacsl_and_eva_isolated"]}
    ver_ee = {r["id"]: r for r in verified["eacsl_and_eva_isolated"]}

    wp_pairs: list[dict[str, Any]] = []
    wall_ratios: list[float] = []
    for fid in sorted(van_wp):
        a, b = van_wp[fid], ver_wp[fid]
        ratio = round(b["elapsed_seconds"] / a["elapsed_seconds"], 4) if a["elapsed_seconds"] > 0 else None
        if ratio is not None:
            wall_ratios.append(ratio)
        wp_pairs.append(
            {
                "id": fid,
                "uses_unproved_axioms": a["uses_unproved_axioms"],
                "vanilla": a,
                "verified": b,
                "goals_proved_delta": (b["log_proved"] or 0) - (a["log_proved"] or 0),
                "goals_total_delta": (b["log_total"] or 0) - (a["log_total"] or 0),
                "wall_ratio": ratio,
            }
        )

    hard_pairs = [
        {
            "id": fid,
            "obstacle": van_hard[fid]["obstacle"],
            "vanilla": van_hard[fid],
            "verified": ver_hard[fid],
            "goals_proved_delta": (ver_hard[fid]["log_proved"] or 0) - (van_hard[fid]["log_proved"] or 0),
            "goals_total_delta": (ver_hard[fid]["log_total"] or 0) - (van_hard[fid]["log_total"] or 0),
        }
        for fid in sorted(van_hard)
    ]

    ee_pairs: list[dict[str, Any]] = []
    eva_alarm_deltas: list[dict[str, Any]] = []
    for fid in sorted(van_ee):
        a, b = van_ee[fid], ver_ee[fid]
        alarm_delta = None
        if a["eva_isolated"] and b["eva_isolated"]:
            alarm_delta = b["eva_isolated"]["alarms"] - a["eva_isolated"]["alarms"]
            if alarm_delta != 0:
                eva_alarm_deltas.append({"id": fid, "alarm_delta": alarm_delta})
        ee_pairs.append({"id": fid, "vanilla": a, "verified": b, "eva_alarm_delta": alarm_delta})

    summary = {
        "proved_targets_total": len(wp_pairs),
        "axiom_free_targets": sum(1 for p in wp_pairs if not p["uses_unproved_axioms"]),
        "axiom_bearing_targets": sum(1 for p in wp_pairs if p["uses_unproved_axioms"]),
        "vanilla_wp_all_proved": sum(1 for p in wp_pairs if p["vanilla"]["all_proved"]),
        "verified_wp_all_proved": sum(1 for p in wp_pairs if p["verified"]["all_proved"]),
        "vanilla_wp_goals_proved": sum((p["vanilla"]["log_proved"] or 0) for p in wp_pairs),
        "vanilla_wp_goals_total": sum((p["vanilla"]["log_total"] or 0) for p in wp_pairs),
        "verified_wp_goals_proved": sum((p["verified"]["log_proved"] or 0) for p in wp_pairs),
        "verified_wp_goals_total": sum((p["verified"]["log_total"] or 0) for p in wp_pairs),
        "vanilla_unsound_diagnostic_targets": sum(1 for p in wp_pairs if p["vanilla"]["unsound_diagnostic_count"] > 0),
        "verified_unsound_diagnostic_targets": sum(
            1 for p in wp_pairs if p["verified"]["unsound_diagnostic_count"] > 0
        ),
        "vanilla_smoke_passed": sum(1 for p in wp_pairs if p["vanilla"]["smoke_tests"]["status"] == "passed"),
        "verified_smoke_passed": sum(1 for p in wp_pairs if p["verified"]["smoke_tests"]["status"] == "passed"),
        "vanilla_smoke_failed": sum(1 for p in wp_pairs if p["vanilla"]["smoke_tests"]["status"] == "failed"),
        "verified_smoke_failed": sum(1 for p in wp_pairs if p["verified"]["smoke_tests"]["status"] == "failed"),
        "wp_wall_ratio_median": round(statistics.median(wall_ratios), 4) if wall_ratios else None,
        "wp_hard_fixtures_total": len(hard_pairs),
        "dummy_main_passed": sum(1 for p in ee_pairs if p["verified"].get("dummy_main", {}).get("exit_code") == 0),
        "vanilla_eacsl_ok": sum(1 for p in ee_pairs if p["vanilla"]["eacsl"]["exit_code"] == 0),
        "verified_eacsl_ok": sum(1 for p in ee_pairs if p["verified"]["eacsl"]["exit_code"] == 0),
        "eva_isolated_targets": sum(1 for p in ee_pairs if p["verified"]["eva_isolated"] is not None),
        "vanilla_eva_ok": sum(
            1
            for p in ee_pairs
            if p["vanilla"]["eva_isolated"] is not None and p["vanilla"]["eva_isolated"]["exit_code"] == 0
        ),
        "verified_eva_ok": sum(
            1
            for p in ee_pairs
            if p["verified"]["eva_isolated"] is not None and p["verified"]["eva_isolated"]["exit_code"] == 0
        ),
        "eva_alarm_delta_targets": eva_alarm_deltas,
    }

    return {
        "schema_version": "1.0",
        "metadata": {
            "docker_image": manifest["docker_image"],
            "source": manifest["source"],
            "vanilla_version": vanilla["frama_c_version"],
            "verified_version": verified["frama_c_version"],
            "vanilla_commit": vanilla_commit,
            "verified_commit": verified_commit,
            "vanilla_elapsed_seconds": vanilla["elapsed_seconds"],
            "verified_elapsed_seconds": verified["elapsed_seconds"],
        },
        "summary": summary,
        "wp_rte_proved": wp_pairs,
        "wp_hard_fixtures": hard_pairs,
        "eacsl_and_eva_isolated": ee_pairs,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Offline VerKer WP + RTE + E-ACSL + isolated Eva benchmark runner.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_run = sub.add_parser("run-phase", help="Run all 3 VerKer profiles for vanilla or verified Frama-C.")
    p_run.add_argument("mode", choices=("vanilla", "verified"))
    p_run.add_argument("manifest", type=pathlib.Path)
    p_run.add_argument("verker_dir", type=pathlib.Path)
    p_run.add_argument("out_json", type=pathlib.Path)
    p_run.add_argument("--fc-bin", default="frama-c")
    p_run.add_argument("--jobs", type=int, default=4)
    p_run.add_argument("--wp-timeout", type=int, default=15)

    p_cmp = sub.add_parser("compare", help="Compare vanilla and verified VerKer phase JSON reports.")
    p_cmp.add_argument("manifest", type=pathlib.Path)
    p_cmp.add_argument("vanilla_json", type=pathlib.Path)
    p_cmp.add_argument("verified_json", type=pathlib.Path)
    p_cmp.add_argument("out_json", type=pathlib.Path)
    p_cmp.add_argument("--vanilla-commit", default="unknown")
    p_cmp.add_argument("--verified-commit", default="unknown")

    args = parser.parse_args(argv)
    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))

    if args.cmd == "run-phase":
        run_phase(
            args.mode,
            args.fc_bin,
            manifest,
            args.verker_dir,
            args.out_json,
            jobs=args.jobs,
            wp_timeout=args.wp_timeout,
        )
        return 0

    vanilla = json.loads(args.vanilla_json.read_text(encoding="utf-8"))
    verified = json.loads(args.verified_json.read_text(encoding="utf-8"))
    report = compare_phases(
        manifest,
        vanilla,
        verified,
        vanilla_commit=args.vanilla_commit,
        verified_commit=args.verified_commit,
    )
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(f"[verker-bench] wrote {args.out_json}: summary={json.dumps(report['summary'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
