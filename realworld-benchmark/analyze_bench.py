#!/usr/bin/env python3
"""Offline real-world benchmark runner, parser, and head-to-head comparator
for vanilla Frama-C 35.0~~dev vs. frama-c-verified (Unified Drop-in v4 / v5 + Stage B/C)."""

from __future__ import annotations

import argparse
import concurrent.futures
import csv
import json
import math
import os
import pathlib
import re
import signal
import statistics
import subprocess
import sys
import time
from typing import Any

_BENCH_DIR = pathlib.Path(__file__).resolve().parent
if str(_BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(_BENCH_DIR))

from domain_heuristics import (  # noqa: E402
    BASE_DOMAIN,
    CANDIDATE_DOMAINS,
    DomainEvalRecord,
    analyze_domain_sweep_anomalies,
    canonical_domain_subset,
    compute_pareto_frontier,
    cost_aware_decremental_search,
    cost_aware_incremental_search,
    extract_ocaml_backtrace,
    format_eva_domains_flag,
    minimize_failure_subset,
)

PROFILES = (
    "core-eva-rte",
    "full-domains-eva",
    "full-domains-eva-no-multidim",
    "wp-and-slicing",
)

VANILLA_DOMAINS_ALL = "cvalue,sign,equality,symbolic-locations,taint,octagon,gauges,bitwise,multidim"
VERIFIED_DOMAINS_ALL = (
    "cvalue,verified-sign,verified-equality,verified-symbolic-locs,"
    "verified-taint,verified-octagon,verified-gauges,verified-bitwise,verified-multidim"
)
VANILLA_DOMAINS_NO_MD = "cvalue,sign,equality,symbolic-locations,taint,octagon,gauges,bitwise"
VERIFIED_DOMAINS_NO_MD = (
    "cvalue,verified-sign,verified-equality,verified-symbolic-locs,"
    "verified-taint,verified-octagon,verified-gauges,verified-bitwise"
)

SINGLE_DOMAIN_PAIRS: tuple[tuple[str, str, str], ...] = (
    ("sign", "cvalue,sign", "cvalue,verified-sign"),
    ("equality", "cvalue,equality", "cvalue,verified-equality"),
    ("symbolic-locs", "cvalue,symbolic-locations", "cvalue,verified-symbolic-locs"),
    ("taint", "cvalue,taint", "cvalue,verified-taint"),
    ("octagon", "cvalue,octagon", "cvalue,verified-octagon"),
    ("gauges", "cvalue,gauges", "cvalue,verified-gauges"),
    ("bitwise", "cvalue,bitwise", "cvalue,verified-bitwise"),
    ("multidim", "cvalue,multidim", "cvalue,verified-multidim"),
)

ABLATION_TARGET_IDS = (
    "oscs_libspng",
    "oscs_papabench",
    "freertos_kernel",
    "sqlite_core_50k",
)

VERIFIED_PLUGINS_ORDER = (
    "dropin_profile.cmxs",
    "dropin_common.cmxs",
    "verified_sign.cmxs",
    "verified_equality.cmxs",
    "verified_taint.cmxs",
    "verified_symbolic_locs.cmxs",
    "verified_octagon.cmxs",
    "verified_gauges.cmxs",
    "verified_bitwise.cmxs",
    "verified_multidim.cmxs",
)

PROPERTY_STATUS_KEYS = (
    "Valid",
    "Valid under hypotheses",
    "Unknown",
    "Invalid",
    "Invalid under hypotheses",
    "Considered valid",
    "Dead code",
)

# Soundness ordering: higher rank means MORE permissive/stronger claim by analyzer
# (Valid / Dead code are strongest claims; Unknown is conservative/sound fallback).
STRENGTH_RANK: dict[str, int] = {
    "Unknown": 0,
    "Invalid under hypotheses": 1,
    "Invalid": 2,
    "Valid under hypotheses": 3,
    "Considered valid": 4,
    "Valid": 5,
    "Dead code": 6,
}

LOC_BUCKETS = ("<5k", "5k-15k", "15k-30k", "30k-50k+")

# Fail-closed WP diagnostic patterns adapted from evdenis/verker:
# Frama-C exits 0 even when WP skips obligations or falls back to weaker
# memory/assigns assumptions. Any match in WP output flags a soundness-tier warning.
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


def scan_wp_unsound_diagnostics(log_text: str) -> list[str]:
    """Return unique lines in Frama-C WP output matching soundness-degrading diagnostics."""
    hits: list[str] = []
    seen: set[str] = set()
    for line in log_text.splitlines():
        if _WP_UNSOUND_RE.search(line):
            stripped = line.strip()
            if stripped not in seen:
                seen.add(stripped)
                hits.append(stripped)
    return hits


def subst_work_dir(value: str, work_dir: str) -> str:
    return value.replace("{WORK_DIR}", work_dir)


def load_manifest(path: pathlib.Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))  # type: ignore[no-any-return]


def build_base_args(target: dict[str, Any], work_dir: str) -> tuple[list[str], str]:
    cwd = subst_work_dir(str(target["workdir"]), work_dir)
    args: list[str] = ["-no-unicode", "-machdep", str(target["machdep"])]
    cpp_extra = subst_work_dir(str(target.get("cpp_extra_args", "")), work_dir).strip()
    if cpp_extra:
        args.append(f"-cpp-extra-args={cpp_extra}")
    for flag in target.get("fc_flags", []):
        args.append(subst_work_dir(str(flag), work_dir))
    for src in target["sources_files"]:
        args.append(subst_work_dir(str(src), work_dir))
    return args, cwd


def build_load_modules(
    mode: str,
    plugin_dir: str,
    profile: str,
    builtin_eva_domains: bool = False,
) -> list[str]:
    if not plugin_dir:
        return []
    pdir = pathlib.Path(plugin_dir)
    if (
        mode == "verified"
        and not builtin_eva_domains
        and (profile.startswith("full-domains-eva") or profile.startswith("ablation-") or profile.startswith("sweep-"))
    ):
        mods = [str(pdir / name) for name in VERIFIED_PLUGINS_ORDER]
    else:
        prof_mod = pdir / "dropin_profile.cmxs"
        if not prof_mod.exists():
            return []
        mods = [str(prof_mod)]
    return ["-load-module", ",".join(mods)]


def build_profile_args(
    mode: str,
    target: dict[str, Any],
    profile: str,
    csv_path: pathlib.Path,
) -> list[str]:
    if profile == "core-eva-rte":
        return [
            "-rte",
            "-then",
            "-eva",
            "-eva-domains",
            "cvalue",
            "-then",
            "-report-csv",
            str(csv_path),
        ]
    if profile == "full-domains-eva":
        doms = VERIFIED_DOMAINS_ALL if mode == "verified" else VANILLA_DOMAINS_ALL
        return [
            "-eva",
            "-eva-domains",
            doms,
            "-then",
            "-report-csv",
            str(csv_path),
        ]
    if profile == "full-domains-eva-no-multidim":
        doms = VERIFIED_DOMAINS_NO_MD if mode == "verified" else VANILLA_DOMAINS_NO_MD
        return [
            "-eva",
            "-eva-domains",
            doms,
            "-then",
            "-report-csv",
            str(csv_path),
        ]
    if profile == "wp-and-slicing":
        pcfg = target["profiles"]["wp-and-slicing"]
        wp_fct = str(pcfg.get("wp_fct", "main"))
        return [
            "-eva",
            "-eva-domains",
            "cvalue",
            "-then",
            "-wp",
            "-wp-fct",
            wp_fct,
            "-wp-prover",
            "qed,alt-ergo",
            "-wp-timeout",
            "5",
            "-wp-steps",
            "5000",
            "-then",
            "-report-csv",
            str(csv_path),
            "-then",
            "-deps",
            "-pdg",
            "-sparecode-analysis",
        ]
    if profile.startswith("ablation-"):
        dom_key = profile[len("ablation-") :]
        for key, van_dom, ver_dom in SINGLE_DOMAIN_PAIRS:
            if key == dom_key:
                doms = ver_dom if mode == "verified" else van_dom
                return [
                    "-eva",
                    "-eva-domains",
                    doms,
                    "-then",
                    "-report-csv",
                    str(csv_path),
                ]
    raise ValueError(f"Unknown profile: {profile}")


def signal_name_from_rc(rc: int, stderr: str) -> str | None:
    m = re.search(r"Command terminated by signal (\d+)", stderr)
    sig_num: int | None = None
    if m:
        sig_num = int(m.group(1))
    elif rc < 0:
        sig_num = -rc
    elif rc > 128 and rc != 124:
        sig_num = rc - 128
    if sig_num is None:
        return None
    try:
        return signal.Signals(sig_num).name
    except ValueError:
        return f"SIG{sig_num}"


def classify_exception(stdout: str, stderr: str, rc: int) -> tuple[str | None, str]:
    combined = stdout + "\n" + stderr
    if rc == 124:
        return "Timeout", "Execution exceeded hard timeout guard (exit 124)"
    patterns = (
        ("Assert_failure", r"Assert_failure[^\n]*"),
        ("Z.Overflow", r"Z\.Overflow[^\n]*"),
        ("Invalid_argument", r"Invalid_argument[^\n]*"),
        ("Stack_overflow", r"Stack_overflow[^\n]*"),
        ("Not_found", r"Not_found[^\n]*"),
        ("Division_by_zero", r"Division_by_zero[^\n]*"),
        ("AbortFatal", r"AbortFatal[^\n]*|fatal error[^\n]*|Current source was:[^\n]*"),
        ("Unexpected_error", r"Unexpected error[^\n]*|Fatal error: exception [^\n]*"),
        ("User_error", r"\[(?:kernel|eva)[^\]]*\][^\n]*User Error:[^\n]*(?:\n[ \t]+[^\n]+)?"),
    )
    for cls, pat in patterns:
        m = re.search(pat, combined)
        if m:
            idx = max(0, m.start() - 120)
            excerpt = combined[idx : m.end() + 240].strip().replace("\n", " | ")
            return cls, excerpt[:400]
    if rc != 0:
        tail = " | ".join(line.strip() for line in combined.splitlines()[-6:] if line.strip())
        return f"ExitCode_{rc}", tail[:400]
    return None, ""


def parse_time_v(stderr: str) -> tuple[float | None, float | None, float | None]:
    rss_mib: float | None = None
    user_s: float | None = None
    sys_s: float | None = None
    m_rss = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", stderr)
    if m_rss:
        rss_mib = round(int(m_rss.group(1)) / 1024.0, 2)
    m_u = re.search(r"User time \(seconds\):\s*([0-9.]+)", stderr)
    if m_u:
        user_s = float(m_u.group(1))
    m_s = re.search(r"System time \(seconds\):\s*([0-9.]+)", stderr)
    if m_s:
        sys_s = float(m_s.group(1))
    return rss_mib, user_s, sys_s


def parse_report_csv(
    csv_path: pathlib.Path,
) -> tuple[dict[str, int], dict[str, str]]:
    counts: dict[str, int] = {k: 0 for k in PROPERTY_STATUS_KEYS}
    counts["other"] = 0
    counts["total"] = 0
    props: dict[str, str] = {}
    if not csv_path.exists():
        return counts, props
    text = csv_path.read_text(encoding="utf-8", errors="replace")
    reader = csv.DictReader(text.splitlines(), delimiter="\t")
    seen_keys: dict[str, int] = {}
    for row in reader:
        status = (row.get("status") or "").strip()
        if status in counts:
            counts[status] += 1
        else:
            counts["other"] += 1
        counts["total"] += 1
        base_key = (
            f"{row.get('file', '').strip()}:{row.get('line', '').strip()}:"
            f"{row.get('function', '').strip()}:{row.get('property kind', '').strip()}:"
            f"{row.get('property', '').strip()}"
        )
        occ = seen_keys.get(base_key, 0)
        seen_keys[base_key] = occ + 1
        key = base_key if occ == 0 else f"{base_key}#{occ}"
        props[key] = status
    return counts, props


def parse_eva_and_wp_stdout(stdout: str) -> dict[str, Any]:
    info: dict[str, Any] = {
        "functions_analyzed": None,
        "functions_total": None,
        "statements_reached": None,
        "statements_total": None,
        "alarms_total": 0,
        "alarms_by_category": {},
        "sure_alarms": 0,
        "wp_goals_total": 0,
        "wp_goals_proved": 0,
        "wp_goals_qed": 0,
        "wp_goals_alt_ergo": 0,
        "wp_goals_timeout": 0,
        "wp_goals_unknown": 0,
        "wp_unsound_diagnostics": [],
        "wp_unsound_count": 0,
        "pdg_computed": False,
        "sparecode_ok": False,
    }
    m_fn = re.search(r"(\d+)\s+functions?\s+analyzed\s+\(out of (\d+)\)", stdout)
    if m_fn:
        info["functions_analyzed"] = int(m_fn.group(1))
        info["functions_total"] = int(m_fn.group(2))
    m_st = re.search(
        r"In these functions,\s+(\d+)\s+statements?\s+reached\s+\(out of (\d+)\)",
        stdout,
    )
    if m_st:
        info["statements_reached"] = int(m_st.group(1))
        info["statements_total"] = int(m_st.group(2))
    m_al = re.search(r"(\d+)\s+alarms?\s+generated by the analysis:", stdout)
    if m_al:
        info["alarms_total"] = int(m_al.group(1))
        tail = stdout[m_al.end() :]
        cats: dict[str, int] = {}
        for line in tail.splitlines():
            s = line.strip()
            if s.startswith("---") or "sure alarm" in s or not s:
                if s.startswith("---"):
                    break
                continue
            mc = re.match(r"(\d+)\s+(.+)$", s)
            if mc:
                cats[mc.group(2).strip()] = int(mc.group(1))
        info["alarms_by_category"] = cats
    m_sure = re.search(r"(\d+)\s+of them (?:is a|are) sure alarms?", stdout)
    if m_sure:
        info["sure_alarms"] = int(m_sure.group(1))

    # WP summary: "[wp] Proved goals:   12 / 14"
    m_wp = re.search(r"\[wp\]\s+Proved goals:\s+(\d+)\s*/\s*(\d+)", stdout)
    if m_wp:
        info["wp_goals_proved"] = int(m_wp.group(1))
        info["wp_goals_total"] = int(m_wp.group(2))
    m_qed = re.search(r"Qed:\s+(\d+)", stdout)
    if m_qed:
        info["wp_goals_qed"] = int(m_qed.group(1))
    m_ae = re.search(r"Alt-Ergo[^:]*:\s+(\d+)", stdout)
    if m_ae:
        info["wp_goals_alt_ergo"] = int(m_ae.group(1))
    m_to = re.search(r"Timeout:\s+(\d+)", stdout)
    if m_to:
        info["wp_goals_timeout"] = int(m_to.group(1))
    m_un = re.search(r"Unknown:\s+(\d+)", stdout)
    if m_un:
        info["wp_goals_unknown"] = int(m_un.group(1))
    wp_unsound = scan_wp_unsound_diagnostics(stdout)
    info["wp_unsound_diagnostics"] = wp_unsound
    info["wp_unsound_count"] = len(wp_unsound)

    if "[pdg]" in stdout:
        info["pdg_computed"] = True
    if "[sparecode] remove unused code: done" in stdout:
        info["sparecode_ok"] = True
    return info


def run_single_invocation(
    cmd: list[str],
    cwd: str,
    timeout_s: int,
    gc_path: pathlib.Path,
) -> dict[str, Any]:
    if gc_path.exists():
        gc_path.unlink()
    env = os.environ.copy()
    env["DROPIN_GC_OUT"] = str(gc_path)
    wrapped = ["timeout", str(timeout_s), "/usr/bin/time", "-v", *cmd]
    t0 = time.monotonic()
    proc = subprocess.run(
        wrapped,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        errors="replace",
    )
    wall_s = time.monotonic() - t0
    rss_mib, user_s, sys_s = parse_time_v(proc.stderr)
    gc_data: dict[str, Any] | None = None
    if gc_path.exists():
        try:
            gc_data = json.loads(gc_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            gc_data = None
    return {
        "exit_code": proc.returncode,
        "wall_s": round(wall_s, 4),
        "rss_mib": rss_mib,
        "user_s": user_s,
        "sys_s": sys_s,
        "gc": gc_data,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


def geomean(vals: list[float]) -> float | None:
    pos = [v for v in vals if v > 0.0]
    if not pos:
        return None
    return round(math.exp(sum(math.log(v) for v in pos) / len(pos)), 4)


def aggregate_gc(gc_list: list[dict[str, Any]]) -> dict[str, float] | None:
    if not gc_list:
        return None
    keys = (
        "minor_words",
        "promoted_words",
        "major_words",
        "minor_collections",
        "major_collections",
        "compactions",
        "heap_words",
        "top_heap_words",
    )
    out: dict[str, float] = {}
    for k in keys:
        vals = [float(g[k]) for g in gc_list if k in g]
        if vals:
            out[k] = round(statistics.median(vals), 1)
    return out


def execute_pair(
    mode: str,
    target: dict[str, Any],
    profile: str,
    work_dir: str,
    plugin_dir: str,
    out_dir: pathlib.Path,
    reps_override: int | None,
    builtin_eva_domains: bool = False,
) -> dict[str, Any]:
    tid = str(target["id"])
    timeout_s = int(target.get("timeout_seconds", 300))
    log_dir = out_dir / "logs"
    csv_dir = out_dir / "csv"
    prop_dir = out_dir / "props"
    gc_dir = out_dir / "gc"
    for d in (log_dir, csv_dir, prop_dir, gc_dir):
        d.mkdir(parents=True, exist_ok=True)

    base_args, cwd = build_base_args(target, work_dir)
    mod_args = build_load_modules(mode, plugin_dir, profile, builtin_eva_domains=builtin_eva_domains)
    csv_path = csv_dir / f"{tid}__{profile}.csv"
    prof_args = build_profile_args(mode, target, profile, csv_path)
    cmd = ["frama-c", *mod_args, *base_args, *prof_args]

    # Run 0: warm-up + functional / stability capture
    gc0 = gc_dir / f"{tid}__{profile}__r0.json"
    if csv_path.exists():
        csv_path.unlink()
    r0 = run_single_invocation(cmd, cwd, timeout_s, gc0)

    (log_dir / f"{tid}__{profile}.stdout.log").write_text(r0["stdout"], encoding="utf-8", errors="replace")
    (log_dir / f"{tid}__{profile}.stderr.log").write_text(r0["stderr"], encoding="utf-8", errors="replace")

    rc = int(r0["exit_code"])
    sig = signal_name_from_rc(rc, r0["stderr"])
    exc_cls, exc_excerpt = classify_exception(r0["stdout"], r0["stderr"], rc)
    status_counts, props_map = parse_report_csv(csv_path)
    eva_wp = parse_eva_and_wp_stdout(r0["stdout"])

    # Persist property map separately to keep phase summary fast
    (prop_dir / f"{tid}__{profile}.json").write_text(json.dumps(props_map, indent=2, sort_keys=True), encoding="utf-8")

    timed_walls: list[float] = []
    timed_rss: list[float] = []
    timed_gcs: list[dict[str, Any]] = []

    if rc == 0:
        if reps_override is not None:
            n_reps = reps_override
        else:
            n_reps = 2 if float(r0["wall_s"]) > 60.0 else 3
        for idx in range(1, n_reps + 1):
            gci = gc_dir / f"{tid}__{profile}__r{idx}.json"
            ri = run_single_invocation(cmd, cwd, timeout_s, gci)
            if int(ri["exit_code"]) == 0:
                timed_walls.append(float(ri["wall_s"]))
                if ri["rss_mib"] is not None:
                    timed_rss.append(float(ri["rss_mib"]))
                if ri["gc"] is not None:
                    timed_gcs.append(ri["gc"])
        if not timed_walls:
            timed_walls.append(float(r0["wall_s"]))
        if not timed_rss and r0["rss_mib"] is not None:
            timed_rss.append(float(r0["rss_mib"]))
        if not timed_gcs and r0["gc"] is not None:
            timed_gcs.append(r0["gc"])
    else:
        if r0["rss_mib"] is not None:
            timed_rss.append(float(r0["rss_mib"]))
        if r0["gc"] is not None:
            timed_gcs.append(r0["gc"])

    result: dict[str, Any] = {
        "target_id": tid,
        "profile": profile,
        "mode": mode,
        "exit_code": rc,
        "timed_out": rc == 124,
        "signal": sig,
        "exception_class": exc_cls,
        "exception_excerpt": exc_excerpt,
        "warmup_wall_s": r0["wall_s"],
        "timed_wall_runs_s": timed_walls,
        "wall_median_s": (round(statistics.median(timed_walls), 4) if timed_walls else None),
        "wall_geomean_s": geomean(timed_walls),
        "wall_min_s": round(min(timed_walls), 4) if timed_walls else None,
        "wall_max_s": round(max(timed_walls), 4) if timed_walls else None,
        "rss_mib_runs": timed_rss,
        "rss_mib_median": (round(statistics.median(timed_rss), 2) if timed_rss else None),
        "rss_mib_max": round(max(timed_rss), 2) if timed_rss else None,
        "gc_median": aggregate_gc(timed_gcs),
        "property_statuses": status_counts,
        "eva_wp": eva_wp,
        "props_file": f"props/{tid}__{profile}.json",
    }
    return result


def cmd_metrics(args: argparse.Namespace) -> int:
    manifest = load_manifest(pathlib.Path(args.manifest))
    work_dir = args.work_dir
    out_metrics: dict[str, dict[str, int]] = {}

    def measure_one(target: dict[str, Any]) -> tuple[str, dict[str, int]]:
        tid = str(target["id"])
        base_args, cwd = build_base_args(target, work_dir)
        cmd = ["timeout", "120", "frama-c", *base_args, "-metrics"]
        proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, errors="replace")
        sloc = 0
        funcs = 0
        globs = 0
        m_s = re.search(r"Sloc\s*=\s*(\d+)", proc.stdout)
        if m_s:
            sloc = int(m_s.group(1))
        m_f = re.search(r"Function\s*=\s*(\d+)", proc.stdout)
        if m_f:
            funcs = int(m_f.group(1))
        m_g = re.search(r"Global variables\s*=\s*(\d+)", proc.stdout)
        if m_g:
            globs = int(m_g.group(1))

        # Measure raw LoC for non-OSCS targets accurately from actual files
        raw_loc = int(target.get("raw_loc", 0))
        if target["family"] != "oscs":
            total_lines = 0
            for sf in target["sources_files"]:
                p = pathlib.Path(subst_work_dir(str(sf), work_dir))
                if p.exists():
                    total_lines += len(p.read_bytes().splitlines())
            if tid == "sqlite_core_50k":
                sl = pathlib.Path("/tmp/sqlite_gen/sqlite_core_slice.c")
                if sl.exists():
                    total_lines += len(sl.read_bytes().splitlines())
            elif tid == "musl_string":
                ms_dir = pathlib.Path("/home/opam/corpus/musl/src/string")
                for fn in (
                    "memcpy.c",
                    "memmove.c",
                    "memset.c",
                    "memcmp.c",
                    "memchr.c",
                    "strlen.c",
                    "strchrnul.c",
                    "strchr.c",
                    "strcmp.c",
                    "strncmp.c",
                    "stpcpy.c",
                    "strcpy.c",
                    "stpncpy.c",
                    "strncpy.c",
                    "strncat.c",
                    "strcspn.c",
                    "strspn.c",
                    "strstr.c",
                ):
                    f = ms_dir / fn
                    if f.exists():
                        total_lines += len(f.read_bytes().splitlines())
            elif tid == "freertos_kernel":
                for fn in (
                    "FreeRTOS.h",
                    "list.h",
                    "task.h",
                    "queue.h",
                    "timers.h",
                    "event_groups.h",
                    "stream_buffer.h",
                    "portable.h",
                    "projdefs.h",
                ):
                    h = pathlib.Path("/home/opam/corpus/freertos/include") / fn
                    if h.exists():
                        total_lines += len(h.read_bytes().splitlines())
            elif tid == "mbedtls_core":
                for fn in (
                    "aes.h",
                    "sha256.h",
                    "sha512.h",
                    "chacha20.h",
                    "poly1305.h",
                    "chachapoly.h",
                    "constant_time.h",
                    "platform_util.h",
                    "platform.h",
                    "asn1.h",
                    "bignum.h",
                    "md.h",
                    "cipher.h",
                ):
                    h = pathlib.Path("/home/opam/corpus/mbedtls/include/mbedtls") / fn
                    if h.exists():
                        total_lines += len(h.read_bytes().splitlines())
            elif tid == "tweetnacl_crypto":
                h = pathlib.Path("/home/opam/corpus/tweetnacl/tweetnacl.h")
                if h.exists():
                    total_lines += len(h.read_bytes().splitlines())
            raw_loc = total_lines

        return tid, {
            "raw_loc": raw_loc,
            "cil_statements": sloc,
            "cil_functions": funcs,
            "cil_globals": globs,
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        for tid, m in ex.map(measure_one, manifest["targets"]):
            out_metrics[tid] = m
            print(
                f"[metrics] {tid:18s} raw_loc={m['raw_loc']:6d} "
                f"cil_stmts={m['cil_statements']:6d} funcs={m['cil_functions']:4d} "
                f"globals={m['cil_globals']:4d}",
                flush=True,
            )

    pathlib.Path(args.out_json).write_text(json.dumps(out_metrics, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0


def cmd_run_phase(args: argparse.Namespace) -> int:
    manifest = load_manifest(pathlib.Path(args.manifest))
    out_dir = pathlib.Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    tasks: list[tuple[dict[str, Any], str]] = []
    skipped: list[dict[str, Any]] = []
    for target in manifest["targets"]:
        if args.targets and target["id"] not in args.targets:
            continue
        for prof in PROFILES:
            if args.profiles and prof not in args.profiles:
                continue
            pcfg = target["profiles"].get(prof, {"enabled": False})
            if pcfg.get("enabled", False):
                tasks.append((target, prof))
            else:
                skipped.append(
                    {
                        "target_id": target["id"],
                        "profile": prof,
                        "mode": args.mode,
                        "skipped": True,
                        "skip_reason": pcfg.get("skip_reason", "disabled in manifest"),
                    }
                )

    results: list[dict[str, Any]] = []
    jobs = max(1, int(args.jobs))
    print(
        f"[{args.mode}] starting {len(tasks)} (target, profile) pairs with jobs={jobs}",
        flush=True,
    )

    def _run(item: tuple[dict[str, Any], str]) -> dict[str, Any]:
        tgt, prof = item
        res = execute_pair(
            args.mode,
            tgt,
            prof,
            args.work_dir,
            args.plugin_dir,
            out_dir,
            args.reps,
            builtin_eva_domains=bool(args.builtin_eva_domains),
        )
        print(
            f"[{args.mode}] {res['target_id']:18s} {prof:28s} "
            f"rc={res['exit_code']:3d} wall={str(res['wall_median_s']):7s}s "
            f"rss={str(res['rss_mib_median']):7s}MiB "
            f"alarms={res['eva_wp']['alarms_total']:4d} "
            f"exc={res['exception_class'] or '-'}",
            flush=True,
        )
        return res

    if jobs == 1:
        for item in tasks:
            results.append(_run(item))
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            for res in ex.map(_run, tasks):
                results.append(res)

    # Optional per-domain hotspot ablation on 4 representative scaling targets
    ablation_results: list[dict[str, Any]] = []
    if args.with_ablation:
        ab_tasks: list[tuple[dict[str, Any], str]] = []
        target_by_id = {str(t["id"]): t for t in manifest["targets"]}
        for tid in ABLATION_TARGET_IDS:
            if tid in target_by_id:
                for dom_key, _, _ in SINGLE_DOMAIN_PAIRS:
                    ab_tasks.append((target_by_id[tid], f"ablation-{dom_key}"))
        print(
            f"[{args.mode}] starting {len(ab_tasks)} per-domain ablation runs with jobs={jobs}",
            flush=True,
        )
        ab_reps = 2 if args.reps is None else args.reps

        def _run_ab(item: tuple[dict[str, Any], str]) -> dict[str, Any]:
            tgt, prof = item
            res = execute_pair(
                args.mode,
                tgt,
                prof,
                args.work_dir,
                args.plugin_dir,
                out_dir,
                ab_reps,
                builtin_eva_domains=bool(args.builtin_eva_domains),
            )
            print(
                f"[{args.mode}:ab] {res['target_id']:16s} {prof:24s} "
                f"rc={res['exit_code']:3d} wall={str(res['wall_median_s']):7s}s "
                f"rss={str(res['rss_mib_median']):7s}MiB",
                flush=True,
            )
            return res

        if jobs == 1:
            for item in ab_tasks:
                ablation_results.append(_run_ab(item))
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
                for res in ex.map(_run_ab, ab_tasks):
                    ablation_results.append(res)

    payload = {
        "mode": args.mode,
        "results": results,
        "skipped": skipped,
        "ablation": ablation_results,
    }
    (out_dir / "phase_results.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return 0


def safe_ratio(num: float | None, den: float | None) -> float | None:
    if num is None or den is None or den <= 0.0:
        return None
    return round(num / den, 4)


def diff_properties(van_props: dict[str, str], ver_props: dict[str, str]) -> dict[str, Any]:
    all_keys = sorted(set(van_props.keys()) | set(ver_props.keys()))
    soundness_dir: list[dict[str, str]] = []
    reverse_dir: list[dict[str, str]] = []
    other_dir: list[dict[str, str]] = []

    for k in all_keys:
        vs = van_props.get(k, "<absent>")
        ws = ver_props.get(k, "<absent>")
        if vs == ws:
            continue
        entry = {"property_key": k, "vanilla": vs, "verified": ws}
        if vs == "<absent>" and ws != "<absent>":
            # New property/alarm emitted by verified
            soundness_dir.append(entry)
        elif ws == "<absent>" and vs != "<absent>":
            # Property/alarm absent in verified
            reverse_dir.append(entry)
        else:
            vr = STRENGTH_RANK.get(vs, -1)
            wr = STRENGTH_RANK.get(ws, -1)
            if vr >= 0 and wr >= 0:
                if wr < vr:
                    # Verified is more conservative (e.g. Valid/Dead -> Unknown/Invalid)
                    soundness_dir.append(entry)
                elif wr > vr:
                    # Verified is stronger (e.g. Unknown -> Valid, or Dead)
                    reverse_dir.append(entry)
                else:
                    other_dir.append(entry)
            else:
                other_dir.append(entry)

    return {
        "soundness_direction_count": len(soundness_dir),
        "reverse_direction_count": len(reverse_dir),
        "other_diff_count": len(other_dir),
        "soundness_direction": soundness_dir,
        "reverse_direction": reverse_dir,
        "other_diff": other_dir,
    }


def cmd_compare(args: argparse.Namespace) -> int:
    manifest = load_manifest(pathlib.Path(args.manifest))
    van_dir = pathlib.Path(args.vanilla_dir)
    ver_dir = pathlib.Path(args.verified_dir)
    van_data = json.loads((van_dir / "phase_results.json").read_text(encoding="utf-8"))
    ver_data = json.loads((ver_dir / "phase_results.json").read_text(encoding="utf-8"))
    metrics_data: dict[str, dict[str, int]] = {}
    if args.metrics_json and pathlib.Path(args.metrics_json).exists():
        metrics_data = json.loads(pathlib.Path(args.metrics_json).read_text(encoding="utf-8"))

    # Enrich corpus targets with measured metrics
    corpus_targets: list[dict[str, Any]] = []
    target_bucket: dict[str, str] = {}
    for t in manifest["targets"]:
        tc = dict(t)
        tid = str(t["id"])
        if tid in metrics_data:
            tc["raw_loc"] = metrics_data[tid]["raw_loc"]
            tc["cil_statements"] = metrics_data[tid]["cil_statements"]
            tc["cil_functions"] = metrics_data[tid]["cil_functions"]
            tc["cil_globals"] = metrics_data[tid]["cil_globals"]
        corpus_targets.append(tc)
        target_bucket[tid] = str(tc["loc_bucket"])

    van_map = {(r["target_id"], r["profile"]): r for r in van_data.get("results", [])}
    ver_map = {(r["target_id"], r["profile"]): r for r in ver_data.get("results", [])}

    paired_results: list[dict[str, Any]] = []
    stability_matrix: list[dict[str, Any]] = []
    soundness_events: list[dict[str, Any]] = []
    reverse_events: list[dict[str, Any]] = []

    vanilla_failures = 0
    verified_failures = 0
    vanilla_crashes_eliminated = 0
    verified_new_crashes = 0

    for key in sorted(set(van_map.keys()) | set(ver_map.keys())):
        tid, prof = key
        vr = van_map.get(key)
        wr = ver_map.get(key)
        if vr is None or wr is None:
            continue

        van_ok = int(vr["exit_code"]) == 0
        ver_ok = int(wr["exit_code"]) == 0
        if not van_ok:
            vanilla_failures += 1
        if not ver_ok:
            verified_failures += 1
        if (not van_ok) and ver_ok:
            vanilla_crashes_eliminated += 1
        if van_ok and (not ver_ok):
            verified_new_crashes += 1

        if (not van_ok) or (not ver_ok):
            stability_matrix.append(
                {
                    "target_id": tid,
                    "loc_bucket": target_bucket.get(tid, "unknown"),
                    "profile": prof,
                    "vanilla_exit_code": vr["exit_code"],
                    "vanilla_signal": vr["signal"],
                    "vanilla_exception": vr["exception_class"],
                    "vanilla_excerpt": vr["exception_excerpt"],
                    "verified_exit_code": wr["exit_code"],
                    "verified_signal": wr["signal"],
                    "verified_exception": wr["exception_class"],
                    "verified_excerpt": wr["exception_excerpt"],
                    "outcome": (
                        "eliminated_by_verified"
                        if (not van_ok and ver_ok)
                        else ("new_verified_failure" if (van_ok and not ver_ok) else "both_failed")
                    ),
                }
            )

        prop_diff: dict[str, Any] = {
            "soundness_direction_count": 0,
            "reverse_direction_count": 0,
            "other_diff_count": 0,
            "soundness_direction": [],
            "reverse_direction": [],
            "other_diff": [],
        }
        if van_ok and ver_ok:
            vp_path = van_dir / str(vr["props_file"])
            wp_path = ver_dir / str(wr["props_file"])
            vp = json.loads(vp_path.read_text(encoding="utf-8")) if vp_path.exists() else {}
            wp = json.loads(wp_path.read_text(encoding="utf-8")) if wp_path.exists() else {}
            prop_diff = diff_properties(vp, wp)

            alarm_delta = int(wr["eva_wp"]["alarms_total"]) - int(vr["eva_wp"]["alarms_total"])
            stmt_delta = (
                int(wr["eva_wp"]["statements_reached"]) - int(vr["eva_wp"]["statements_reached"])
                if (wr["eva_wp"]["statements_reached"] is not None and vr["eva_wp"]["statements_reached"] is not None)
                else 0
            )
            if prop_diff["soundness_direction_count"] > 0 or alarm_delta > 0 or stmt_delta > 0:
                soundness_events.append(
                    {
                        "target_id": tid,
                        "profile": prof,
                        "soundness_property_flips": prop_diff["soundness_direction_count"],
                        "alarm_delta": alarm_delta,
                        "reachable_stmt_delta": stmt_delta,
                        "sample_flips": prop_diff["soundness_direction"][:50],
                    }
                )
            if prop_diff["reverse_direction_count"] > 0 or alarm_delta < 0 or stmt_delta < 0:
                reverse_events.append(
                    {
                        "target_id": tid,
                        "profile": prof,
                        "reverse_property_flips": prop_diff["reverse_direction_count"],
                        "alarm_delta": alarm_delta,
                        "reachable_stmt_delta": stmt_delta,
                        "sample_flips": prop_diff["reverse_direction"][:50],
                    }
                )

        # Performance & GC ratios
        wall_ratio = safe_ratio(wr["wall_median_s"], vr["wall_median_s"]) if (van_ok and ver_ok) else None
        rss_ratio = safe_ratio(wr["rss_mib_median"], vr["rss_mib_median"]) if (van_ok and ver_ok) else None
        gc_ratios: dict[str, float | None] = {}
        if van_ok and ver_ok and vr.get("gc_median") and wr.get("gc_median"):
            for gk in (
                "minor_words",
                "promoted_words",
                "major_words",
                "major_collections",
                "top_heap_words",
            ):
                gc_ratios[gk] = safe_ratio(wr["gc_median"].get(gk), vr["gc_median"].get(gk))

        paired_results.append(
            {
                "target_id": tid,
                "loc_bucket": target_bucket.get(tid, "unknown"),
                "profile": prof,
                "vanilla": {k: v for k, v in vr.items() if k != "props_file"},
                "verified": {k: v for k, v in wr.items() if k != "props_file"},
                "ratios": {
                    "wall_median_ratio": wall_ratio,
                    "rss_median_ratio": rss_ratio,
                    "gc_ratios": gc_ratios,
                },
                "property_diff_summary": {
                    "soundness_direction_count": prop_diff["soundness_direction_count"],
                    "reverse_direction_count": prop_diff["reverse_direction_count"],
                    "other_diff_count": prop_diff["other_diff_count"],
                    "alarm_delta": (
                        int(wr["eva_wp"]["alarms_total"]) - int(vr["eva_wp"]["alarms_total"])
                        if (van_ok and ver_ok)
                        else None
                    ),
                    "reachable_stmt_delta": (
                        int(wr["eva_wp"]["statements_reached"]) - int(vr["eva_wp"]["statements_reached"])
                        if (
                            van_ok
                            and ver_ok
                            and wr["eva_wp"]["statements_reached"] is not None
                            and vr["eva_wp"]["statements_reached"] is not None
                        )
                        else None
                    ),
                },
            }
        )

    # Scaling curves by (profile, loc_bucket)
    scaling_by_profile_bucket: dict[str, dict[str, Any]] = {}
    for prof in PROFILES:
        scaling_by_profile_bucket[prof] = {}
        for bucket in LOC_BUCKETS:
            rows = [
                r
                for r in paired_results
                if r["profile"] == prof and r["loc_bucket"] == bucket and r["ratios"]["wall_median_ratio"] is not None
            ]
            w_ratios = [float(r["ratios"]["wall_median_ratio"]) for r in rows]
            r_ratios = [
                float(r["ratios"]["rss_median_ratio"]) for r in rows if r["ratios"]["rss_median_ratio"] is not None
            ]
            mw_ratios = [
                float(r["ratios"]["gc_ratios"]["minor_words"])
                for r in rows
                if r["ratios"]["gc_ratios"].get("minor_words") is not None
            ]
            maj_ratios = [
                float(r["ratios"]["gc_ratios"]["major_words"])
                for r in rows
                if r["ratios"]["gc_ratios"].get("major_words") is not None
            ]
            scaling_by_profile_bucket[prof][bucket] = {
                "completed_pairs": len(rows),
                "wall_ratio_median": (round(statistics.median(w_ratios), 4) if w_ratios else None),
                "wall_ratio_geomean": geomean(w_ratios),
                "wall_ratio_max": round(max(w_ratios), 4) if w_ratios else None,
                "rss_ratio_median": (round(statistics.median(r_ratios), 4) if r_ratios else None),
                "rss_ratio_max": round(max(r_ratios), 4) if r_ratios else None,
                "minor_words_ratio_median": (round(statistics.median(mw_ratios), 4) if mw_ratios else None),
                "major_words_ratio_median": (round(statistics.median(maj_ratios), 4) if maj_ratios else None),
            }

    # Overall profile summary
    scaling_by_profile: dict[str, Any] = {}
    for prof in PROFILES:
        rows = [r for r in paired_results if r["profile"] == prof and r["ratios"]["wall_median_ratio"] is not None]
        w_ratios = [float(r["ratios"]["wall_median_ratio"]) for r in rows]
        r_ratios = [float(r["ratios"]["rss_median_ratio"]) for r in rows if r["ratios"]["rss_median_ratio"] is not None]
        mw_ratios = [
            float(r["ratios"]["gc_ratios"]["minor_words"])
            for r in rows
            if r["ratios"]["gc_ratios"].get("minor_words") is not None
        ]
        maj_ratios = [
            float(r["ratios"]["gc_ratios"]["major_words"])
            for r in rows
            if r["ratios"]["gc_ratios"].get("major_words") is not None
        ]
        scaling_by_profile[prof] = {
            "completed_pairs": len(rows),
            "wall_ratio_median": (round(statistics.median(w_ratios), 4) if w_ratios else None),
            "wall_ratio_geomean": geomean(w_ratios),
            "wall_ratio_min": round(min(w_ratios), 4) if w_ratios else None,
            "wall_ratio_max": round(max(w_ratios), 4) if w_ratios else None,
            "rss_ratio_median": (round(statistics.median(r_ratios), 4) if r_ratios else None),
            "rss_ratio_max": round(max(r_ratios), 4) if r_ratios else None,
            "minor_words_ratio_median": (round(statistics.median(mw_ratios), 4) if mw_ratios else None),
            "major_words_ratio_median": (round(statistics.median(maj_ratios), 4) if maj_ratios else None),
        }

    # Per-domain ablation comparison
    van_ab = {(r["target_id"], r["profile"]): r for r in van_data.get("ablation", [])}
    ver_ab = {(r["target_id"], r["profile"]): r for r in ver_data.get("ablation", [])}
    ablation_pairs: list[dict[str, Any]] = []
    for key in sorted(set(van_ab.keys()) | set(ver_ab.keys())):
        tid, prof = key
        vr = van_ab.get(key)
        wr = ver_ab.get(key)
        if vr is None or wr is None:
            continue
        van_ok = int(vr["exit_code"]) == 0
        ver_ok = int(wr["exit_code"]) == 0
        ablation_pairs.append(
            {
                "target_id": tid,
                "domain": prof[len("ablation-") :],
                "vanilla_rc": vr["exit_code"],
                "verified_rc": wr["exit_code"],
                "vanilla_wall_s": vr["wall_median_s"],
                "verified_wall_s": wr["wall_median_s"],
                "wall_ratio": (safe_ratio(wr["wall_median_s"], vr["wall_median_s"]) if (van_ok and ver_ok) else None),
                "vanilla_rss_mib": vr["rss_mib_median"],
                "verified_rss_mib": wr["rss_mib_median"],
                "rss_ratio": (safe_ratio(wr["rss_mib_median"], vr["rss_mib_median"]) if (van_ok and ver_ok) else None),
                "minor_words_ratio": (
                    safe_ratio(
                        (wr.get("gc_median") or {}).get("minor_words"),
                        (vr.get("gc_median") or {}).get("minor_words"),
                    )
                    if (van_ok and ver_ok)
                    else None
                ),
                "major_words_ratio": (
                    safe_ratio(
                        (wr.get("gc_median") or {}).get("major_words"),
                        (vr.get("gc_median") or {}).get("major_words"),
                    )
                    if (van_ok and ver_ok)
                    else None
                ),
                "top_heap_ratio": (
                    safe_ratio(
                        (wr.get("gc_median") or {}).get("top_heap_words"),
                        (vr.get("gc_median") or {}).get("top_heap_words"),
                    )
                    if (van_ok and ver_ok)
                    else None
                ),
            }
        )

    # Aggregate ablation by domain for hotspot ranking
    ablation_by_domain: dict[str, Any] = {}
    for dom_key, _, _ in SINGLE_DOMAIN_PAIRS:
        drows = [a for a in ablation_pairs if a["domain"] == dom_key]
        wrs = [float(a["wall_ratio"]) for a in drows if a["wall_ratio"] is not None]
        rrs = [float(a["rss_ratio"]) for a in drows if a["rss_ratio"] is not None]
        mws = [float(a["minor_words_ratio"]) for a in drows if a["minor_words_ratio"] is not None]
        majs = [float(a["major_words_ratio"]) for a in drows if a["major_words_ratio"] is not None]
        ablation_by_domain[dom_key] = {
            "completed": len(wrs),
            "vanilla_crashes": sum(1 for a in drows if a["vanilla_rc"] != 0),
            "verified_crashes": sum(1 for a in drows if a["verified_rc"] != 0),
            "wall_ratio_median": round(statistics.median(wrs), 4) if wrs else None,
            "wall_ratio_max": round(max(wrs), 4) if wrs else None,
            "rss_ratio_median": round(statistics.median(rrs), 4) if rrs else None,
            "minor_words_ratio_median": round(statistics.median(mws), 4) if mws else None,
            "major_words_ratio_median": (round(statistics.median(majs), 4) if majs else None),
        }

    metadata: dict[str, Any] = {
        "docker_image": manifest["docker_image"],
        "framac_version": manifest["framac_version"],
        "framac_commit": args.framac_commit or manifest["framac_commit"],
        "verified_dropin": args.verified_dropin or manifest["verified_dropin"],
        "build_seconds": (
            float(pathlib.Path(args.build_seconds_file).read_text(encoding="utf-8").strip())
            if args.build_seconds_file and pathlib.Path(args.build_seconds_file).exists()
            else None
        ),
        "target_count": len(corpus_targets),
        "paired_runs_count": len(paired_results),
        "skipped_runs_count": len(van_data.get("skipped", [])),
    }
    if args.verified_commit:
        metadata["verified_commit"] = args.verified_commit

    report: dict[str, Any] = {
        "schema_version": "1.0",
        "metadata": metadata,
        "corpus": corpus_targets,
        "skipped": van_data.get("skipped", []),
        "results": paired_results,
        "axis1_soundness": {
            "soundness_direction_pairs": len(soundness_events),
            "total_soundness_property_flips": sum(int(e["soundness_property_flips"]) for e in soundness_events),
            "reverse_direction_pairs": len(reverse_events),
            "total_reverse_property_flips": sum(int(e["reverse_property_flips"]) for e in reverse_events),
            "soundness_events": soundness_events,
            "reverse_events": reverse_events,
        },
        "axis2_stability": {
            "vanilla_failures": vanilla_failures,
            "verified_failures": verified_failures,
            "vanilla_crashes_eliminated": vanilla_crashes_eliminated,
            "verified_new_crashes": verified_new_crashes,
            "stability_matrix": stability_matrix,
        },
        "axis3_scaling": {
            "by_profile": scaling_by_profile,
            "by_profile_and_bucket": scaling_by_profile_bucket,
            "domain_ablation_pairs": ablation_pairs,
            "domain_ablation_summary": ablation_by_domain,
        },
    }

    out_path = pathlib.Path(args.out_json)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"[compare] wrote {out_path} "
        f"(pairs={len(paired_results)}, soundness_pairs={len(soundness_events)}, "
        f"reverse_pairs={len(reverse_events)}, van_fail={vanilla_failures}, "
        f"ver_fail={verified_failures}, eliminated={vanilla_crashes_eliminated}, "
        f"new_ver_fail={verified_new_crashes})",
        flush=True,
    )
    return 0


def evaluate_domain_subset(
    mode: str,
    target: dict[str, Any],
    domains: tuple[str, ...],
    work_dir: str,
    plugin_dir: str,
    out_dir: pathlib.Path,
    *,
    timeout_s: int,
    builtin_eva_domains: bool = False,
) -> DomainEvalRecord:
    canon = canonical_domain_subset(domains)
    slug = "_".join(canon)
    tid = str(target["id"])
    csv_dir = out_dir / "csv"
    gc_dir = out_dir / "gc"
    log_dir = out_dir / "logs"
    for d in (csv_dir, gc_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    base_args, cwd = build_base_args(target, work_dir)
    mod_args = build_load_modules(mode, plugin_dir, f"sweep-{slug}", builtin_eva_domains=builtin_eva_domains)
    csv_path = csv_dir / f"{tid}__{slug}.csv"
    if csv_path.exists():
        csv_path.unlink()
    dom_flag = format_eva_domains_flag(canon, mode)
    cmd = [
        "frama-c",
        *mod_args,
        *base_args,
        "-eva",
        "-eva-domains",
        dom_flag,
        "-then",
        "-report-csv",
        str(csv_path),
    ]
    gc_path = gc_dir / f"{tid}__{slug}.json"
    env_prev = os.environ.get("OCAMLRUNPARAM")
    os.environ["OCAMLRUNPARAM"] = "b"
    try:
        r = run_single_invocation(cmd, cwd, timeout_s, gc_path)
    finally:
        if env_prev is None:
            os.environ.pop("OCAMLRUNPARAM", None)
        else:
            os.environ["OCAMLRUNPARAM"] = env_prev

    (log_dir / f"{tid}__{slug}.stdout.log").write_text(r["stdout"], encoding="utf-8", errors="replace")
    (log_dir / f"{tid}__{slug}.stderr.log").write_text(r["stderr"], encoding="utf-8", errors="replace")

    rc = int(r["exit_code"])
    exc_cls, exc_excerpt = classify_exception(r["stdout"], r["stderr"], rc)
    status_counts, _ = parse_report_csv(csv_path)
    eva_wp = parse_eva_and_wp_stdout(r["stdout"])
    bt = extract_ocaml_backtrace(r["stdout"], r["stderr"]) if rc != 0 else ()

    return DomainEvalRecord(
        domains=canon,
        exit_code=rc,
        timed_out=(rc == 124),
        wall_s=float(r["wall_s"]),
        rss_mib=r["rss_mib"],
        alarms_total=int(eva_wp["alarms_total"]),
        sure_alarms=int(eva_wp["sure_alarms"]),
        statements_reached=eva_wp["statements_reached"],
        statements_total=eva_wp["statements_total"],
        exception_class=exc_cls,
        exception_excerpt=exc_excerpt,
        property_statuses=status_counts,
        backtrace_top=bt,
    )


def cmd_domain_sweep(args: argparse.Namespace) -> int:
    manifest = load_manifest(pathlib.Path(args.manifest))
    out_json = pathlib.Path(args.out_json)
    out_dir = out_json.parent / f"{out_json.stem}_work"
    out_dir.mkdir(parents=True, exist_ok=True)
    candidates = tuple(args.domains) if args.domains else CANDIDATE_DOMAINS

    selected_targets = [t for t in manifest["targets"] if not args.targets or str(t["id"]) in args.targets]
    target_reports: list[dict[str, Any]] = []

    for tgt in selected_targets:
        tid = str(tgt["id"])
        timeout_s = int(args.timeout_s) if args.timeout_s is not None else int(tgt.get("timeout_seconds", 120))
        cache: dict[tuple[str, ...], DomainEvalRecord] = {}

        def _eval(
            doms: tuple[str, ...],
            *,
            _tgt: dict[str, Any] = tgt,
            _to: int = timeout_s,
            _cache: dict[tuple[str, ...], DomainEvalRecord] = cache,
        ) -> DomainEvalRecord:
            canon = canonical_domain_subset(doms)
            if canon not in _cache:
                rec = evaluate_domain_subset(
                    args.mode,
                    _tgt,
                    canon,
                    args.work_dir,
                    args.plugin_dir,
                    out_dir,
                    timeout_s=_to,
                    builtin_eva_domains=bool(args.builtin_eva_domains),
                )
                _cache[canon] = rec
                print(
                    f"[domain-sweep:{args.mode}] {str(_tgt['id']):18s} {','.join(canon):48s} "
                    f"rc={rec.exit_code:3d} wall={rec.wall_s:6.2f}s alarms={rec.alarms_total:4d} "
                    f"stmts={str(rec.statements_reached):6s} exc={rec.exception_class or '-'}",
                    flush=True,
                )
            return _cache[canon]

        baseline = _eval((BASE_DOMAIN,))
        singleton_evals: list[DomainEvalRecord] = []
        if args.with_singletons:
            for cand in candidates:
                singleton_evals.append(_eval((BASE_DOMAIN, cand)))

        searches: dict[str, Any] = {}
        if args.search_mode in ("decremental", "both"):
            dec = cost_aware_decremental_search(
                candidates,
                _eval,
                baseline=baseline,
                alarm_tolerance=int(args.alarm_tolerance),
                max_wall_s=args.max_wall_s,
                cost_weight=float(args.cost_weight),
                guard_coverage=not bool(args.no_coverage_guard),
            )
            searches["decremental"] = dec.to_dict()
        if args.search_mode in ("incremental", "both"):
            inc = cost_aware_incremental_search(
                candidates,
                _eval,
                baseline=baseline,
                min_alarms_per_second=float(args.min_alarms_per_second),
                max_wall_s=args.max_wall_s,
                guard_coverage=not bool(args.no_coverage_guard),
            )
            searches["incremental"] = inc.to_dict()

        all_evals = list(cache.values())
        frontier = compute_pareto_frontier(all_evals, baseline=baseline)
        anomalies = analyze_domain_sweep_anomalies(baseline, all_evals)

        target_reports.append(
            {
                "target_id": tid,
                "mode": args.mode,
                "timeout_s": timeout_s,
                "baseline": baseline.to_dict(),
                "singletons": [r.to_dict() for r in singleton_evals],
                "searches": searches,
                "pareto_frontier": [p.to_dict() for p in frontier],
                "anomalies": [a.to_dict() for a in anomalies],
                "unique_subsets_evaluated": len(all_evals),
            }
        )

    payload = {
        "schema_version": "1.0",
        "kind": "domain_sweep",
        "mode": args.mode,
        "candidates": list(candidates),
        "search_mode": args.search_mode,
        "parameters": {
            "timeout_s": args.timeout_s,
            "alarm_tolerance": int(args.alarm_tolerance),
            "cost_weight": float(args.cost_weight),
            "min_alarms_per_second": float(args.min_alarms_per_second),
            "max_wall_s": args.max_wall_s,
            "guard_coverage": not bool(args.no_coverage_guard),
            "with_singletons": bool(args.with_singletons),
        },
        "targets": target_reports,
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return 0


def cmd_isolate_failure(args: argparse.Namespace) -> int:
    manifest = load_manifest(pathlib.Path(args.manifest))
    out_json = pathlib.Path(args.out_json)
    out_dir = out_json.parent / f"{out_json.stem}_work"
    out_dir.mkdir(parents=True, exist_ok=True)

    tgt = next((t for t in manifest["targets"] if str(t["id"]) == args.target_id), None)
    if tgt is None:
        raise SystemExit(f"Unknown target_id: {args.target_id}")
    timeout_s = int(args.timeout_s) if args.timeout_s is not None else int(tgt.get("timeout_seconds", 120))
    initial = tuple(args.initial_domains) if args.initial_domains else CANDIDATE_DOMAINS

    def _eval(doms: tuple[str, ...]) -> DomainEvalRecord:
        rec = evaluate_domain_subset(
            args.mode,
            tgt,
            doms,
            args.work_dir,
            args.plugin_dir,
            out_dir,
            timeout_s=timeout_s,
            builtin_eva_domains=bool(args.builtin_eva_domains),
        )
        print(
            f"[isolate-failure:{args.mode}] {args.target_id:18s} {','.join(rec.domains):48s} "
            f"rc={rec.exit_code:3d} wall={rec.wall_s:6.2f}s exc={rec.exception_class or '-'}",
            flush=True,
        )
        return rec

    res = minimize_failure_subset(
        initial,
        _eval,
        match_exception_class=not bool(args.any_failure),
    )
    payload = {
        "schema_version": "1.0",
        "kind": "isolate_failure",
        "mode": args.mode,
        "target_id": args.target_id,
        "timeout_s": timeout_s,
        "result": res.to_dict(),
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Real-world Frama-C head-to-head benchmark")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_m = sub.add_parser("metrics")
    p_m.add_argument("manifest")
    p_m.add_argument("work_dir")
    p_m.add_argument("out_json")

    p_r = sub.add_parser("run-phase")
    p_r.add_argument("mode", choices=["vanilla", "verified"])
    p_r.add_argument("manifest")
    p_r.add_argument("work_dir")
    p_r.add_argument("plugin_dir")
    p_r.add_argument("out_dir")
    p_r.add_argument("--jobs", type=int, default=2)
    p_r.add_argument("--reps", type=int, default=None)
    p_r.add_argument("--targets", nargs="*", default=None)
    p_r.add_argument("--profiles", nargs="*", default=None)
    p_r.add_argument("--with-ablation", action="store_true")
    p_r.add_argument("--builtin-eva-domains", action="store_true")

    p_c = sub.add_parser("compare")
    p_c.add_argument("manifest")
    p_c.add_argument("vanilla_dir")
    p_c.add_argument("verified_dir")
    p_c.add_argument("out_json")
    p_c.add_argument("--metrics-json", default=None)
    p_c.add_argument("--build-seconds-file", default=None)
    p_c.add_argument("--framac-commit", default=None)
    p_c.add_argument("--verified-commit", default=None)
    p_c.add_argument("--verified-dropin", default=None)

    p_ds = sub.add_parser("domain-sweep")
    p_ds.add_argument("mode", choices=["vanilla", "verified"])
    p_ds.add_argument("manifest")
    p_ds.add_argument("work_dir")
    p_ds.add_argument("plugin_dir")
    p_ds.add_argument("out_json")
    p_ds.add_argument("--targets", nargs="*", default=None)
    p_ds.add_argument("--domains", nargs="*", default=None)
    p_ds.add_argument("--search-mode", choices=["decremental", "incremental", "both"], default="decremental")
    p_ds.add_argument("--timeout-s", type=int, default=120)
    p_ds.add_argument("--alarm-tolerance", type=int, default=0)
    p_ds.add_argument("--cost-weight", type=float, default=0.0)
    p_ds.add_argument("--min-alarms-per-second", type=float, default=0.0)
    p_ds.add_argument("--max-wall-s", type=float, default=None)
    p_ds.add_argument("--no-coverage-guard", action="store_true")
    p_ds.add_argument("--with-singletons", action="store_true")
    p_ds.add_argument("--builtin-eva-domains", action="store_true")

    p_if = sub.add_parser("isolate-failure")
    p_if.add_argument("mode", choices=["vanilla", "verified"])
    p_if.add_argument("manifest")
    p_if.add_argument("work_dir")
    p_if.add_argument("plugin_dir")
    p_if.add_argument("target_id")
    p_if.add_argument("out_json")
    p_if.add_argument("--initial-domains", nargs="*", default=None)
    p_if.add_argument("--timeout-s", type=int, default=120)
    p_if.add_argument("--any-failure", action="store_true")
    p_if.add_argument("--builtin-eva-domains", action="store_true")

    ns = ap.parse_args()
    if ns.cmd == "metrics":
        return cmd_metrics(ns)
    if ns.cmd == "run-phase":
        return cmd_run_phase(ns)
    if ns.cmd == "compare":
        return cmd_compare(ns)
    if ns.cmd == "domain-sweep":
        return cmd_domain_sweep(ns)
    if ns.cmd == "isolate-failure":
        return cmd_isolate_failure(ns)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
