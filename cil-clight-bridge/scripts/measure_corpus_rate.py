#!/usr/bin/env python3
"""Measure end-to-end fc-certc certification rate over ptests and realworld-benchmark.

Runs fc-certc offline inside framac-certc:local against:
  1. All .c files under Frama-C's tests/ directory (upstream ptests C corpus, 626 unfiltered)
     plus transparent preprocess-clean companion denominator (`preprocess_clean_total`,
     `preprocess_clean_rate_pct`).
  2. All 19 benchmark targets defined in realworld-benchmark/corpus_manifest.json
     (unfiltered Eva-harness targets, unchanged denominator).
  3. Companion `realworld_benchmark.compcert_suite`: end-to-end full-executable
     `fc-certc --cert-eva` over deterministic ISO C99 entry harnesses in
     cil-clight-bridge/showcase/realworld_compcert/manifest.json paired with
     verbatim upstream library TUs from /home/opam/corpus.
  4. Companion `realworld_benchmark.compcert_eligible_tus`: per-TU
     `fc-certc --compile-only` bridge certification across all 147 upstream TUs
     from realworld-benchmark/corpus_manifest.json, paired with live CompCert
     `ccomp -c` eligibility ceiling counts (all TUs and upstream_library TUs).

Produces a deterministic JSON report suitable for registration in ledger companion
reports and transparent documentation in cil-clight-bridge/README.md.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import pathlib
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from typing import Any

SAFE_FC_PAIR_FLAGS: frozenset[str] = frozenset(
    {
        "-warn-special-float",
        "-absolute-valid-range",
    }
)

SAFE_FC_UNARY_FLAGS: frozenset[str] = frozenset(
    {
        "-warn-left-shift-negative",
        "-warn-right-shift-negative",
        "-warn-signed-downcast",
        "-warn-signed-overflow",
        "-warn-unsigned-downcast",
        "-warn-unsigned-overflow",
    }
)


def _extract_ccomp_cpp_flags(cpp_extra: str) -> list[str]:
    """Extract preprocessor flags accepted by ccomp (-I, -D, -U, -include) from cpp_extra."""
    tokens = shlex.split(cpp_extra)
    out: list[str] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok in ("-I", "-D", "-U", "-include") and i + 1 < len(tokens):
            out.extend([tok, tokens[i + 1]])
            i += 2
            continue
        if tok.startswith(("-I", "-D", "-U")) and len(tok) > 2:
            out.append(tok)
        i += 1
    return out


def _resolve_cpp_flags(raw_flags: list[str], cwd: pathlib.Path) -> tuple[list[str], list[str]]:
    """Resolve relative -I and -include paths against cwd for ccomp and Frama-C."""
    resolved_ccomp: list[str] = []
    resolved_fc_cpp: list[str] = []
    i = 0
    while i < len(raw_flags):
        tok = raw_flags[i]
        if tok in ("-I", "-include") and i + 1 < len(raw_flags):
            p = pathlib.Path(raw_flags[i + 1])
            if not p.is_absolute():
                p = (cwd / p).resolve()
            resolved_ccomp.extend([tok, str(p)])
            if tok == "-I":
                resolved_fc_cpp.append(f"-I{p}")
            else:
                resolved_fc_cpp.extend([tok, str(p)])
            i += 2
            continue
        if tok.startswith("-I") and len(tok) > 2:
            p = pathlib.Path(tok[2:])
            if not p.is_absolute():
                p = (cwd / p).resolve()
            resolved_ccomp.append(f"-I{p}")
            resolved_fc_cpp.append(f"-I{p}")
            i += 1
            continue
        resolved_ccomp.append(tok)
        resolved_fc_cpp.append(tok)
        i += 1
    return resolved_ccomp, resolved_fc_cpp


def _extract_safe_fc_flags(
    fc_flags: list[str],
    cwd: pathlib.Path,
) -> tuple[str | None, list[str], list[str]]:
    """Extract (main_fn, safe_framac_flags, extra_cpp_flags) from manifest fc_flags."""
    main_fn: str | None = None
    safe_fc: list[str] = []
    extra_cpp: list[str] = []
    i = 0
    while i < len(fc_flags):
        tok = str(fc_flags[i])
        if tok == "-main" and i + 1 < len(fc_flags):
            main_fn = str(fc_flags[i + 1])
            i += 2
            continue
        if tok == "-cpp-command" and i + 1 < len(fc_flags):
            extra_cpp.extend(_extract_ccomp_cpp_flags(str(fc_flags[i + 1])))
            i += 2
            continue
        if tok in SAFE_FC_PAIR_FLAGS and i + 1 < len(fc_flags):
            safe_fc.extend([tok, str(fc_flags[i + 1])])
            i += 2
            continue
        if tok == "-kernel-warn-key" and i + 1 < len(fc_flags):
            val = str(fc_flags[i + 1])
            if not val.endswith("=abort"):
                safe_fc.extend([tok, val])
            i += 2
            continue
        if tok in SAFE_FC_UNARY_FLAGS or tok.startswith("-add-symbolic-path="):
            safe_fc.append(tok)
            i += 1
            continue
        if tok in ("-I", "-D", "-U", "-include") and i + 1 < len(fc_flags):
            extra_cpp.extend([tok, str(fc_flags[i + 1])])
            i += 2
            continue
        if tok.startswith(("-I", "-D", "-U")) and len(tok) > 2:
            extra_cpp.append(tok)
            i += 1
            continue
        i += 1

    # Normalize relative paths inside extra_cpp against cwd
    resolved_extra_cpp, _ = _resolve_cpp_flags(extra_cpp, cwd)
    return main_fn, safe_fc, resolved_extra_cpp


def _classify_tu_role(path: pathlib.Path, realworld_work_dir: pathlib.Path) -> tuple[str, bool]:
    """Return (tu_role, uses_fc_builtin), matching audit_corpus_blockers.py."""
    p_posix = path.as_posix()
    try:
        txt = path.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        txt = ""
    uses_fc_builtin = bool(re.search(r"__fc_builtin\.h|Frama_C_[A-Za-z0-9_]+", txt))

    if "/share/frama-c/share/libc/" in p_posix:
        return "framac_share_libc", uses_fc_builtin

    try:
        path.relative_to(realworld_work_dir / "harnesses")
        return "eva_harness_or_stub", uses_fc_builtin
    except ValueError:
        pass

    name_low = path.name.lower()
    if name_low in ("fc_stubs.c", "stubs.c") or name_low.endswith("_driver.c"):
        return "eva_harness_or_stub", uses_fc_builtin

    if "/.frama-c/" in p_posix:
        return "eva_harness_or_stub", uses_fc_builtin

    is_test_or_example = bool(
        re.search(r"/(test|tests|example|examples)/", p_posix, flags=re.IGNORECASE)
        or name_low in ("test.c", "tests.c", "gx4-45_test.c")
        or name_low.startswith("test-")
    )
    if uses_fc_builtin:
        return "upstream_with_fc_builtin", True
    if is_test_or_example:
        return "upstream_test_or_example", False
    return "upstream_library", False


def _classify_cert(cert: dict[str, Any] | None, *, timed_out: bool) -> tuple[str, str, str | None]:
    """Return (outcome, rejection_reason, error_kind) from an fc-certc JSON certificate.

    outcome is one of: 'certified', 'rejected', 'timeout', 'error'.
    """
    if timed_out:
        return "timeout", "timeout", None
    if cert is None:
        return "error", "driver_error", None
    if cert.get("status") == "certified":
        return "certified", "certified", None

    failed_gate = str(cert.get("failed_gate") or "")
    fc_ver = cert.get("framac_verification") or {}
    bridge = cert.get("bridge_validation") or {}
    error_kind = bridge.get("error_kind")
    error_kind_str = str(error_kind) if isinstance(error_kind, str) and error_kind else None

    if failed_gate == "ub_and_spec_gate":
        if fc_ver.get("error"):
            err_txt = str(fc_ver["error"])
            if "cannot find" in err_txt.lower() or "no such file" in err_txt.lower() or "cpp" in err_txt.lower():
                return "rejected", "framac_preprocess_or_include_error", None
            return "rejected", "framac_parse_or_analysis_error", None
        ub_gate = fc_ver.get("ub_and_spec_gate") or {}
        if int(ub_gate.get("alarms_unproved", 0)) > 0 or int(ub_gate.get("acsl_unproved", 0)) > 0:
            return "rejected", "ub_or_acsl_unproved", None
        return "rejected", "ub_and_spec_gate_other", None

    if failed_gate == "bridge_gate":
        if bridge.get("compcert_dclight_stderr"):
            return "rejected", "compcert_ccomp_unsupported", error_kind_str
        if error_kind_str == "ExportCilError":
            return "rejected", "export_cil_error", error_kind_str
        if error_kind_str == "ParseClightError":
            return "rejected", "parse_clight_error", error_kind_str
        if error_kind_str == "ValidateGlueError":
            return "rejected", "validate_glue_error", error_kind_str
        if error_kind_str:
            return "rejected", f"bridge_validator_{error_kind_str}", error_kind_str
        return "rejected", "bridge_gate_other", None

    if failed_gate in ("compile_gate", "elf_gate", "compcert_compilation"):
        return "rejected", "compile_or_link_error", error_kind_str

    return "rejected", f"other_{failed_gate or 'unknown'}", error_kind_str


def _certified_eva_counts(cert: dict[str, Any] | None) -> tuple[int, int, bool]:
    """Return (certified_fns, total_fns, all_certified) from cert bridge_validation."""
    if cert is None or cert.get("status") != "certified":
        return 0, 0, False
    bridge = cert.get("bridge_validation") or {}
    results = bridge.get("certified_eva_results")
    if not isinstance(results, list) or not results:
        return 0, 0, False
    total = len(results)
    cert_n = sum(1 for item in results if isinstance(item, dict) and item.get("status") == "certified")
    return cert_n, total, cert_n == total


def _run_fc_certc_item(
    *,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    input_files: list[pathlib.Path],
    framac_extra: list[str],
    ccomp_extra: list[str],
    timeout_s: int,
    slevel: int,
    label: str,
    eva_domains: str | None = None,
    use_heuristics: bool = False,
    main_fn: str | None = None,
    compile_only: bool = False,
    cert_eva: bool = True,
) -> dict[str, Any]:
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="certc_meas_") as tmp_s:
        tmp_dir = pathlib.Path(tmp_s)
        out_bin = tmp_dir / ("out.o" if compile_only else "out.bin")
        cert_json = tmp_dir / "out.cert.json"
        cmd = [
            sys.executable,
            str(fc_certc_py),
            "--target",
            "x86_64-linux",
            "--slevel",
            str(slevel),
            "--timeout",
            str(timeout_s),
            "--tools-dir",
            str(tools_dir),
            "--rocq-report",
            str(rocq_report),
            "--cert",
            str(cert_json),
            "-o",
            str(out_bin),
        ]
        if cert_eva and not compile_only:
            cmd.append("--cert-eva")
        if compile_only:
            cmd.append("--compile-only")
        if eva_domains:
            cmd.extend(["--eva-domains", eva_domains])
        if use_heuristics:
            cmd.append("--use-heuristics")
        if main_fn:
            cmd.extend(["--main", main_fn])
        for flag in framac_extra:
            cmd.append(f"--framac-extra={flag}")
        for flag in ccomp_extra:
            cmd.append(f"--ccomp-extra={flag}")
        cmd.extend(str(p) for p in input_files)

        timed_out = False
        rc = -1
        stderr_txt = ""
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=timeout_s + 5,
                check=False,
            )
            rc = proc.returncode
            stderr_txt = proc.stderr or ""
        except subprocess.TimeoutExpired:
            timed_out = True

        cert: dict[str, Any] | None = None
        if cert_json.is_file():
            try:
                loaded = json.loads(cert_json.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    cert = loaded
            except Exception:
                cert = None

        if cert is None and not timed_out and "TimeoutExpired" in stderr_txt:
            timed_out = True

        elapsed = round(time.monotonic() - t0, 3)
        outcome, reason, error_kind = _classify_cert(cert, timed_out=timed_out)
        eva_cert, eva_total, eva_all = _certified_eva_counts(cert)
        return {
            "label": label,
            "outcome": outcome,
            "reason": reason,
            "error_kind": error_kind,
            "failed_gate": cert.get("failed_gate") if isinstance(cert, dict) else None,
            "rc": rc,
            "certified_eva_functions": eva_cert,
            "certified_eva_total_functions": eva_total,
            "certified_eva_all": eva_all,
            "elapsed_seconds": elapsed,
        }


def measure_ptests(
    *,
    ptests_root: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    timeout_s: int,
    jobs: int,
    slevel: int,
    eva_domains: str | None = None,
    use_heuristics: bool = False,
) -> dict[str, Any]:
    all_c = sorted(ptests_root.rglob("*.c"))
    items: list[tuple[str, str, pathlib.Path]] = []
    for fpath in all_c:
        rel = fpath.relative_to(ptests_root).as_posix()
        subdir = rel.split("/", 1)[0] if "/" in rel else "."
        items.append((rel, subdir, fpath))

    results: list[tuple[str, str, dict[str, Any]]] = []

    def _run_one(entry: tuple[str, str, pathlib.Path]) -> tuple[str, str, dict[str, Any]]:
        rel, subdir, fpath = entry
        parent_inc = f"-I{fpath.parent}"
        res = _run_fc_certc_item(
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            input_files=[fpath],
            framac_extra=[f"-cpp-extra-args={parent_inc}"],
            ccomp_extra=[parent_inc],
            timeout_s=timeout_s,
            slevel=slevel,
            label=rel,
            eva_domains=eva_domains,
            use_heuristics=use_heuristics,
        )
        return rel, subdir, res

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(_run_one, it) for it in items]
        done_n = 0
        for fut in as_completed(futs):
            results.append(fut.result())
            done_n += 1
            if done_n % 100 == 0 or done_n == len(items):
                print(f"[ptests] progress: {done_n}/{len(items)}", file=sys.stderr, flush=True)

    results.sort(key=lambda x: x[0])

    certified = 0
    rejected = 0
    errors = 0
    timeouts = 0
    certified_eva_certified = 0
    reasons: Counter[str] = Counter()
    certified_files: list[str] = []
    certified_eva_files: list[str] = []
    by_subdir: dict[str, dict[str, int]] = {}

    for rel, subdir, res in results:
        sd = by_subdir.setdefault(
            subdir,
            {"total_files": 0, "certified": 0, "rejected": 0, "errors": 0, "timeouts": 0},
        )
        sd["total_files"] += 1
        outcome = res["outcome"]
        if outcome == "certified":
            certified += 1
            sd["certified"] += 1
            certified_files.append(rel)
            if res["certified_eva_all"]:
                certified_eva_certified += 1
                certified_eva_files.append(rel)
        elif outcome == "timeout":
            timeouts += 1
            sd["timeouts"] += 1
            reasons["timeout"] += 1
        elif outcome == "error":
            errors += 1
            sd["errors"] += 1
            reasons[str(res["reason"])] += 1
        else:
            rejected += 1
            sd["rejected"] += 1
            reasons[str(res["reason"])] += 1

    total = len(items)
    rate = round(100.0 * certified / total, 1) if total > 0 else 0.0
    preprocess_err = int(reasons.get("framac_preprocess_or_include_error", 0))
    preprocess_clean_total = total - preprocess_err
    preprocess_clean_rate = round(100.0 * certified / preprocess_clean_total, 1) if preprocess_clean_total > 0 else 0.0
    return {
        "source_root": str(ptests_root),
        "selection": "All .c files discovered recursively under Frama-C tests/ (unfiltered)",
        "total_files": total,
        "certified": certified,
        "rejected": rejected,
        "errors": errors,
        "timeouts": timeouts,
        "certification_rate_pct": rate,
        "preprocess_clean_total": preprocess_clean_total,
        "preprocess_clean_rate_pct": preprocess_clean_rate,
        "certified_eva_certified": certified_eva_certified,
        "rejection_reasons": dict(sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
        "by_subdirectory": dict(sorted(by_subdir.items())),
        "certified_files": sorted(certified_files),
        "certified_eva_files": sorted(certified_eva_files),
    }


def _prepare_manifest_target(
    t: dict[str, Any],
    work_dir_str: str,
) -> dict[str, Any]:
    """Resolve source paths and flags for a realworld-benchmark corpus_manifest.json target."""
    cwd = pathlib.Path(str(t["workdir"]).replace("{WORK_DIR}", work_dir_str))
    cpp_extra_raw = str(t.get("cpp_extra_args", "")).replace("{WORK_DIR}", work_dir_str).strip()
    fc_flags_raw = [str(f).replace("{WORK_DIR}", work_dir_str) for f in t.get("fc_flags", [])]

    c_files: list[tuple[str, pathlib.Path]] = []
    extra_includes: list[str] = []
    missing_files: list[str] = []
    for raw_src in t["sources_files"]:
        raw_s = str(raw_src)
        src_str = raw_s.replace("{WORK_DIR}", work_dir_str)
        p = pathlib.Path(src_str)
        if not p.is_absolute():
            p = (cwd / p).resolve()
        if not p.is_file():
            missing_files.append(str(p))
        elif p.suffix == ".h":
            extra_includes.extend(["-include", str(p)])
        else:
            c_files.append((raw_s, p))

    main_fn, safe_fc, fc_cmd_cpp = _extract_safe_fc_flags(fc_flags_raw, cwd)
    ccomp_cpp = _extract_ccomp_cpp_flags(cpp_extra_raw)
    resolved_ccomp, resolved_fc_cpp = _resolve_cpp_flags(ccomp_cpp, cwd)

    if fc_cmd_cpp:
        resolved_ccomp.extend(fc_cmd_cpp)
        resolved_fc_cpp.extend(fc_cmd_cpp)
    if extra_includes:
        resolved_ccomp.extend(extra_includes)
        resolved_fc_cpp.extend(extra_includes)

    resolved_ccomp.append(f"-I{cwd}")
    resolved_fc_cpp.append(f"-I{cwd}")

    framac_extra: list[str] = []
    if resolved_fc_cpp:
        cpp_joined = " ".join(shlex.quote(tok) for tok in resolved_fc_cpp)
        framac_extra.append(f"-cpp-extra-args={cpp_joined}")
    framac_extra.extend(safe_fc)

    return {
        "id": str(t["id"]),
        "family": str(t.get("family", "")),
        "cwd": cwd,
        "c_files": c_files,
        "missing_files": missing_files,
        "main_fn": main_fn,
        "framac_extra": framac_extra,
        "ccomp_extra": resolved_ccomp,
    }


def measure_compcert_suite(
    *,
    suite_manifest_path: pathlib.Path,
    corpus_dir: pathlib.Path,
    realworld_work_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    timeout_s: int,
    jobs: int,
    default_slevel: int,
    denominator_realworld_targets: int,
    eva_domains: str | None = None,
    use_heuristics: bool = False,
) -> dict[str, Any]:
    """Run end-to-end full-executable fc-certc over deterministic C99 harnesses + verbatim corpus TUs."""
    manifest = json.loads(suite_manifest_path.read_text(encoding="utf-8"))
    harness_dir = suite_manifest_path.parent.resolve()
    targets_raw: list[dict[str, Any]] = list(manifest["targets"])

    def _expand(s: str) -> str:
        return (
            s.replace("{HARNESS_DIR}", str(harness_dir))
            .replace("{CORPUS_DIR}", str(corpus_dir))
            .replace("{REALWORLD_WORK_DIR}", str(realworld_work_dir))
        )

    def _run_suite_target(t: dict[str, Any]) -> dict[str, Any]:
        tid = str(t["id"])
        family = str(t.get("family", ""))
        harness_path = (harness_dir / str(t["harness"])).resolve()
        upstream_paths = [pathlib.Path(_expand(str(p))).resolve() for p in t.get("upstream_sources", [])]
        input_files = [harness_path, *upstream_paths]
        missing = [str(p) for p in input_files if not p.is_file()]
        if missing:
            return {
                "id": tid,
                "family": family,
                "tu_count": len(input_files),
                "upstream_tu_count": len(upstream_paths),
                "outcome": "error",
                "status": "error",
                "failed_gate": None,
                "reason": "missing_source_file",
                "error_kind": None,
                "missing_files": missing,
                "certified_eva_functions": 0,
                "certified_eva_total_functions": 0,
                "certified_eva_all": False,
                "elapsed_seconds": 0.0,
            }

        cpp_flags = [_expand(str(f)) for f in t.get("cpp_flags", [])]
        fc_flags = [_expand(str(f)) for f in t.get("framac_flags", [])]
        slevel = int(t.get("slevel", default_slevel))
        main_fn = str(t["main"]) if t.get("main") else None

        framac_extra: list[str] = []
        if cpp_flags:
            cpp_joined = " ".join(shlex.quote(tok) for tok in cpp_flags)
            framac_extra.append(f"-cpp-extra-args={cpp_joined}")
        framac_extra.extend(fc_flags)

        res = _run_fc_certc_item(
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            input_files=input_files,
            framac_extra=framac_extra,
            ccomp_extra=cpp_flags,
            timeout_s=timeout_s,
            slevel=slevel,
            label=f"compcert_suite:{tid}",
            eva_domains=eva_domains,
            use_heuristics=use_heuristics,
            main_fn=main_fn,
            compile_only=False,
            cert_eva=True,
        )
        return {
            "id": tid,
            "family": family,
            "tu_count": len(input_files),
            "upstream_tu_count": len(upstream_paths),
            "outcome": res["outcome"],
            "status": res["outcome"],
            "failed_gate": res["failed_gate"],
            "reason": res["reason"],
            "error_kind": res["error_kind"],
            "certified_eva_functions": res["certified_eva_functions"],
            "certified_eva_total_functions": res["certified_eva_total_functions"],
            "certified_eva_all": res["certified_eva_all"],
            "elapsed_seconds": res["elapsed_seconds"],
        }

    suite_results: list[dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(_run_suite_target, t) for t in targets_raw]
        for fut in as_completed(futs):
            r = fut.result()
            suite_results.append(r)
            print(
                f"[compcert_suite] {r['id']}: {r['outcome']} ({r['reason']}, {r['elapsed_seconds']}s)",
                file=sys.stderr,
                flush=True,
            )

    order = {str(t["id"]): idx for idx, t in enumerate(targets_raw)}
    suite_results.sort(key=lambda r: order[str(r["id"])])

    certified = 0
    rejected = 0
    errors = 0
    timeouts = 0
    certified_eva_certified = 0
    total_tus = 0
    reasons: Counter[str] = Counter()
    certified_targets: list[str] = []

    for r in suite_results:
        total_tus += int(r["tu_count"])
        outcome = str(r["outcome"])
        if outcome == "certified":
            certified += 1
            certified_targets.append(str(r["id"]))
            if r["certified_eva_all"]:
                certified_eva_certified += 1
        elif outcome == "timeout":
            timeouts += 1
            reasons["timeout"] += 1
        elif outcome == "error":
            errors += 1
            reasons[str(r["reason"])] += 1
        else:
            rejected += 1
            reasons[str(r["reason"])] += 1

    suite_total = len(suite_results)
    clean_targets = [{k: v for k, v in r.items() if k != "outcome"} for r in suite_results]
    return {
        "source_manifest": "cil-clight-bridge/showcase/realworld_compcert/manifest.json",
        "selection": (
            "Deterministic ISO C99 entry harnesses (zero __fc_builtin.h / Frama_C_* calls) "
            "paired with verbatim upstream library TUs from /home/opam/corpus"
        ),
        "denominator_total_realworld_targets": denominator_realworld_targets,
        "suite_targets_total": suite_total,
        "total_translation_units": total_tus,
        "certified": certified,
        "rejected": rejected,
        "errors": errors,
        "timeouts": timeouts,
        "certification_rate_pct_of_suite": round(100.0 * certified / suite_total, 1) if suite_total > 0 else 0.0,
        "certification_rate_pct_of_realworld_19": (
            round(100.0 * certified / denominator_realworld_targets, 1) if denominator_realworld_targets > 0 else 0.0
        ),
        "certified_eva_certified": certified_eva_certified,
        "rejection_reasons": dict(sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
        "certified_targets": certified_targets,
        "targets": clean_targets,
    }


def measure_compcert_eligible_tus(
    *,
    manifest_path: pathlib.Path,
    realworld_work_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    timeout_s: int,
    jobs: int,
    slevel: int,
) -> dict[str, Any]:
    """Run per-TU `fc-certc --compile-only` across all 147 TUs from corpus_manifest.json."""
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    targets_raw: list[dict[str, Any]] = list(manifest["targets"])
    work_dir_str = str(realworld_work_dir)
    ccomp_bin = shutil.which("ccomp") or "ccomp"

    tu_entries: list[dict[str, Any]] = []
    for t in targets_raw:
        prep = _prepare_manifest_target(t, work_dir_str)
        for raw_s, p in prep["c_files"]:
            role, uses_fc_builtin = _classify_tu_role(p, realworld_work_dir)
            tu_entries.append(
                {
                    "target_id": prep["id"],
                    "tu_rel": raw_s,
                    "tu_path": p,
                    "tu_role": role,
                    "uses_fc_builtin": uses_fc_builtin,
                    "framac_extra": prep["framac_extra"],
                    "ccomp_extra": prep["ccomp_extra"],
                }
            )

    def _run_tu(entry: dict[str, Any]) -> dict[str, Any]:
        tu_path: pathlib.Path = entry["tu_path"]
        ccomp_extra: list[str] = list(entry["ccomp_extra"])
        framac_extra: list[str] = list(entry["framac_extra"])
        label = f"{entry['target_id']}:{entry['tu_rel']}"

        # Live CompCert eligibility probe (ccomp -c)
        ccomp_ok = False
        with tempfile.TemporaryDirectory(prefix="certc_tu_elig_") as td_s:
            out_o = pathlib.Path(td_s) / "probe.o"
            try:
                cc_proc = subprocess.run(
                    [ccomp_bin, "-c", *ccomp_extra, str(tu_path), "-o", str(out_o)],
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                )
                ccomp_ok = cc_proc.returncode == 0 and out_o.is_file()
            except subprocess.TimeoutExpired:
                ccomp_ok = False

        res = _run_fc_certc_item(
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            input_files=[tu_path],
            framac_extra=framac_extra,
            ccomp_extra=ccomp_extra,
            timeout_s=timeout_s,
            slevel=slevel,
            label=label,
            compile_only=True,
            cert_eva=False,
        )
        return {
            "target_id": entry["target_id"],
            "tu_rel": entry["tu_rel"],
            "tu_role": entry["tu_role"],
            "uses_fc_builtin": entry["uses_fc_builtin"],
            "ccomp_eligible": ccomp_ok,
            "outcome": res["outcome"],
            "reason": res["reason"],
            "error_kind": res["error_kind"],
            "failed_gate": res["failed_gate"],
            "elapsed_seconds": res["elapsed_seconds"],
        }

    tu_results: list[dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(_run_tu, e) for e in tu_entries]
        done_n = 0
        for fut in as_completed(futs):
            tu_results.append(fut.result())
            done_n += 1
            if done_n % 25 == 0 or done_n == len(tu_entries):
                print(
                    f"[compcert_eligible_tus] progress: {done_n}/{len(tu_entries)}",
                    file=sys.stderr,
                    flush=True,
                )

    order = {(e["target_id"], e["tu_rel"]): idx for idx, e in enumerate(tu_entries)}
    tu_results.sort(key=lambda r: order[(r["target_id"], r["tu_rel"])])

    total_tus = len(tu_results)
    ccomp_elig_total = sum(1 for r in tu_results if r["ccomp_eligible"])
    lib_rows = [r for r in tu_results if r["tu_role"] == "upstream_library"]
    lib_total = len(lib_rows)
    lib_elig_total = sum(1 for r in lib_rows if r["ccomp_eligible"])

    certified_all = 0
    certified_lib = 0
    rejected = 0
    errors = 0
    timeouts = 0
    reasons: Counter[str] = Counter()
    certified_tus: list[str] = []
    by_target: dict[str, dict[str, int]] = {}

    for r in tu_results:
        tid = str(r["target_id"])
        bt = by_target.setdefault(
            tid,
            {
                "total_tus": 0,
                "compcert_eligible": 0,
                "upstream_library_tus": 0,
                "upstream_library_eligible": 0,
                "certified": 0,
                "certified_upstream_library": 0,
            },
        )
        bt["total_tus"] += 1
        if r["ccomp_eligible"]:
            bt["compcert_eligible"] += 1
        is_lib = r["tu_role"] == "upstream_library"
        if is_lib:
            bt["upstream_library_tus"] += 1
            if r["ccomp_eligible"]:
                bt["upstream_library_eligible"] += 1

        outcome = str(r["outcome"])
        if outcome == "certified":
            certified_all += 1
            bt["certified"] += 1
            certified_tus.append(f"{tid}:{r['tu_rel']}")
            if is_lib:
                certified_lib += 1
                bt["certified_upstream_library"] += 1
        elif outcome == "timeout":
            timeouts += 1
            reasons["timeout"] += 1
        elif outcome == "error":
            errors += 1
            reasons[str(r["reason"])] += 1
        else:
            rejected += 1
            reasons[str(r["reason"])] += 1

    return {
        "source_manifest": "realworld-benchmark/corpus_manifest.json",
        "certification_mode": "compile_only_bridge",
        "selection": (
            "Per-TU fc-certc --compile-only (Frama-C AST parse/CIL export + Rocq CIL-to-Clight "
            "validation + CompCert ccomp -c ET_REL object emission) across all 147 TUs"
        ),
        "total_tus": total_tus,
        "compcert_eligible_total": ccomp_elig_total,
        "upstream_library_total": lib_total,
        "upstream_library_compcert_eligible": lib_elig_total,
        "certified_all_tus": certified_all,
        "certified_rate_pct_of_all_tus": round(100.0 * certified_all / total_tus, 1) if total_tus > 0 else 0.0,
        "certified_rate_pct_of_compcert_eligible": (
            round(100.0 * certified_all / ccomp_elig_total, 1) if ccomp_elig_total > 0 else 0.0
        ),
        "certified_upstream_library_tus": certified_lib,
        "certified_rate_pct_of_upstream_library_eligible": (
            round(100.0 * certified_lib / lib_elig_total, 1) if lib_elig_total > 0 else 0.0
        ),
        "rejected": rejected,
        "errors": errors,
        "timeouts": timeouts,
        "rejection_reasons": dict(sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
        "certified_tus": sorted(certified_tus),
        "by_target": by_target,
    }


def measure_realworld(
    *,
    manifest_path: pathlib.Path,
    realworld_work_dir: pathlib.Path,
    fc_certc_py: pathlib.Path,
    tools_dir: pathlib.Path,
    rocq_report: pathlib.Path,
    timeout_s: int,
    jobs: int,
    slevel: int,
    eva_domains: str | None = None,
    use_heuristics: bool = False,
    compcert_suite_manifest: pathlib.Path | None = None,
    corpus_dir: pathlib.Path | None = None,
    tu_timeout_s: int = 30,
    run_compcert_suite: bool = True,
    run_compcert_tus: bool = True,
) -> dict[str, Any]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    targets_raw: list[dict[str, Any]] = list(manifest["targets"])
    work_dir_str = str(realworld_work_dir)

    def _run_target(t: dict[str, Any]) -> dict[str, Any]:
        prep = _prepare_manifest_target(t, work_dir_str)
        tid = prep["id"]
        family = prep["family"]
        c_files = [p for _, p in prep["c_files"]]
        missing_files = prep["missing_files"]

        if missing_files or not c_files:
            return {
                "id": tid,
                "family": family,
                "tu_count": len(c_files),
                "outcome": "error",
                "status": "error",
                "failed_gate": None,
                "reason": "missing_source_file",
                "error_kind": None,
                "missing_files": missing_files,
                "certified_eva_functions": 0,
                "certified_eva_total_functions": 0,
                "certified_eva_all": False,
                "elapsed_seconds": 0.0,
            }

        res = _run_fc_certc_item(
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            input_files=c_files,
            framac_extra=prep["framac_extra"],
            ccomp_extra=prep["ccomp_extra"],
            timeout_s=timeout_s,
            slevel=slevel,
            label=tid,
            eva_domains=eva_domains,
            use_heuristics=use_heuristics,
            main_fn=prep["main_fn"],
        )
        return {
            "id": tid,
            "family": family,
            "tu_count": len(c_files),
            "outcome": res["outcome"],
            "status": res["outcome"],
            "failed_gate": res["failed_gate"],
            "reason": res["reason"],
            "error_kind": res["error_kind"],
            "certified_eva_functions": res["certified_eva_functions"],
            "certified_eva_total_functions": res["certified_eva_total_functions"],
            "certified_eva_all": res["certified_eva_all"],
            "elapsed_seconds": res["elapsed_seconds"],
        }

    target_results: list[dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = [pool.submit(_run_target, t) for t in targets_raw]
        for fut in as_completed(futs):
            r = fut.result()
            target_results.append(r)
            print(
                f"[realworld] {r['id']}: {r['outcome']} ({r['reason']}, {r['elapsed_seconds']}s)",
                file=sys.stderr,
                flush=True,
            )

    order = {str(t["id"]): idx for idx, t in enumerate(targets_raw)}
    target_results.sort(key=lambda r: order[str(r["id"])])

    certified = 0
    rejected = 0
    errors = 0
    timeouts = 0
    certified_eva_certified = 0
    total_tus = 0
    reasons: Counter[str] = Counter()
    certified_files: list[str] = []

    for r in target_results:
        total_tus += int(r["tu_count"])
        outcome = str(r["outcome"])
        if outcome == "certified":
            certified += 1
            certified_files.append(str(r["id"]))
            if r["certified_eva_all"]:
                certified_eva_certified += 1
        elif outcome == "timeout":
            timeouts += 1
            reasons["timeout"] += 1
        elif outcome == "error":
            errors += 1
            reasons[str(r["reason"])] += 1
        else:
            rejected += 1
            reasons[str(r["reason"])] += 1

    total = len(target_results)
    rate = round(100.0 * certified / total, 1) if total > 0 else 0.0
    clean_targets = [{k: v for k, v in r.items() if k != "outcome"} for r in target_results]

    result: dict[str, Any] = {
        "source_manifest": "realworld-benchmark/corpus_manifest.json",
        "selection": ("All 19 benchmark targets in realworld-benchmark/corpus_manifest.json evaluated on x86_64-linux"),
        "total_files": total,
        "total_translation_units": total_tus,
        "certified": certified,
        "rejected": rejected,
        "errors": errors,
        "timeouts": timeouts,
        "certification_rate_pct": rate,
        "certified_eva_certified": certified_eva_certified,
        "rejection_reasons": dict(sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
        "certified_files": certified_files,
        "targets": clean_targets,
    }

    if run_compcert_suite and compcert_suite_manifest is not None and compcert_suite_manifest.is_file():
        result["compcert_suite"] = measure_compcert_suite(
            suite_manifest_path=compcert_suite_manifest,
            corpus_dir=corpus_dir or pathlib.Path("/home/opam/corpus"),
            realworld_work_dir=realworld_work_dir,
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            timeout_s=timeout_s,
            jobs=jobs,
            default_slevel=slevel,
            denominator_realworld_targets=total,
            eva_domains=eva_domains,
            use_heuristics=use_heuristics,
        )

    if run_compcert_tus:
        result["compcert_eligible_tus"] = measure_compcert_eligible_tus(
            manifest_path=manifest_path,
            realworld_work_dir=realworld_work_dir,
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            timeout_s=tu_timeout_s,
            jobs=jobs,
            slevel=slevel,
        )

    return result


def main(argv: list[str] | None = None) -> int:
    default_suite_manifest = (
        pathlib.Path(__file__).resolve().parent.parent / "showcase" / "realworld_compcert" / "manifest.json"
    )
    parser = argparse.ArgumentParser(
        description="Measure fc-certc certification rate over ptests and realworld corpora"
    )
    parser.add_argument("--ptests-root", type=pathlib.Path, required=True)
    parser.add_argument("--manifest", type=pathlib.Path, required=True)
    parser.add_argument("--realworld-work-dir", type=pathlib.Path, required=True)
    parser.add_argument("--fc-certc-py", type=pathlib.Path, required=True)
    parser.add_argument("--tools-dir", type=pathlib.Path, required=True)
    parser.add_argument("--rocq-report", type=pathlib.Path, required=True)
    parser.add_argument("--image", default="framac-certc:local")
    parser.add_argument("--image-digest", required=True)
    parser.add_argument("--realworld-image", default="framac-realworld-corpus:local")
    parser.add_argument("--realworld-image-digest", required=True)
    parser.add_argument("--ptests-timeout", type=int, default=15)
    parser.add_argument("--realworld-timeout", type=int, default=60)
    parser.add_argument("--tu-timeout", type=int, default=30)
    parser.add_argument("--slevel", type=int, default=64)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--eva-domains", default=None, help="Comma-separated -eva-domains list passed to fc-certc")
    parser.add_argument(
        "--use-heuristics",
        action="store_true",
        help="Enable 50-core verified Eva heuristics in fc-certc",
    )
    parser.add_argument(
        "--compcert-suite-manifest",
        type=pathlib.Path,
        default=default_suite_manifest,
        help="Path to deterministic realworld_compcert/manifest.json",
    )
    parser.add_argument(
        "--corpus-dir",
        type=pathlib.Path,
        default=pathlib.Path("/home/opam/corpus"),
        help="Path to upstream corpus root inside container",
    )
    parser.add_argument("--skip-compcert-suite", action="store_true", help="Skip companion compcert_suite measurement")
    parser.add_argument(
        "--skip-compcert-tus",
        action="store_true",
        help="Skip companion compcert_eligible_tus per-TU measurement",
    )
    parser.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args(argv)

    ptests = measure_ptests(
        ptests_root=args.ptests_root,
        fc_certc_py=args.fc_certc_py,
        tools_dir=args.tools_dir,
        rocq_report=args.rocq_report,
        timeout_s=args.ptests_timeout,
        jobs=args.jobs,
        slevel=args.slevel,
        eva_domains=args.eva_domains,
        use_heuristics=bool(args.use_heuristics),
    )
    realworld = measure_realworld(
        manifest_path=args.manifest,
        realworld_work_dir=args.realworld_work_dir,
        fc_certc_py=args.fc_certc_py,
        tools_dir=args.tools_dir,
        rocq_report=args.rocq_report,
        timeout_s=args.realworld_timeout,
        jobs=args.jobs,
        slevel=args.slevel,
        eva_domains=args.eva_domains,
        use_heuristics=bool(args.use_heuristics),
        compcert_suite_manifest=args.compcert_suite_manifest,
        corpus_dir=args.corpus_dir,
        tu_timeout_s=args.tu_timeout,
        run_compcert_suite=not args.skip_compcert_suite,
        run_compcert_tus=not args.skip_compcert_tus,
    )

    total_files = int(ptests["total_files"]) + int(realworld["total_files"])
    certified = int(ptests["certified"]) + int(realworld["certified"])
    rejected = int(ptests["rejected"]) + int(realworld["rejected"])
    errors = int(ptests["errors"]) + int(realworld["errors"])
    timeouts = int(ptests["timeouts"]) + int(realworld["timeouts"])
    certified_eva_certified = int(ptests["certified_eva_certified"]) + int(realworld["certified_eva_certified"])
    combined_reasons: Counter[str] = Counter()
    for src in (ptests["rejection_reasons"], realworld["rejection_reasons"]):
        for k, v in src.items():
            combined_reasons[str(k)] += int(v)

    report: dict[str, Any] = {
        "schema_version": "1.0",
        "date": dt.datetime.now(dt.UTC).strftime("%Y-%m-%d"),
        "image": args.image,
        "image_digest": args.image_digest,
        "realworld_corpus_image": args.realworld_image,
        "realworld_corpus_image_digest": args.realworld_image_digest,
        "arch": "x86_64",
        "target": "x86_64-linux",
        "eva_domains": args.eva_domains if args.eva_domains else "cvalue",
        "use_heuristics": bool(args.use_heuristics),
        "timeout_seconds": {
            "ptests": args.ptests_timeout,
            "realworld_benchmark": args.realworld_timeout,
            "compcert_eligible_tus": args.tu_timeout,
        },
        "total_files": total_files,
        "certified": certified,
        "rejected": rejected,
        "errors": errors,
        "timeouts": timeouts,
        "certification_rate_pct": round(100.0 * certified / total_files, 1) if total_files > 0 else 0.0,
        "certified_eva_certified": certified_eva_certified,
        "rejection_reasons": dict(sorted(combined_reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
        "ptests": ptests,
        "realworld_benchmark": realworld,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    suite_s = ""
    if "compcert_suite" in realworld:
        cs = realworld["compcert_suite"]
        suite_s = f", compcert_suite={cs['certified']}/{cs['suite_targets_total']}"
    tu_s = ""
    if "compcert_eligible_tus" in realworld:
        ct = realworld["compcert_eligible_tus"]
        tu_s = (
            f", compcert_tus={ct['certified_all_tus']}/{ct['compcert_eligible_total']} "
            f"(lib={ct['certified_upstream_library_tus']}/{ct['upstream_library_compcert_eligible']})"
        )
    print(
        f"[measure_corpus_rate] wrote {args.out}: "
        f"ptests={ptests['certified']}/{ptests['total_files']} "
        f"({ptests['certification_rate_pct']}%, clean={ptests['preprocess_clean_rate_pct']}%), "
        f"realworld={realworld['certified']}/{realworld['total_files']} "
        f"({realworld['certification_rate_pct']}%){suite_s}{tu_s}",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
