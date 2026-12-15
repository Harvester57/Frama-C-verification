#!/usr/bin/env python3
"""Measure end-to-end fc-certc certification rate over ptests and realworld-benchmark.

Runs fc-certc offline inside framac-certc:local against:
  1. All .c files under Frama-C's tests/ directory (upstream ptests C corpus).
  2. All 19 benchmark targets defined in realworld-benchmark/corpus_manifest.json.

Produces a deterministic JSON report suitable for registration in ledger companion
reports and transparent documentation in cil-clight-bridge/README.md.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import pathlib
import shlex
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from typing import Any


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

    if failed_gate in ("compile_gate", "elf_gate"):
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
) -> dict[str, Any]:
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="certc_meas_") as tmp_s:
        tmp_dir = pathlib.Path(tmp_s)
        out_bin = tmp_dir / "out.bin"
        cert_json = tmp_dir / "out.cert.json"
        cmd = [
            sys.executable,
            str(fc_certc_py),
            "--target",
            "x86_64-linux",
            "--cert-eva",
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
    return {
        "source_root": str(ptests_root),
        "selection": "All .c files discovered recursively under Frama-C tests/ (unfiltered)",
        "total_files": total,
        "certified": certified,
        "rejected": rejected,
        "errors": errors,
        "timeouts": timeouts,
        "certification_rate_pct": rate,
        "certified_eva_certified": certified_eva_certified,
        "rejection_reasons": dict(sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
        "by_subdirectory": dict(sorted(by_subdir.items())),
        "certified_files": sorted(certified_files),
        "certified_eva_files": sorted(certified_eva_files),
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
) -> dict[str, Any]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    targets_raw: list[dict[str, Any]] = list(manifest["targets"])
    work_dir_str = str(realworld_work_dir)

    def _run_target(t: dict[str, Any]) -> dict[str, Any]:
        tid = str(t["id"])
        family = str(t.get("family", ""))
        cwd = pathlib.Path(str(t["workdir"]).replace("{WORK_DIR}", work_dir_str))
        cpp_extra_raw = str(t.get("cpp_extra_args", "")).replace("{WORK_DIR}", work_dir_str).strip()

        c_files: list[pathlib.Path] = []
        extra_includes: list[str] = []
        missing_files: list[str] = []
        for raw_src in t["sources_files"]:
            src_str = str(raw_src).replace("{WORK_DIR}", work_dir_str)
            p = pathlib.Path(src_str)
            if not p.is_absolute():
                p = (cwd / p).resolve()
            if not p.is_file():
                missing_files.append(str(p))
            elif p.suffix == ".h":
                extra_includes.extend(["-include", str(p)])
            else:
                c_files.append(p)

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

        ccomp_cpp = _extract_ccomp_cpp_flags(cpp_extra_raw)
        # Resolve relative -I paths against target workdir
        resolved_ccomp: list[str] = []
        resolved_fc_cpp_tokens: list[str] = []
        i = 0
        while i < len(ccomp_cpp):
            tok = ccomp_cpp[i]
            if tok == "-I" and i + 1 < len(ccomp_cpp):
                inc = pathlib.Path(ccomp_cpp[i + 1])
                if not inc.is_absolute():
                    inc = (cwd / inc).resolve()
                resolved_ccomp.extend(["-I", str(inc)])
                resolved_fc_cpp_tokens.append(f"-I{inc}")
                i += 2
                continue
            if tok.startswith("-I") and len(tok) > 2:
                inc = pathlib.Path(tok[2:])
                if not inc.is_absolute():
                    inc = (cwd / inc).resolve()
                resolved_ccomp.append(f"-I{inc}")
                resolved_fc_cpp_tokens.append(f"-I{inc}")
                i += 1
                continue
            resolved_ccomp.append(tok)
            resolved_fc_cpp_tokens.append(tok)
            i += 1

        if extra_includes:
            resolved_ccomp.extend(extra_includes)
            resolved_fc_cpp_tokens.extend(extra_includes)

        # Also include workdir itself for local stubs headers
        resolved_ccomp.append(f"-I{cwd}")
        resolved_fc_cpp_tokens.append(f"-I{cwd}")

        framac_extra: list[str] = []
        if resolved_fc_cpp_tokens:
            cpp_joined = " ".join(shlex.quote(tok) for tok in resolved_fc_cpp_tokens)
            framac_extra.append(f"-cpp-extra-args={cpp_joined}")

        res = _run_fc_certc_item(
            fc_certc_py=fc_certc_py,
            tools_dir=tools_dir,
            rocq_report=rocq_report,
            input_files=c_files,
            framac_extra=framac_extra,
            ccomp_extra=resolved_ccomp,
            timeout_s=timeout_s,
            slevel=slevel,
            label=tid,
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
    return {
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


def main(argv: list[str] | None = None) -> int:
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
    parser.add_argument("--slevel", type=int, default=64)
    parser.add_argument("--jobs", type=int, default=3)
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
        "timeout_seconds": {
            "ptests": args.ptests_timeout,
            "realworld_benchmark": args.realworld_timeout,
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
    print(
        f"[measure_corpus_rate] wrote {args.out}: "
        f"ptests={ptests['certified']}/{ptests['total_files']} ({ptests['certification_rate_pct']}%), "
        f"realworld={realworld['certified']}/{realworld['total_files']} ({realworld['certification_rate_pct']}%)",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
