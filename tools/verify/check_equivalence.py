#!/usr/bin/env python3
"""Offline Docker equivalence harness: legacy `verify.sh` vs `tools/verify/run_verify.py`.

Follows AGENTS.md Section 2 strictly:
  - Always `--network=none` (zero network access).
  - Never uses `-v` bind mounts (uses `docker create` + `docker cp` + `docker start -a`
    + `docker cp` + `docker rm -f`).
  - Always cleans up ephemeral containers in `finally`.
  - Runs both original `<stage>/rocq/verify.sh` and `tools/verify/run_verify.py --config stage.toml`
    on separate fresh writable copies inside `/tmp/work_orig` and `/tmp/work_new`, then compares
    `rocq_report.json` key-for-key and value-for-value (modulo documented volatile timing fields)
    and every extracted `.ml`/`.mli` byte-for-byte.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import uuid
from pathlib import Path
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parents[2]
_TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from verify.config import load_config  # noqa: E402

# Explicitly documented volatile fields (wall-clock build duration only).
VOLATILE_KEYS: frozenset[str] = frozenset({"build_time_seconds", "build_seconds"})

_THEORY_NAME_RE = re.compile(r"\(name\s+(\w+)\)")
_THEORIES_RE = re.compile(r"\(theories\s+([^)]+)\)")
_SIBLING_RE = re.compile(r"\.\./\.\./([\w.-]+)/rocq\b")
_SKIP_DIRS = {"_build", "__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache"}

_INNER_SCRIPT = r"""#!/usr/bin/env bash
set -u
stage="$1"
limit="$2"

mkdir -p /tmp/out/orig /tmp/out/new

# Pass A: original verify.sh on fresh writable copy
cp -r /tmp/src /tmp/work_orig
(
  cd "/tmp/work_orig/${stage}/rocq"
  timeout "${limit}" bash ./verify.sh
) > /tmp/out/orig/verify.log 2>&1
echo "$?" > /tmp/out/orig/rc
[ -f "/tmp/work_orig/${stage}/rocq/rocq_report.json" ] && \
  cp -f "/tmp/work_orig/${stage}/rocq/rocq_report.json" /tmp/out/orig/rocq_report.json
[ -d "/tmp/work_orig/${stage}/rocq/extracted" ] && \
  cp -r "/tmp/work_orig/${stage}/rocq/extracted" /tmp/out/orig/extracted

# Pass B: tools/verify/run_verify.py on separate fresh writable copy
cp -r /tmp/src /tmp/work_new
(
  cd "/tmp/work_new/${stage}/rocq"
  timeout "${limit}" python3 /tmp/work_new/tools/verify/run_verify.py --config "/tmp/work_new/${stage}/rocq/stage.toml"
) > /tmp/out/new/verify.log 2>&1
echo "$?" > /tmp/out/new/rc
[ -f "/tmp/work_new/${stage}/rocq/rocq_report.json" ] && \
  cp -f "/tmp/work_new/${stage}/rocq/rocq_report.json" /tmp/out/new/rocq_report.json
[ -d "/tmp/work_new/${stage}/rocq/extracted" ] && \
  cp -r "/tmp/work_new/${stage}/rocq/extracted" /tmp/out/new/extracted

exit 0
"""


def compare_reports(orig: dict[str, Any], new: dict[str, Any]) -> list[str]:
    """Compare two `rocq_report.json` dicts key-for-key and value-for-value modulo `VOLATILE_KEYS`."""
    diffs: list[str] = []
    orig_keys = list(orig.keys())
    new_keys = list(new.keys())
    if orig_keys != new_keys:
        missing = sorted(set(orig_keys) - set(new_keys))
        extra = sorted(set(new_keys) - set(orig_keys))
        diffs.append(f"key order/set differs: missing={missing}, extra={extra}")
        if not missing and not extra:
            diffs.append(f"key order mismatch: orig={orig_keys} vs new={new_keys}")

    for k in orig_keys:
        if k not in new:
            continue
        if k in VOLATILE_KEYS:
            if not (isinstance(orig[k], (int, float)) and isinstance(new[k], (int, float))):
                diffs.append(f"volatile key {k!r} not numeric: orig={orig[k]!r}, new={new[k]!r}")
            elif orig[k] < 0 or new[k] < 0:
                diffs.append(f"volatile key {k!r} negative: orig={orig[k]!r}, new={new[k]!r}")
            continue
        if orig[k] != new[k]:
            diffs.append(f"key {k!r} differs:\n  orig={json.dumps(orig[k])[:240]}\n  new ={json.dumps(new[k])[:240]}")
    return diffs


def compare_extracted_dirs(orig_dir: Path, new_dir: Path) -> list[str]:
    """Compare all extracted files byte-for-byte between two directories."""
    diffs: list[str] = []
    orig_files = sorted(p.name for p in orig_dir.iterdir() if p.is_file()) if orig_dir.is_dir() else []
    new_files = sorted(p.name for p in new_dir.iterdir() if p.is_file()) if new_dir.is_dir() else []
    if orig_files != new_files:
        diffs.append(f"extracted file list differs: orig={orig_files} vs new={new_files}")
        return diffs
    for fname in orig_files:
        ob = (orig_dir / fname).read_bytes()
        nb = (new_dir / fname).read_bytes()
        if ob != nb:
            oh = hashlib.sha256(ob).hexdigest()[:16]
            nh = hashlib.sha256(nb).hexdigest()[:16]
            diffs.append(f"extracted/{fname} differs: orig={len(ob)}B ({oh}) vs new={len(nb)}B ({nh})")
    return diffs


def _needed_sibling_dirs(root: Path, stage: str) -> list[str]:
    """Collect all sibling stage directories needed by `stage` transitively."""
    theories: dict[str, str] = {}
    for dune in root.glob("*/rocq/dune"):
        m = _THEORY_NAME_RE.search(dune.read_text(encoding="utf-8"))
        if m:
            theories[m.group(1)] = dune.parts[-3]

    seen: set[str] = set()
    todo = [stage]
    while todo:
        cur = todo.pop()
        found: set[str] = set()
        dune = root / cur / "rocq" / "dune"
        if dune.is_file():
            m = _THEORIES_RE.search(dune.read_text(encoding="utf-8"))
            if m:
                found.update(theories[t] for t in m.group(1).split() if t in theories)
        vsh = root / cur / "rocq" / "verify.sh"
        if vsh.is_file():
            found.update(
                s for s in _SIBLING_RE.findall(vsh.read_text(encoding="utf-8")) if (root / s / "rocq").is_dir()
            )
        toml_p = root / cur / "rocq" / "stage.toml"
        if toml_p.is_file():
            cfg = load_config(toml_p)
            for dep in cfg.build.deps:
                parts = Path(dep.dir).parts
                if len(parts) >= 2 and (root / parts[-2] / "rocq").is_dir():
                    found.add(parts[-2])
            if cfg.hygiene.shim_ref_dir:
                parts = Path(cfg.hygiene.shim_ref_dir).parts
                if len(parts) >= 2 and (root / parts[-2] / "rocq").is_dir():
                    found.add(parts[-2])
        for name in sorted(found):
            if name != stage and name not in seen:
                seen.add(name)
                todo.append(name)
    return sorted(seen)


def _ignore_junk(_src: str, names: list[str]) -> set[str]:
    return {n for n in names if n in _SKIP_DIRS or n.endswith((".lia.cache", ".nia.cache", ".nra.cache"))}


def check_stage_equivalence(
    root: Path,
    stage: str,
    image: str,
    *,
    timeout_seconds: int = 1500,
) -> dict[str, Any]:
    """Run legacy `verify.sh` and `run_verify.py` in an offline Docker container and compare outputs."""
    siblings = _needed_sibling_dirs(root, stage)
    cid = f"phase7-equiv-{stage}-{uuid.uuid4().hex[:8]}"

    with tempfile.TemporaryDirectory(prefix=f"equiv-{stage}-") as td_s:
        td = Path(td_s)
        src_stage = td / "src"
        src_stage.mkdir()

        # Copy tools/verify (excluding tests/__pycache__)
        shutil.copytree(root / "tools" / "verify", src_stage / "tools" / "verify", ignore=_ignore_junk)
        # Copy target stage's rocq/ and diff/diff_report.json if present
        shutil.copytree(root / stage / "rocq", src_stage / stage / "rocq", ignore=_ignore_junk)
        diff_rep = root / stage / "diff" / "diff_report.json"
        if diff_rep.is_file():
            (src_stage / stage / "diff").mkdir(parents=True, exist_ok=True)
            shutil.copy2(diff_rep, src_stage / stage / "diff" / "diff_report.json")
        # Copy sibling rocq/ directories
        for sib in siblings:
            shutil.copytree(root / sib / "rocq", src_stage / sib / "rocq", ignore=_ignore_junk)

        runner_sh = td / "run_equiv.sh"
        runner_sh.write_text(_INNER_SCRIPT, encoding="utf-8", newline="\n")

        out_dir = td / "out"
        try:
            subprocess.run(
                [
                    "docker",
                    "create",
                    "--name",
                    cid,
                    "--network=none",
                    image,
                    "bash",
                    "/tmp/run_equiv.sh",
                    stage,
                    str(timeout_seconds),
                ],
                check=True,
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            subprocess.run(["docker", "cp", str(src_stage), f"{cid}:/tmp/src"], check=True, capture_output=True)
            subprocess.run(
                ["docker", "cp", str(runner_sh), f"{cid}:/tmp/run_equiv.sh"], check=True, capture_output=True
            )
            subprocess.run(["docker", "start", "-a", cid], check=True, capture_output=True)
            subprocess.run(["docker", "cp", f"{cid}:/tmp/out", str(out_dir)], check=True, capture_output=True)
        finally:
            subprocess.run(["docker", "rm", "-f", cid], check=False, capture_output=True)

        orig_rc = int((out_dir / "orig" / "rc").read_text(encoding="utf-8").strip())
        new_rc = int((out_dir / "new" / "rc").read_text(encoding="utf-8").strip())
        orig_log_tail = (
            (out_dir / "orig" / "verify.log").read_text(encoding="utf-8", errors="replace").splitlines()[-25:]
        )
        new_log_tail = (out_dir / "new" / "verify.log").read_text(encoding="utf-8", errors="replace").splitlines()[-25:]

        report_diffs: list[str] = []
        extracted_diffs: list[str] = []
        volatile_values: dict[str, dict[str, Any]] = {}

        if orig_rc == 0 and new_rc == 0:
            orig_rep = json.loads((out_dir / "orig" / "rocq_report.json").read_text(encoding="utf-8"))
            new_rep = json.loads((out_dir / "new" / "rocq_report.json").read_text(encoding="utf-8"))
            report_diffs = compare_reports(orig_rep, new_rep)
            extracted_diffs = compare_extracted_dirs(out_dir / "orig" / "extracted", out_dir / "new" / "extracted")
            for vk in sorted(VOLATILE_KEYS):
                if vk in orig_rep or vk in new_rep:
                    volatile_values[vk] = {"orig": orig_rep.get(vk), "new": new_rep.get(vk)}

        passed = orig_rc == 0 and new_rc == 0 and not report_diffs and not extracted_diffs
        return {
            "stage": stage,
            "image": image,
            "siblings": siblings,
            "passed": passed,
            "orig_rc": orig_rc,
            "new_rc": new_rc,
            "report_diffs": report_diffs,
            "extracted_diffs": extracted_diffs,
            "volatile_fields": volatile_values,
            "orig_log_tail": orig_log_tail if not passed else [],
            "new_log_tail": new_log_tail if not passed else [],
        }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify offline Docker equivalence between legacy verify.sh and tools/verify/run_verify.py."
    )
    parser.add_argument("--image", required=True, help="Track B Rocq Docker image tag (e.g. kernel-spec-rocq:local).")
    parser.add_argument("--timeout", type=int, default=1500, help="Per-pass timeout in seconds (default: 1500).")
    parser.add_argument("--jobs", type=int, default=1, help="Number of stages to verify in parallel (default: 1).")
    parser.add_argument("--all", action="store_true", help="Verify all covered stages that have a rocq/stage.toml.")
    parser.add_argument("--root", type=Path, default=_REPO_ROOT, help="Repository root directory.")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON results output path.")
    parser.add_argument("stages", nargs="*", help="One or more stage directory names to verify.")
    args = parser.parse_args(argv)

    root = args.root.resolve()
    stages = sorted(p.parts[-3] for p in root.glob("*/rocq/stage.toml")) if args.all else list(args.stages)
    if not stages:
        parser.error("provide one or more stage names or --all")

    results_by_stage: dict[str, dict[str, Any]] = {}
    all_ok = True

    def _report_one(res: dict[str, Any]) -> None:
        nonlocal all_ok
        st = res["stage"]
        if res["passed"]:
            print(
                f"  PASS: {st} -- identical rocq_report.json + extracted/ (volatile: {res['volatile_fields']})",
                flush=True,
            )
        else:
            all_ok = False
            print(f"  FAIL: {st} -- orig_rc={res['orig_rc']}, new_rc={res['new_rc']}", flush=True)
            for d in res["report_diffs"]:
                print(f"    REPORT DIFF: {d}", flush=True)
            for d in res["extracted_diffs"]:
                print(f"    EXTRACTED DIFF: {d}", flush=True)
            if res["orig_log_tail"]:
                print("    --- orig log tail ---", flush=True)
                print("\n".join("      " + ln for ln in res["orig_log_tail"][-15:]), flush=True)
            if res["new_log_tail"]:
                print("    --- new log tail ---", flush=True)
                print("\n".join("      " + ln for ln in res["new_log_tail"][-15:]), flush=True)

    jobs = max(1, int(args.jobs))
    if jobs == 1:
        for stage in stages:
            print(f"=== Equivalence check: {stage} (image={args.image}) ===", flush=True)
            res = check_stage_equivalence(root, stage, args.image, timeout_seconds=args.timeout)
            results_by_stage[stage] = res
            _report_one(res)
    else:
        print(f"Running {len(stages)} stages in parallel (jobs={jobs}, image={args.image})...", flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = {
                pool.submit(check_stage_equivalence, root, st, args.image, timeout_seconds=args.timeout): st
                for st in stages
            }
            done_count = 0
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                done_count += 1
                results_by_stage[res["stage"]] = res
                print(f"[{done_count}/{len(stages)}] {res['stage']}:", flush=True)
                _report_one(res)

    results = [results_by_stage[s] for s in stages]
    passed_cnt = sum(1 for r in results if r["passed"])
    print(f"SUMMARY: {passed_cnt}/{len(results)} stages passed equivalence.", flush=True)
    if args.json_out is not None:
        args.json_out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
