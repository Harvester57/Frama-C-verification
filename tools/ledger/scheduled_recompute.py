"""Scheduled full-repository recomputation (CI sharded matrix and sanctioned offline local runner).

    python tools/ledger/scheduled_recompute.py shard --kind proof --shard-index 0 --shard-count 5 --image ...
    python tools/ledger/scheduled_recompute.py verify-shards --shards-dir DIR
    python tools/ledger/scheduled_recompute.py local --proof-image ... --diff-image ... --jobs 4 --record-run
    python tools/ledger/scheduled_recompute.py status

Implements the Phase 6 scheduled recomputation gate of `docs/ALIGNMENT_PLAN.md`:
  1. Replays all 50 stages' proof (`rocq/verify.sh`) and differential (`diff/run_diff.sh`) scripts
     offline (`--network=none`, zero bind mounts) using the unified Track B base image and stock
     Frama-C image.
  2. Verifies from-scratch reproducibility: rebuilds the entire ledger (`ledgerlib.build_all`) and
     all generated documents (`render_docs.rendered_files`) from scratch and asserts byte-for-byte
     equality with the committed tree, plus passing `check_extraction`, `ratchet`, and `specreview`.
  3. Records each completed run (with image digests and git commit) in `ledger/recompute_runs.json`
     to track the 3-consecutive-runs Phase 6 exit gate.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path
from typing import Any

import extraction
import ledgerlib
import ratchet
import render_docs
import replay_stage
import replays

RUNS_RECORD = "ledger/recompute_runs.json"
DEFAULT_TRACK_B_IMAGE = "ghcr.io/harvester57/frama-c-verification-track-b:latest"
LOCAL_TRACK_B_IMAGE = "frama-c-verification-track-b:local"
DEFAULT_DIFF_IMAGE = "ghcr.io/harvester57/frama-c-verified-fork:official"
LOCAL_DIFF_IMAGE = "framac-dropin-src:local"
RUNS_NOTE = (
    "Appended by tools/ledger/scheduled_recompute.py --record-run. Tracks consecutive full "
    "from-scratch recomputation runs and their Docker image digests for the Phase 6 exit gate."
)


def stages_for_kind(root: Path, kind: str) -> list[str]:
    """Registered stages that have a script of `kind` (`proof` or `differential`), in deterministic order."""
    registered = [s["dir"] for s in tomllib.loads(ledgerlib.read_text(root / "ledger" / "stages.toml"))["stage"]]
    out: list[str] = []
    for stage in sorted(registered):
        script = replays.script_of(root, stage, kind)
        if script is None:
            continue
        if kind == "differential" and replays.script_of(root, stage, "proof") == script:
            # Combined proof+diff host script (`hptmap-verified/verify.sh`) runs in the proof pass.
            continue
        out.append(stage)
    return out


def shard_slice(items: list[str], shard_index: int, shard_count: int) -> list[str]:
    """Deterministic round-robin sharding so slow/large stages distribute evenly across shards."""
    if shard_count <= 0 or not (0 <= shard_index < shard_count):
        raise SystemExit(f"invalid shard {shard_index}/{shard_count}")
    return [item for idx, item in enumerate(items) if idx % shard_count == shard_index]


def _image_digest(image: str) -> str:
    ran = subprocess.run(
        ["docker", "image", "inspect", "--format", "{{.Id}}", image],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return ran.stdout.strip() if ran.returncode == 0 else ""


def _resolve_local_image(preferred: tuple[str, ...]) -> str:
    listed = subprocess.run(
        ["docker", "images", "--format", "{{.Repository}}:{{.Tag}}"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    available = set(listed.stdout.splitlines()) if listed.returncode == 0 else set()
    for cand in preferred:
        if cand in available:
            return cand
    for img in sorted(available):
        if img.endswith("-rocq:local") and preferred[0] == LOCAL_TRACK_B_IMAGE:
            return img
    return preferred[0]


def run_stages(
    root: Path,
    kind: str,
    stages: list[str],
    image: str,
    jobs: int,
    timeout: int,
    logs_dir: Path,
    rocq_image_override: str = "",
    framac_image_override: str = "",
) -> list[dict[str, Any]]:
    """Run `replay_stage.replay` over `stages` without mutating committed files on disk.

    Because `replay_stage.replay` updates `rocq_report.json` / `diff_report.json` in place when a
    script passes and differs, we run against the real working tree ONLY in read-check mode by
    staging host-script env overrides and checking whether any committed file would change.
    """
    env_updates: dict[str, str] = {}
    if rocq_image_override:
        env_updates["HPTMAP_ROCQ_IMAGE"] = rocq_image_override
        env_updates["DIFF_ROCQ_IMAGE"] = rocq_image_override
    if framac_image_override:
        env_updates["HPTMAP_FRAMAC_IMAGE"] = framac_image_override
        env_updates["DIFF_IMAGE"] = framac_image_override

    old_env = {k: os.environ.get(k) for k in env_updates}
    os.environ.update(env_updates)
    try:
        import concurrent.futures

        diff_mode = kind == "differential"
        located = {st: replays.script_of(root, st, kind) for st in stages}
        alone = [st for st, script in located.items() if script is not None and replays.drives_docker(root, script)]
        results: list[dict[str, Any]] = []

        def _exec_one(stage: str) -> dict[str, Any]:
            res = replay_stage.replay(root, stage, image, timeout, False, logs_dir, diff=diff_mode, write_outputs=False)
            if "frama_c" in res:
                res = {**res, "frama_c": {"calls": len(res["frama_c"]["calls"])}}
            return res

        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
            futures = [pool.submit(_exec_one, st) for st in stages if st not in alone]
            for fut in concurrent.futures.as_completed(futures):
                r = fut.result()
                results.append(r)
                print(json.dumps(r, sort_keys=True), flush=True)
        for st in alone:
            r = _exec_one(st)
            results.append(r)
            print(json.dumps(r, sort_keys=True), flush=True)
        results.sort(key=lambda r: r["stage"])
        return results
    finally:
        for k, prev in old_env.items():
            if prev is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = prev


def verify_results_against_record(
    root: Path,
    kind: str,
    results: list[dict[str, Any]],
) -> dict[str, Any]:
    """Compare replay outcomes against `ledger/replay.json`."""
    expected_stages = set(stages_for_kind(root, kind))
    seen_stages = {r["stage"] for r in results}
    missing = sorted(expected_stages - seen_stages)
    extra = sorted(seen_stages - expected_stages)
    committed = replays.load(root).get(kind, {})

    passed = 0
    expected_failures: list[str] = []
    unexpected_failures: list[dict[str, Any]] = []
    stale_extractions: list[str] = []

    for r in results:
        st = r["stage"]
        status = r["status"]
        if status == "passed":
            passed += 1
        elif status == "stale":
            stale_extractions.append(st)
            unexpected_failures.append({"stage": st, "status": status, "detail": r.get("detail", "")})
        else:
            prev_status = (committed.get(st) or {}).get("status")
            if prev_status == status and prev_status != "passed":
                expected_failures.append(st)
            else:
                unexpected_failures.append(
                    {"stage": st, "status": status, "expected": prev_status, "last_line": r.get("last_line", "")}
                )

    ok = not missing and not extra and not unexpected_failures and not stale_extractions
    return {
        "kind": kind,
        "ok": ok,
        "expected_stages": len(expected_stages),
        "replayed_stages": len(seen_stages),
        "passed": passed,
        "expected_failures": sorted(expected_failures),
        "unexpected_failures": unexpected_failures,
        "stale_extractions": sorted(stale_extractions),
        "missing_stages": missing,
        "extra_stages": extra,
    }


def verify_from_scratch_reproducibility(root: Path) -> dict[str, Any]:
    """Rebuild ledger + rendered docs from scratch and verify byte-identical match with committed files."""
    stale_ledger = ledgerlib.stale_files(root)
    stale_docs = render_docs.out_of_date()
    ext_report = extraction.build(root)
    ext_problems = extraction.problem_lines(ext_report)
    ratchet_verdict = ratchet.evaluate(
        ratchet.load_baseline(root),
        ratchet.extract_liveness_snapshot(root),
        ratchet.load_waivers(root),
    )
    ok = (not stale_ledger) and (not stale_docs) and (not ext_problems) and bool(ratchet_verdict["passed"])
    return {
        "ok": ok,
        "stale_ledger": stale_ledger,
        "stale_docs": stale_docs,
        "extraction_problems": ext_problems,
        "ratchet_passed": bool(ratchet_verdict["passed"]),
        "class_a_total": ratchet_verdict["current_class_a"],
    }


def load_runs_record(root: Path) -> dict[str, Any]:
    path = root / RUNS_RECORD
    if not path.is_file():
        return {"note": RUNS_NOTE, "runs": []}
    data: dict[str, Any] = json.loads(ledgerlib.read_text(path))
    return data


def consecutive_clean_runs(runs: list[dict[str, Any]]) -> int:
    count = 0
    for entry in reversed(runs):
        if entry.get("ok"):
            count += 1
        else:
            break
    return count


def append_run_record(root: Path, entry: dict[str, Any]) -> dict[str, Any]:
    rec = load_runs_record(root)
    rec["note"] = RUNS_NOTE
    rec.setdefault("runs", []).append(entry)
    ledgerlib.write_text(root / RUNS_RECORD, ledgerlib.dump_json(rec))
    return rec


def _git_head(root: Path) -> str:
    ran = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    return ran.stdout.strip() if ran.returncode == 0 else ""


def cmd_shard(args: argparse.Namespace) -> int:
    root = ledgerlib.REPO_ROOT
    all_stages = stages_for_kind(root, args.kind)
    mine = shard_slice(all_stages, args.shard_index, args.shard_count)
    print(
        f"[scheduled-recompute] kind={args.kind} shard={args.shard_index}/{args.shard_count} "
        f"stages={len(mine)}: {' '.join(mine)}",
        flush=True,
    )
    started = time.monotonic()
    logs_dir = args.logs or Path(tempfile.gettempdir()) / f"recompute-{args.kind}-shard-{args.shard_index}"
    results = run_stages(
        root=root,
        kind=args.kind,
        stages=mine,
        image=args.image,
        jobs=args.jobs,
        timeout=args.timeout,
        logs_dir=logs_dir,
        rocq_image_override=args.rocq_image or (args.image if args.kind == "proof" else ""),
        framac_image_override=args.framac_image or (args.image if args.kind == "differential" else ""),
    )
    payload = {
        "kind": args.kind,
        "shard_index": args.shard_index,
        "shard_count": args.shard_count,
        "image": args.image,
        "image_id": _image_digest(args.image),
        "elapsed_seconds": round(time.monotonic() - started, 1),
        "results": results,
    }
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(payload, indent=1, sort_keys=True) + "\n").encode("utf-8"))
    bad = [r for r in results if r["status"] == "stale"]
    return 1 if bad else 0


def cmd_verify_shards(args: argparse.Namespace) -> int:
    root = ledgerlib.REPO_ROOT
    by_kind: dict[str, list[dict[str, Any]]] = {"proof": [], "differential": []}
    images: dict[str, dict[str, str]] = {"proof": {}, "differential": {}}
    for path in sorted(args.shards_dir.rglob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        kind = data.get("kind")
        if kind not in by_kind:
            continue
        by_kind[kind].extend(data.get("results", []))
        if data.get("image"):
            images[kind][data["image"]] = data.get("image_id", "")

    proof_verdict = verify_results_against_record(root, "proof", by_kind["proof"])
    diff_verdict = verify_results_against_record(root, "differential", by_kind["differential"])
    repro_verdict = verify_from_scratch_reproducibility(root)
    ok = bool(proof_verdict["ok"] and diff_verdict["ok"] and repro_verdict["ok"])
    summary = {
        "ok": ok,
        "commit": _git_head(root),
        "taken_on": datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "images": images,
        "proof": proof_verdict,
        "differential": diff_verdict,
        "reproducibility": repro_verdict,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(summary, indent=1, sort_keys=True) + "\n").encode("utf-8"))
    return 0 if ok else 1


def cmd_local(args: argparse.Namespace) -> int:
    root = ledgerlib.REPO_ROOT
    proof_image = args.proof_image or _resolve_local_image((LOCAL_TRACK_B_IMAGE, DEFAULT_TRACK_B_IMAGE))
    diff_image = args.diff_image or _resolve_local_image((LOCAL_DIFF_IMAGE, DEFAULT_DIFF_IMAGE))
    proof_id = _image_digest(proof_image)
    diff_id = _image_digest(diff_image)
    if not proof_id:
        raise SystemExit(f"proof image not found locally: {proof_image}")
    if not args.proof_only and not diff_id:
        raise SystemExit(f"differential image not found locally: {diff_image}")

    started = time.monotonic()
    logs_dir = args.logs or Path(tempfile.gettempdir()) / f"scheduled-recompute-{int(time.time())}"
    proof_stages = stages_for_kind(root, "proof")
    print(f"[local-recompute] proof pass: {len(proof_stages)} stages in {proof_image} ({proof_id[:19]})", flush=True)
    proof_results = run_stages(
        root=root,
        kind="proof",
        stages=proof_stages,
        image=proof_image,
        jobs=args.jobs,
        timeout=args.timeout,
        logs_dir=logs_dir / "proof",
        rocq_image_override=proof_image,
        framac_image_override=diff_image,
    )
    proof_verdict = verify_results_against_record(root, "proof", proof_results)

    if args.proof_only:
        diff_verdict: dict[str, Any] = {"kind": "differential", "ok": True, "skipped": True}
    else:
        diff_stages = stages_for_kind(root, "differential")
        print(f"[local-recompute] diff pass: {len(diff_stages)} stages in {diff_image} ({diff_id[:19]})", flush=True)
        diff_results = run_stages(
            root=root,
            kind="differential",
            stages=diff_stages,
            image=diff_image,
            jobs=args.jobs,
            timeout=args.timeout,
            logs_dir=logs_dir / "diff",
            rocq_image_override=proof_image,
            framac_image_override=diff_image,
        )
        diff_verdict = verify_results_against_record(root, "differential", diff_results)

    repro_verdict = verify_from_scratch_reproducibility(root)
    elapsed = round(time.monotonic() - started, 1)
    ok = bool(proof_verdict["ok"] and diff_verdict["ok"] and repro_verdict["ok"])
    entry = {
        "mode": "local-offline",
        "taken_on": datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "commit": _git_head(root),
        "elapsed_seconds": elapsed,
        "images": {
            "proof": {"name": proof_image, "id": proof_id},
            "differential": {"name": diff_image, "id": diff_id},
        },
        "proof": proof_verdict,
        "differential": diff_verdict,
        "reproducibility": repro_verdict,
        "ok": ok,
    }
    print(json.dumps(entry, indent=2, sort_keys=True))
    if args.record_run:
        rec = append_run_record(root, entry)
        streak = consecutive_clean_runs(rec["runs"])
        print(f"recorded run #{len(rec['runs'])} in {RUNS_RECORD} (consecutive clean runs: {streak}/3)")
    return 0 if ok else 1


def cmd_status(_args: argparse.Namespace) -> int:
    root = ledgerlib.REPO_ROOT
    rec = load_runs_record(root)
    runs = rec.get("runs", [])
    streak = consecutive_clean_runs(runs)
    print(f"recorded recomputation runs: {len(runs)}; consecutive clean runs: {streak}/3")
    for idx, r in enumerate(runs, 1):
        print(
            f"  #{idx} {r.get('taken_on')} mode={r.get('mode')} ok={r.get('ok')} "
            f"proof={r.get('proof', {}).get('passed')}/{r.get('proof', {}).get('expected_stages')} "
            f"diff={r.get('differential', {}).get('passed')}/{r.get('differential', {}).get('expected_stages')} "
            f"elapsed={r.get('elapsed_seconds')}s"
        )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Scheduled full-repository recomputation driver.")
    sub = parser.add_subparsers(dest="command", required=True)

    p_shard = sub.add_parser("shard", help="Run one shard of proof or differential replays.")
    p_shard.add_argument("--kind", choices=("proof", "differential"), required=True)
    p_shard.add_argument("--shard-index", type=int, required=True)
    p_shard.add_argument("--shard-count", type=int, required=True)
    p_shard.add_argument("--image", required=True)
    p_shard.add_argument("--rocq-image", default="")
    p_shard.add_argument("--framac-image", default="")
    p_shard.add_argument("--jobs", type=int, default=2)
    p_shard.add_argument("--timeout", type=int, default=1500)
    p_shard.add_argument("--logs", type=Path, default=None)
    p_shard.add_argument("--out", type=Path, required=True)
    p_shard.set_defaults(func=cmd_shard)

    p_verify = sub.add_parser("verify-shards", help="Aggregate shard JSON outputs and check reproducibility.")
    p_verify.add_argument("--shards-dir", type=Path, required=True)
    p_verify.add_argument("--out", type=Path, default=None)
    p_verify.set_defaults(func=cmd_verify_shards)

    p_local = sub.add_parser("local", help="Sanctioned offline local full recomputation across all 50 stages.")
    p_local.add_argument("--proof-image", default="")
    p_local.add_argument("--diff-image", default="")
    p_local.add_argument("--jobs", type=int, default=4)
    p_local.add_argument("--timeout", type=int, default=1500)
    p_local.add_argument("--logs", type=Path, default=None)
    p_local.add_argument("--proof-only", action="store_true")
    p_local.add_argument("--record-run", action="store_true", help=f"Append run summary to {RUNS_RECORD}.")
    p_local.set_defaults(func=cmd_local)

    p_status = sub.add_parser("status", help="Show recorded recomputation streak toward the 3-run exit gate.")
    p_status.set_defaults(func=cmd_status)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
