"""Class A liveness ratchet (`A1` + `A2` count and zero `A1`/`A2` -> `B`/`C`/`D` regressions).

    python tools/ledger/ratchet.py --check
    python tools/ledger/ratchet.py --check --base-ref origin/main
    python tools/ledger/ratchet.py --update-baseline

Enforces the Phase 6 ratchet of `docs/ALIGNMENT_PLAN.md`:
  1. Total Class A (`A1` + `A2`) operation count must not drop below the baseline
     without an explicit reviewed waiver in `ledger/ratchet_waivers.toml`.
  2. No individual operation that is `A1` or `A2` in the baseline may regress to
     `B`, `C`, `D`, or `unmeasured` without a matching reviewed waiver.
  3. Raw total extraction roots (and Class `B`/`C`/`D`/`unmeasured` counts) are
     never ratcheted, so intentional pruning of unwired/helper exports is allowed.

When `--base-ref` is given and that git ref holds committed stage ledgers, the
current tree is checked against both `ledger/ratchet_baseline.json` and the
Class A set computed from `<base-ref>` (preventing unwaived lowering of the
committed baseline file itself).
"""

from __future__ import annotations

import argparse
import datetime
import json
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any

import ledgerlib

BASELINE = "ledger/ratchet_baseline.json"
WAIVERS = "ledger/ratchet_waivers.toml"
CLASS_A = ("A1", "A2")
REGRESSION_TARGETS = ("B", "C", "D", "unmeasured")
NOTE = (
    "Committed Class A (A1 + A2) ratchet watermark written by tools/ledger/ratchet.py --update-baseline. "
    "Raw total extraction roots are intentionally excluded."
)


def extract_liveness_snapshot(root: Path) -> dict[str, Any]:
    """Read current Class A operations and class counts from the committed stage ledgers."""
    summary_path = root / "ledger" / "summary.json"
    summary = json.loads(ledgerlib.read_text(summary_path))
    live = summary.get("liveness") or {}
    if not live.get("measured"):
        raise SystemExit(
            f"ratchet: liveness is not measured in {summary_path.relative_to(root).as_posix()}: "
            f"{live.get('why_not', 'unknown reason')}"
        )
    registry = tomllib.loads(ledgerlib.read_text(root / "ledger" / "stages.toml"))["stage"]
    class_a_ops: dict[str, dict[str, str]] = {}
    counts: dict[str, int] = {"A1": 0, "A2": 0, "B": 0, "C": 0, "D": 0, "unmeasured": 0}
    all_ops: dict[str, dict[str, str]] = {}
    for stage in registry:
        stage_dir = stage["dir"]
        stage_data = json.loads(ledgerlib.read_text(root / "ledger" / "stages" / f"{stage_dir}.json"))
        stage_live = stage_data["operations"]["liveness"]
        ops = stage_live.get("operations", {})
        stage_a: dict[str, str] = {}
        stage_all: dict[str, str] = {}
        for op_name, info in sorted(ops.items()):
            cls = info["class"]
            counts[cls] = counts.get(cls, 0) + 1
            stage_all[op_name] = cls
            if cls in CLASS_A:
                stage_a[op_name] = cls
        all_ops[stage_dir] = stage_all
        if stage_a:
            class_a_ops[stage_dir] = stage_a
    return {
        "note": NOTE,
        "taken_on": live.get("taken_on", {}).get("coverage") or datetime.date.today().isoformat(),
        "manifest_digest": live.get("manifest_digest", ""),
        "class_a_total": counts["A1"] + counts["A2"],
        "counts": counts,
        "class_a_operations": class_a_ops,
        "all_operations": all_ops,
    }


def load_baseline(root: Path) -> dict[str, Any]:
    path = root / BASELINE
    if not path.is_file():
        raise SystemExit(
            f"ratchet: missing baseline file {BASELINE}; run `python tools/ledger/ratchet.py --update-baseline`"
        )
    data: dict[str, Any] = json.loads(ledgerlib.read_text(path))
    for key in ("class_a_total", "counts", "class_a_operations"):
        if key not in data:
            raise SystemExit(f"ratchet: {BASELINE} is missing required field `{key}`")
    return data


def load_baseline_from_git_ref(root: Path, ref: str) -> dict[str, Any] | None:
    """Load `ledger/ratchet_baseline.json` (or synthesize it from `ledger/stages/*.json`) at `ref`."""
    check_ref = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}"],
        capture_output=True,
        text=True,
    )
    if check_ref.returncode != 0:
        return None
    show_base = subprocess.run(
        ["git", "-C", str(root), "show", f"{ref}:{BASELINE}"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if show_base.returncode == 0 and show_base.stdout.strip():
        data: dict[str, Any] = json.loads(show_base.stdout)
        return data
    # Fallback for refs predating ratchet_baseline.json: reconstruct from committed stage ledgers at `ref`.
    ls = subprocess.run(
        ["git", "-C", str(root), "ls-tree", "-r", "--name-only", ref, "ledger/stages"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if ls.returncode != 0:
        return None
    stage_files = sorted(line.strip() for line in ls.stdout.splitlines() if line.strip().endswith(".json"))
    if not stage_files:
        return None
    class_a_ops: dict[str, dict[str, str]] = {}
    counts: dict[str, int] = {"A1": 0, "A2": 0, "B": 0, "C": 0, "D": 0, "unmeasured": 0}
    for rel in stage_files:
        shown = subprocess.run(
            ["git", "-C", str(root), "show", f"{ref}:{rel}"],
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        if shown.returncode != 0:
            continue
        stage_data = json.loads(shown.stdout)
        stage_dir = stage_data.get("dir") or Path(rel).stem
        ops = stage_data.get("operations", {}).get("liveness", {}).get("operations", {})
        stage_a: dict[str, str] = {}
        for op_name, info in sorted(ops.items()):
            cls = info["class"]
            counts[cls] = counts.get(cls, 0) + 1
            if cls in CLASS_A:
                stage_a[op_name] = cls
        if stage_a:
            class_a_ops[stage_dir] = stage_a
    return {
        "note": f"Reconstructed from {ref}:ledger/stages/*.json",
        "class_a_total": counts["A1"] + counts["A2"],
        "counts": counts,
        "class_a_operations": class_a_ops,
    }


def load_waivers(root: Path) -> dict[str, list[dict[str, Any]]]:
    """Load and validate reviewed waivers from `ledger/ratchet_waivers.toml`."""
    path = root / WAIVERS
    if not path.is_file():
        return {"operation_waivers": [], "count_waivers": []}
    raw = tomllib.loads(ledgerlib.read_text(path))
    op_waivers = list(raw.get("operation_waivers", []))
    count_waivers = list(raw.get("count_waivers", []))
    required_op = ("stage", "operation", "from_class", "to_class", "reason", "approved_by", "date")
    for idx, entry in enumerate(op_waivers):
        for field in required_op:
            if not str(entry.get(field, "")).strip():
                raise SystemExit(f"ratchet: {WAIVERS} operation_waivers[{idx}] missing non-empty `{field}`")
        if entry["from_class"] not in CLASS_A:
            raise SystemExit(f"ratchet: {WAIVERS} operation_waivers[{idx}] invalid from_class `{entry['from_class']}`")
        if entry["to_class"] not in (*REGRESSION_TARGETS, "removed"):
            raise SystemExit(f"ratchet: {WAIVERS} operation_waivers[{idx}] invalid to_class `{entry['to_class']}`")
    required_count = ("id", "max_drop", "reason", "approved_by", "date")
    for idx, entry in enumerate(count_waivers):
        for field in required_count:
            if field == "max_drop":
                val = entry.get("max_drop")
                if not isinstance(val, int) or isinstance(val, bool) or val <= 0:
                    raise SystemExit(f"ratchet: {WAIVERS} count_waivers[{idx}] `max_drop` must be a positive integer")
            elif not str(entry.get(field, "")).strip():
                raise SystemExit(f"ratchet: {WAIVERS} count_waivers[{idx}] missing non-empty `{field}`")
    return {"operation_waivers": op_waivers, "count_waivers": count_waivers}


def evaluate(
    baseline: dict[str, Any],
    current: dict[str, Any],
    waivers: dict[str, list[dict[str, Any]]],
) -> dict[str, Any]:
    """Compare `current` against `baseline` under `waivers` and return a structured verdict."""
    base_ops: dict[str, dict[str, str]] = baseline.get("class_a_operations", {})
    curr_all: dict[str, dict[str, str]] = current.get("all_operations", {})
    curr_a_ops: dict[str, dict[str, str]] = current.get("class_a_operations", {})

    op_waiver_map: dict[tuple[str, str], dict[str, Any]] = {
        (w["stage"], w["operation"]): w for w in waivers.get("operation_waivers", [])
    }

    regressions: list[dict[str, Any]] = []
    waived_regressions: list[dict[str, Any]] = []
    removed_class_a: list[dict[str, Any]] = []
    waived_removals: list[dict[str, Any]] = []
    used_op_waivers: set[tuple[str, str]] = set()

    for stage_dir, ops in sorted(base_ops.items()):
        for op_name, prev_cls in sorted(ops.items()):
            curr_cls = curr_all.get(stage_dir, {}).get(op_name)
            if curr_cls in CLASS_A:
                continue
            key = (stage_dir, op_name)
            waiver = op_waiver_map.get(key)
            if curr_cls is None:
                # Operation was removed/pruned from the stage's Extract.v.
                rec = {"stage": stage_dir, "operation": op_name, "from_class": prev_cls, "to_class": "removed"}
                if waiver and waiver["from_class"] == prev_cls and waiver["to_class"] == "removed":
                    waived_removals.append({**rec, "waiver": waiver})
                    used_op_waivers.add(key)
                else:
                    removed_class_a.append(rec)
            else:
                # Operation stayed in the stage and regressed from A1/A2 to B/C/D/unmeasured.
                rec = {"stage": stage_dir, "operation": op_name, "from_class": prev_cls, "to_class": curr_cls}
                if waiver and waiver["from_class"] == prev_cls and waiver["to_class"] == curr_cls:
                    waived_regressions.append({**rec, "waiver": waiver})
                    used_op_waivers.add(key)
                else:
                    regressions.append(rec)

    promotions: list[dict[str, Any]] = []
    for stage_dir, ops in sorted(curr_a_ops.items()):
        for op_name, curr_cls in sorted(ops.items()):
            if op_name not in base_ops.get(stage_dir, {}):
                promotions.append({"stage": stage_dir, "operation": op_name, "to_class": curr_cls})

    base_total = int(baseline["class_a_total"])
    curr_total = int(current["class_a_total"])
    drop = max(0, base_total - curr_total)

    # Waivers covering a Class A total drop: explicit count_waivers plus waived regressions/removals.
    waived_by_ops = len(waived_regressions) + len(waived_removals)
    count_waivers = list(waivers.get("count_waivers", []))
    waived_by_count = sum(int(w["max_drop"]) for w in count_waivers)
    max_allowed_drop = waived_by_ops + waived_by_count
    unwaived_drop = max(0, drop - max_allowed_drop)

    active_count_waivers = count_waivers if drop > waived_by_ops else []
    unused_op_waivers = [
        w for w in waivers.get("operation_waivers", []) if (w["stage"], w["operation"]) not in used_op_waivers
    ]

    passed = (len(regressions) == 0) and (unwaived_drop == 0)
    return {
        "passed": passed,
        "baseline_class_a": base_total,
        "current_class_a": curr_total,
        "baseline_counts": baseline.get("counts", {}),
        "current_counts": current.get("counts", {}),
        "class_a_delta": curr_total - base_total,
        "class_a_drop": drop,
        "max_allowed_drop": max_allowed_drop,
        "unwaived_drop": unwaived_drop,
        "regressions": regressions,
        "waived_regressions": waived_regressions,
        "removed_class_a": removed_class_a,
        "waived_removals": waived_removals,
        "promotions": promotions,
        "active_count_waivers": active_count_waivers,
        "unused_operation_waivers": unused_op_waivers,
    }


def render_summary(root: Path) -> dict[str, Any]:
    """Compute the current ratchet status and active waivers for `render_docs.py`."""
    if not (root / BASELINE).is_file():
        return {"configured": False}
    baseline = load_baseline(root)
    current = extract_liveness_snapshot(root)
    waivers = load_waivers(root)
    verdict = evaluate(baseline, current, waivers)
    return {
        "configured": True,
        "baseline_path": BASELINE,
        "waivers_path": WAIVERS,
        "baseline_taken_on": baseline.get("taken_on", ""),
        "baseline_class_a": verdict["baseline_class_a"],
        "current_class_a": verdict["current_class_a"],
        "class_a_delta": verdict["class_a_delta"],
        "passed": verdict["passed"],
        "active_operation_waivers": [w["waiver"] for w in verdict["waived_regressions"] + verdict["waived_removals"]],
        "active_count_waivers": verdict["active_count_waivers"],
        "total_waivers_defined": len(waivers["operation_waivers"]) + len(waivers["count_waivers"]),
    }


def write_baseline(root: Path, snapshot: dict[str, Any]) -> None:
    payload = {
        "note": snapshot["note"],
        "taken_on": snapshot["taken_on"],
        "manifest_digest": snapshot["manifest_digest"],
        "class_a_total": snapshot["class_a_total"],
        "counts": snapshot["counts"],
        "class_a_operations": snapshot["class_a_operations"],
    }
    ledgerlib.write_text(root / BASELINE, ledgerlib.dump_json(payload))


def _print_verdict(label: str, verdict: dict[str, Any]) -> None:
    b = verdict["baseline_counts"]
    c = verdict["current_counts"]
    print(
        f"ratchet ({label}): Class A {verdict['current_class_a']} "
        f"(A1={c.get('A1', 0)}, A2={c.get('A2', 0)}) vs baseline {verdict['baseline_class_a']} "
        f"(A1={b.get('A1', 0)}, A2={b.get('A2', 0)}), delta {verdict['class_a_delta']:+d}; "
        f"regressions={len(verdict['regressions'])}, waived={len(verdict['waived_regressions']) + len(verdict['waived_removals'])}, "
        f"promotions={len(verdict['promotions'])}"
    )
    for reg in verdict["regressions"]:
        print(f"  REGRESSION (unwaived): {reg['stage']}::{reg['operation']} {reg['from_class']} -> {reg['to_class']}")
    if verdict["unwaived_drop"] > 0:
        print(
            f"  COUNT DROP (unwaived): Class A dropped by {verdict['class_a_drop']} "
            f"(allowed by waivers: {verdict['max_allowed_drop']}, unwaived: {verdict['unwaived_drop']})"
        )
        for rem in verdict["removed_class_a"]:
            print(f"    removed Class A op: {rem['stage']}::{rem['operation']} ({rem['from_class']})")
    for w in verdict["waived_regressions"] + verdict["waived_removals"]:
        print(
            f"  WAIVED: {w['stage']}::{w['operation']} {w['from_class']} -> {w['to_class']} "
            f"(approved_by={w['waiver']['approved_by']}, date={w['waiver']['date']})"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Enforce the Class A (A1 + A2) liveness ratchet.")
    parser.add_argument("--check", action="store_true", help="Exit 1 on unwaived Class A drop or A->B/C/D regression.")
    parser.add_argument(
        "--base-ref",
        default="",
        help="Optional git ref (e.g. origin/main) to also check against, guarding against unwaived baseline lowering.",
    )
    parser.add_argument(
        "--update-baseline",
        action="store_true",
        help=f"Write current Class A watermark to {BASELINE} (refuses to lower without waivers or --allow-drop).",
    )
    parser.add_argument("--allow-drop", action="store_true", help="Permit --update-baseline to lower the watermark.")
    parser.add_argument("--json", action="store_true", help="Print structured JSON verdict.")
    args = parser.parse_args(argv)

    root = ledgerlib.REPO_ROOT
    current = extract_liveness_snapshot(root)
    waivers = load_waivers(root)

    if args.update_baseline:
        if (root / BASELINE).is_file() and not args.allow_drop:
            old = load_baseline(root)
            verdict = evaluate(old, current, waivers)
            if not verdict["passed"]:
                _print_verdict("existing-baseline", verdict)
                print("refusing to lower ratchet baseline without waivers (pass --allow-drop to override)")
                return 1
        write_baseline(root, current)
        print(
            f"wrote {BASELINE}: Class A = {current['class_a_total']} "
            f"(A1={current['counts']['A1']}, A2={current['counts']['A2']})"
        )
        return 0

    baseline = load_baseline(root)
    verdicts: dict[str, dict[str, Any]] = {"committed-baseline": evaluate(baseline, current, waivers)}
    if args.base_ref:
        ref_baseline = load_baseline_from_git_ref(root, args.base_ref)
        if ref_baseline is not None:
            verdicts[f"git:{args.base_ref}"] = evaluate(ref_baseline, current, waivers)

    if args.json:
        print(json.dumps(verdicts, indent=1, sort_keys=True))
    else:
        for label, verdict in verdicts.items():
            _print_verdict(label, verdict)

    all_passed = all(v["passed"] for v in verdicts.values())
    if args.check and not all_passed:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
