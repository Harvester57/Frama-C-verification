#!/usr/bin/env python3
"""Offline composition, hygiene, and reporting helper for
dropin-integration/s1_abstract_interp_v13_patch/ (Layer 18: S1 abstract-interp
and companion builtins-float Class B -> Class A1 promotions across 13
pairwise-disjoint fork files).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

SUBPATCHES: tuple[str, ...] = (
    "fval_v13",
    "ival_cvalue_v13",
    "offsetmap_v13",
    "model_lmap_v13",
    "hptmap_v13",
)

SUBPATCH_ALLOWLIST: dict[str, tuple[str, ...]] = {
    "fval_v13": (
        "plugins/eva/src/domains/cvalue/builtins_watchpoint.ml",
        "src/kernel/services/abstract_interp/float_interval.ml",
        "src/kernel/services/abstract_interp/fval.ml",
    ),
    "ival_cvalue_v13": (
        "plugins/eva/src/values/cvalue_backward.ml",
        "plugins/eva/src/values/cvalue_forward.ml",
        "src/kernel/services/abstract_interp/cvalue.ml",
        "src/kernel/services/abstract_interp/int_interval.ml",
        "src/kernel/services/abstract_interp/int_val.ml",
        "src/kernel/services/abstract_interp/ival.ml",
    ),
    "offsetmap_v13": (
        "src/kernel/services/abstract_interp/offsetmap.ml",
    ),
    "model_lmap_v13": (
        "src/kernel/services/abstract_interp/lmap.ml",
        "src/kernel/services/abstract_interp/lmap_bitwise.ml",
    ),
    "hptmap_v13": (
        "src/lib/utils/hptmap.ml",
    ),
}

ALLOWED_TARGET_FILES: frozenset[str] = frozenset(
    path for paths in SUBPATCH_ALLOWLIST.values() for path in paths
)

S1_STAGES: tuple[str, ...] = (
    "fval-verified",
    "ival-verified",
    "cvalue-verified",
    "offsetmap-verified",
    "model-verified",
    "hptmap-verified",
)

COMPANION_STAGES: tuple[str, ...] = (
    "builtins-float-verified",
)

STAGE_EXTRACTED_CORES: tuple[tuple[str, str], ...] = (
    ("Fval_core_rocq", "fval-verified/rocq/extracted/fval_core_rocq"),
    ("Builtins_float_core_rocq", "builtins-float-verified/rocq/extracted/builtins_float_core_rocq"),
    ("Ival_core_rocq", "ival-verified/rocq/extracted/ival_core_rocq"),
    ("Cvalue_core_rocq", "cvalue-verified/rocq/extracted/cvalue_core_rocq"),
    ("Offsetmap_core_rocq", "offsetmap-verified/rocq/extracted/offsetmap_core_rocq"),
    ("Model_core_rocq", "model-verified/rocq/extracted/model_core_rocq"),
    ("Hptmap_core_rocq", "hptmap-verified/rocq/extracted/hptmap_core_rocq"),
)

BANNED_ADDED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "ignored_core_call",
        re.compile(r"let\s+_\s*=\s*(?:B|BF|C|CV|H|MC|MC_core|OM_core|OM_vou|V|Verified)\.[a-zA-Z0-9_]+"),
    ),
    (
        "ignore_core_call",
        re.compile(r"ignore\s*\(\s*(?:B|BF|C|CV|H|MC|MC_core|OM_core|OM_vou|V|Verified)\.[a-zA-Z0-9_]+"),
    ),
    ("obj_magic", re.compile(r"\bObj\.magic\b")),
    ("dummy_identifier", re.compile(r"\b[a-zA-Z0-9_]*dummy[a-zA-Z0-9_]*\b", re.IGNORECASE)),
)

EXTRACTED_BANNED: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Obj.magic", re.compile(r"\bObj\.magic\b")),
    ("assert false", re.compile(r"\bassert\s+false\b")),
    ("physical_eq", re.compile(r"[^=!<>]==[^=]")),
    ("mutable_ref", re.compile(r"\bref\b")),
)

PHASE0_PERF_AND_PARITY: dict[str, Any] = {
    "shortcut_removal_perf_and_parity": {
        "image": "framac-dropin-src:local",
        "network": "none",
        "command": "dev/test.sh -f -j 8",
        "suites": [
            "plugins/eva/tests/value",
            "plugins/eva/tests/float",
            "plugins/eva/tests/builtins",
            "plugins/eva/tests/idct",
            "tests/misc",
        ],
        "baseline_runs_s": [30.322, 27.137],
        "baseline_best_s": 27.137,
        "patched_runs_s": [28.204, 27.132],
        "patched_best_s": 27.132,
        "wall_ratio": 0.9998,
        "threshold_ratio": 1.05,
        "known_baseline_diff_lines": 132,
        "new_diffs": 0,
        "removed_shortcuts": 9,
        "passed": True,
    }
}


def parse_patch_targets(patch_path: pathlib.Path) -> list[str]:
    """Return sorted unique b/... paths modified by a unified diff patch."""
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return sorted(targets)


def check_subpatch(layer_dir: pathlib.Path, sub: str) -> tuple[list[str], list[str], list[str]]:
    """Audit a single Layer 18 sub-patch. Returns (targets, banned_hits, errors)."""
    p = layer_dir / "patches" / f"{sub}.patch"
    errors: list[str] = []
    banned_hits: list[str] = []
    if not p.is_file():
        return [], [], [f"missing patch: {p}"]
    raw = p.read_bytes()
    if b"\r\n" in raw:
        errors.append(f"CRLF line endings in {p.name}")
    targets = parse_patch_targets(p)
    expected = sorted(SUBPATCH_ALLOWLIST[sub])
    if targets != expected:
        errors.append(f"{p.name} targets {targets} != expected {expected}")
    for lineno, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        if not line.startswith("+") or line.startswith("+++"):
            continue
        body = line[1:]
        for rule, pat in BANNED_ADDED_PATTERNS:
            if pat.search(body):
                banned_hits.append(f"{p.name}:{lineno}:{rule}: {body.strip()}")
    return targets, banned_hits, errors


def check_composition(repo_root: pathlib.Path) -> dict[str, Any]:
    """Audit Layer 18 sub-patch disjointness, allowlist, zero vendored files,
    zero banned constructs on added lines, and hygiene of the 7 extracted cores."""
    layer_dir = repo_root / "dropin-integration" / "s1_abstract_interp_v13_patch"
    errors: list[str] = []

    vendored = [
        str(p.relative_to(layer_dir))
        for p in layer_dir.rglob("*")
        if p.is_file()
        and (
            p.name.endswith("_core_rocq.ml")
            or p.name.endswith("_core_rocq.mli")
            or p.name == "dune"
            or p.name == "dune-project"
        )
    ]
    if vendored:
        errors.append(f"vendored extracted/dune files found: {vendored}")

    seen_files: dict[str, str] = {}
    subpatch_summary: dict[str, list[str]] = {}
    banned_hits: list[str] = []

    for sub in SUBPATCHES:
        targets, sub_banned, sub_errors = check_subpatch(layer_dir, sub)
        errors.extend(sub_errors)
        banned_hits.extend(sub_banned)
        if targets:
            subpatch_summary[sub] = targets
        for t in targets:
            if t in seen_files:
                errors.append(f"overlapping target {t} between {seen_files[t]} and {sub}")
            seen_files[t] = sub

    if banned_hits:
        errors.append(f"banned patterns in added patch lines: {banned_hits}")

    core_hygiene: dict[str, dict[str, int]] = {}
    for core_name, rel_stem in STAGE_EXTRACTED_CORES:
        counts: dict[str, int] = {}
        for ext in (".ml", ".mli"):
            cpath = repo_root / f"{rel_stem}{ext}"
            if not cpath.is_file():
                errors.append(f"missing extracted core file: {cpath}")
                continue
            raw = cpath.read_bytes()
            if b"\r\n" in raw:
                errors.append(f"CRLF line endings in {rel_stem}{ext}")
            text = raw.decode("utf-8")
            for label, pat in EXTRACTED_BANNED:
                hits = len(pat.findall(text))
                counts[label] = counts.get(label, 0) + hits
                if hits > 0:
                    errors.append(f"extracted core hygiene violation ({label}={hits}) in {rel_stem}{ext}")
        core_hygiene[core_name] = counts

    return {
        "layer": 18,
        "name": "s1_abstract_interp_v13_patch",
        "passed": len(errors) == 0,
        "subpatch_count": len(SUBPATCHES),
        "target_file_count": len(seen_files),
        "stages": list(S1_STAGES),
        "companion_stages": list(COMPANION_STAGES),
        "subpatches": subpatch_summary,
        "vendored_files": vendored,
        "banned_added_hits": banned_hits,
        "core_hygiene": core_hygiene,
        "errors": errors,
    }


def _load_optional_json(path: pathlib.Path | None) -> dict[str, Any] | None:
    if path is None:
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def build_report(
    repo_root: pathlib.Path,
    *,
    fork_assessment: dict[str, Any] | None = None,
    liveness_results: dict[str, Any] | None = None,
    saveload_check: dict[str, Any] | None = None,
    benchmark_metadata: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Assemble the structured s1_abstract_interp_v13_report.json payload."""
    comp = check_composition(repo_root)
    gates: list[bool] = [comp["passed"], PHASE0_PERF_AND_PARITY["shortcut_removal_perf_and_parity"]["passed"]]
    if fork_assessment is not None:
        gates.append(bool(fork_assessment.get("passed", False)))
    if saveload_check is not None:
        gates.append(bool(saveload_check.get("passed", False)))
    if liveness_results is not None:
        gates.append(
            bool(liveness_results.get("wiring_audit_fixtures_passed", False))
            and liveness_results.get("blocking_flags_on_promoted_ops") == 0
            and liveness_results.get("ratchet_regressions") == 0
        )

    if not all(gates):
        status = "FAIL"
    elif fork_assessment is None or liveness_results is None:
        status = "PENDING"
    else:
        status = "PASS"

    return {
        "layer": 18,
        "name": "s1_abstract_interp_v13_patch",
        "status": status,
        "stages": list(S1_STAGES),
        "companion_stages": list(COMPANION_STAGES),
        "subpatches": {sub: sorted(SUBPATCH_ALLOWLIST[sub]) for sub in SUBPATCHES},
        "target_file_count": len(ALLOWED_TARGET_FILES),
        "composition": comp,
        "phase0_perf_and_parity": PHASE0_PERF_AND_PARITY,
        "saveload_check": saveload_check,
        "benchmark_metadata": benchmark_metadata,
        "fork_assessment": fork_assessment,
        "liveness_results": liveness_results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Layer 18 (s1_abstract_interp_v13_patch) audit and report helper")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_comp = sub.add_parser("check-composition", help="Audit Layer 18 composition and hygiene")
    p_comp.add_argument("--repo", type=pathlib.Path, required=True)

    p_rep = sub.add_parser("write-report", help="Generate s1_abstract_interp_v13_report.json")
    p_rep.add_argument("--repo", type=pathlib.Path, required=True)
    p_rep.add_argument("--out", type=pathlib.Path, default=None)
    p_rep.add_argument("--fork-assessment-json", type=pathlib.Path, default=None)
    p_rep.add_argument("--liveness-json", type=pathlib.Path, default=None)
    p_rep.add_argument("--saveload-json", type=pathlib.Path, default=None)
    p_rep.add_argument("--benchmark-json", type=pathlib.Path, default=None)

    args = parser.parse_args(argv)

    if args.cmd == "check-composition":
        res = check_composition(args.repo.resolve())
        print(json.dumps(res, indent=2))
        return 0 if res["passed"] else 1

    if args.cmd == "write-report":
        repo_root = args.repo.resolve()
        report = build_report(
            repo_root,
            fork_assessment=_load_optional_json(args.fork_assessment_json),
            liveness_results=_load_optional_json(args.liveness_json),
            saveload_check=_load_optional_json(args.saveload_json),
            benchmark_metadata=_load_optional_json(args.benchmark_json),
        )
        encoded = json.dumps(report, indent=2) + "\n"
        if args.out is not None:
            args.out.write_bytes(encoded.encode("utf-8"))
        else:
            sys.stdout.write(encoded)
        return 0 if report["status"] != "FAIL" else 1

    return 2


if __name__ == "__main__":
    sys.exit(main())
