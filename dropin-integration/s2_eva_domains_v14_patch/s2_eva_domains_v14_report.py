#!/usr/bin/env python3
"""Offline composition, hygiene, and reporting helper for
dropin-integration/s2_eva_domains_v14_patch/ (Layer 19: S2 Eva domains
Class B -> Class A1/A2 promotions across 2 pairwise-disjoint fork sub-patches
covering 3 fork files, 1 additive verified_taint adapter overlay, and 8
refactored Eva domain adapters).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

SUBPATCHES: tuple[str, ...] = (
    "offsm_inout_v14",
    "taint_hooks_v14",
)

SUBPATCH_ALLOWLIST: dict[str, tuple[str, ...]] = {
    "offsm_inout_v14": (
        "plugins/eva/src/domains/inout_domain.ml",
        "plugins/eva/src/values/offsm_value.ml",
    ),
    "taint_hooks_v14": (
        "plugins/eva/src/utils/engine_taint_hooks.ml",
    ),
}

ADAPTER_OVERLAY_PATCH: str = "verified_taint_overlay_v14"
ADAPTER_OVERLAY_TARGETS: tuple[str, ...] = ("verified_taint.ml",)

ALLOWED_TARGET_FILES: frozenset[str] = frozenset(
    path for paths in SUBPATCH_ALLOWLIST.values() for path in paths
)

S2_STAGES: tuple[str, ...] = (
    "octagons-verified",
    "bitwise-offsm-verified",
    "inout-sign-verified",
    "gauges-verified",
    "gauges-term-verified",
    "equality-verified",
    "symbolic-locs-verified",
    "taint-verified",
    "multidim-glue-verified",
)

EVA_ADAPTER_FILES: tuple[str, ...] = (
    "dropin-integration/eva_plugins/verified_octagon/verified_octagon.ml",
    "dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml",
    "dropin-integration/eva_plugins/verified_gauges/verified_gauges.ml",
    "dropin-integration/eva_plugins/verified_termination/verified_termination.ml",
    "dropin-integration/eva_plugins/verified_equality/verified_equality.ml",
    "dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml",
    "dropin-integration/eva_plugins/verified_taint/verified_taint.ml",
    "dropin-integration/eva_plugins/verified_multidim/verified_multidim.ml",
)

STAGE_EXTRACTED_CORES: tuple[tuple[str, str], ...] = (
    ("Octagons_core_rocq", "octagons-verified/rocq/extracted/octagons_core_rocq"),
    ("Bitwise_offsm_rocq", "bitwise-offsm-verified/rocq/extracted/bitwise_offsm_rocq"),
    ("Inout_sign_core_rocq", "inout-sign-verified/rocq/extracted/inout_sign_core_rocq"),
    ("Gauges_core_rocq", "gauges-verified/rocq/extracted/gauges_core_rocq"),
    ("Gauges_term_core_rocq", "gauges-term-verified/rocq/extracted/gauges_term_core_rocq"),
    ("Equality_core_rocq", "equality-verified/rocq/extracted/equality_core_rocq"),
    ("Symbolic_locs_core_rocq", "symbolic-locs-verified/rocq/extracted/symbolic_locs_core_rocq"),
    ("Taint_core_rocq", "taint-verified/rocq/extracted/taint_core_rocq"),
    ("Multidim_glue_rocq", "multidim-glue-verified/rocq/extracted/multidim_glue_rocq"),
)

BANNED_ADDED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "ignored_core_call",
        re.compile(r"let\s+_\s*=\s*(?:Bw|C|Core|IS|T)\.[a-zA-Z0-9_]+"),
    ),
    (
        "ignore_core_call",
        re.compile(r"ignore\s*\(\s*(?:Bw|C|Core|IS|T)\.[a-zA-Z0-9_]+"),
    ),
    ("obj_magic", re.compile(r"\bObj\.magic\b")),
    ("assert_false", re.compile(r"\bassert\s+false\b")),
    ("dummy_identifier", re.compile(r"\b[a-zA-Z0-9_]*dummy[a-zA-Z0-9_]*\b", re.IGNORECASE)),
)

ADAPTER_BANNED: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Obj.magic", re.compile(r"\bObj\.magic\b")),
    ("assert false", re.compile(r"\bassert\s+false\b")),
    ("dummy_identifier", re.compile(r"\b[a-zA-Z0-9_]*dummy[a-zA-Z0-9_]*\b", re.IGNORECASE)),
)

EXTRACTED_BANNED: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Obj.magic", re.compile(r"\bObj\.magic\b")),
    ("assert false", re.compile(r"\bassert\s+false\b")),
    ("physical_eq", re.compile(r"[^=!<>]==[^=]")),
    ("mutable_ref", re.compile(r"\bref\b")),
)


def parse_patch_targets(patch_path: pathlib.Path) -> list[str]:
    """Return sorted unique b/... paths modified by a unified diff patch."""
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return sorted(targets)


def _check_patch_file(
    patch_path: pathlib.Path,
    expected_targets: tuple[str, ...],
) -> tuple[list[str], list[str], list[str]]:
    """Audit a single unified diff patch. Returns (targets, banned_hits, errors)."""
    errors: list[str] = []
    banned_hits: list[str] = []
    if not patch_path.is_file():
        return [], [], [f"missing patch: {patch_path}"]
    raw = patch_path.read_bytes()
    if b"\r\n" in raw:
        errors.append(f"CRLF line endings in {patch_path.name}")
    targets = parse_patch_targets(patch_path)
    expected = sorted(expected_targets)
    if targets != expected:
        errors.append(f"{patch_path.name} targets {targets} != expected {expected}")
    for lineno, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        if not line.startswith("+") or line.startswith("+++"):
            continue
        body = line[1:]
        for rule, pat in BANNED_ADDED_PATTERNS:
            if pat.search(body):
                banned_hits.append(f"{patch_path.name}:{lineno}:{rule}: {body.strip()}")
    return targets, banned_hits, errors


def check_subpatch(layer_dir: pathlib.Path, sub: str) -> tuple[list[str], list[str], list[str]]:
    """Audit a single Layer 19 upstream sub-patch. Returns (targets, banned_hits, errors)."""
    p = layer_dir / "patches" / f"{sub}.patch"
    return _check_patch_file(p, SUBPATCH_ALLOWLIST[sub])


def check_overlay(layer_dir: pathlib.Path) -> tuple[list[str], list[str], list[str]]:
    """Audit the additive verified_taint_overlay_v14.patch adapter overlay."""
    p = layer_dir / "patches" / f"{ADAPTER_OVERLAY_PATCH}.patch"
    return _check_patch_file(p, ADAPTER_OVERLAY_TARGETS)


def check_composition(repo_root: pathlib.Path) -> dict[str, Any]:
    """Audit Layer 19 sub-patch disjointness, allowlist, additive adapter overlay,
    zero vendored files, zero banned constructs on added lines, adapter hygiene,
    and hygiene of the 9 extracted cores."""
    layer_dir = repo_root / "dropin-integration" / "s2_eva_domains_v14_patch"
    errors: list[str] = []

    vendored = [
        str(p.relative_to(layer_dir))
        for p in layer_dir.rglob("*")
        if p.is_file()
        and (
            p.name.endswith("_core_rocq.ml")
            or p.name.endswith("_core_rocq.mli")
            or p.name.endswith("_rocq.ml")
            or p.name.endswith("_rocq.mli")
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

    overlay_targets, overlay_banned, overlay_errors = check_overlay(layer_dir)
    errors.extend(overlay_errors)
    banned_hits.extend(overlay_banned)

    if banned_hits:
        errors.append(f"banned patterns in added patch lines: {banned_hits}")

    adapter_hygiene: dict[str, dict[str, int]] = {}
    for rel_adapter in EVA_ADAPTER_FILES:
        apath = repo_root / rel_adapter
        counts: dict[str, int] = {}
        if not apath.is_file():
            errors.append(f"missing Eva adapter file: {apath}")
            adapter_hygiene[rel_adapter] = counts
            continue
        raw = apath.read_bytes()
        if b"\r\n" in raw:
            errors.append(f"CRLF line endings in {rel_adapter}")
        text = raw.decode("utf-8")
        for label, pat in ADAPTER_BANNED:
            hits = len(pat.findall(text))
            counts[label] = hits
            if hits > 0:
                errors.append(f"adapter hygiene violation ({label}={hits}) in {rel_adapter}")
        adapter_hygiene[rel_adapter] = counts

    core_hygiene: dict[str, dict[str, int]] = {}
    for core_name, rel_stem in STAGE_EXTRACTED_CORES:
        counts = {}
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
        "layer": 19,
        "name": "s2_eva_domains_v14_patch",
        "passed": len(errors) == 0,
        "subpatch_count": len(SUBPATCHES),
        "target_file_count": len(seen_files),
        "overlay_patch": ADAPTER_OVERLAY_PATCH,
        "overlay_targets": overlay_targets,
        "overlay_passed": len(overlay_errors) == 0 and len(overlay_banned) == 0,
        "adapter_count": len(EVA_ADAPTER_FILES),
        "stages": list(S2_STAGES),
        "subpatches": subpatch_summary,
        "vendored_files": vendored,
        "banned_added_hits": banned_hits,
        "adapter_hygiene": adapter_hygiene,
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
    """Assemble the structured s2_eva_domains_v14_report.json payload."""
    comp = check_composition(repo_root)
    gates: list[bool] = [comp["passed"]]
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
        "layer": 19,
        "name": "s2_eva_domains_v14_patch",
        "status": status,
        "stages": list(S2_STAGES),
        "subpatches": {sub: sorted(SUBPATCH_ALLOWLIST[sub]) for sub in SUBPATCHES},
        "adapter_overlay": {
            "name": ADAPTER_OVERLAY_PATCH,
            "targets": list(ADAPTER_OVERLAY_TARGETS),
        },
        "eva_adapters": list(EVA_ADAPTER_FILES),
        "target_file_count": len(ALLOWED_TARGET_FILES),
        "composition": comp,
        "saveload_check": saveload_check,
        "benchmark_metadata": benchmark_metadata,
        "fork_assessment": fork_assessment,
        "liveness_results": liveness_results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Layer 19 (s2_eva_domains_v14_patch) audit and report helper")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_comp = sub.add_parser("check-composition", help="Audit Layer 19 composition and hygiene")
    p_comp.add_argument("--repo", type=pathlib.Path, required=True)

    p_rep = sub.add_parser("write-report", help="Generate s2_eva_domains_v14_report.json")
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
