#!/usr/bin/env python3
"""Offline composition, hygiene, and reporting helper for
dropin-integration/wp_rte_ks_v12_patch/ (Layer 17: WP, RTE, and KernelSpec
Class B -> Class A1 promotions across 23 pairwise-disjoint fork files).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

SUBPATCHES: tuple[str, ...] = (
    "kernelspec_v12",
    "rte_v12",
    "wp_backend_vc_v12",
    "wp_region_alias_v12",
    "wp_gap_v12",
)

SUBPATCH_ALLOWLIST: dict[str, tuple[str, ...]] = {
    "kernelspec_v12": (
        "plugins/reduc/src/value2acsl.ml",
        "plugins/report/src/classify.ml",
        "src/kernel/internals/typing/ghost_cfg.ml",
        "src/kernel/services/ast_data/property_status.ml",
        "src/kernel/services/ast_data/statuses_by_call.ml",
    ),
    "rte_v12": (
        "plugins/rte/src/rte.ml",
        "plugins/rte/src/visit.ml",
        "src/kernel/services/ast_data/alarms.ml",
    ),
    "wp_backend_vc_v12": (
        "plugins/wp/src/Cfloat.ml",
        "plugins/wp/src/ExportWhy3.ml",
        "plugins/wp/src/LogicUsage.ml",
        "plugins/wp/src/ProverScript.ml",
        "plugins/wp/src/TacCompute.ml",
        "plugins/wp/src/TacHavoc.ml",
        "plugins/wp/src/TacSplit.ml",
        "plugins/wp/src/cfgCalculus.ml",
        "plugins/wp/src/cfgInfos.ml",
    ),
    "wp_region_alias_v12": (
        "plugins/alias/src/abstract_state.ml",
        "plugins/region/src/memory.ml",
        "plugins/region/src/ranges.ml",
        "plugins/wp/src/MemVal.ml",
    ),
    "wp_gap_v12": (
        "plugins/wp/src/LogicSemantics.ml",
        "plugins/wp/src/TacBitrange.ml",
    ),
}

ALLOWED_TARGET_FILES: frozenset[str] = frozenset(
    path for paths in SUBPATCH_ALLOWLIST.values() for path in paths
)

STAGE_EXTRACTED_CORES: tuple[tuple[str, str], ...] = (
    ("KernelSpec_core_rocq", "kernel-spec-verified/rocq/extracted/kernel_spec_core_rocq"),
    ("Rte_core_rocq", "rte-verified/rocq/extracted/rte_core_rocq"),
    ("Wp_backend_core_rocq", "wp-backend-verified/rocq/extracted/wp_backend_core_rocq"),
    ("Wp_vc_core_rocq", "wp-vc-verified/rocq/extracted/wp_vc_core_rocq"),
    ("Wp_region_why3_core_rocq", "wp-region-why3-verified/rocq/extracted/wp_region_why3_core_rocq"),
    ("Wp_gap_core_rocq", "wp-gap-verified/rocq/extracted/wp_gap_core_rocq"),
)

BANNED_ADDED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "ignored_core_call",
        re.compile(r"let\s+_\s*=\s*(?:KS|RT|WB|WV|WR|W)\.[a-zA-Z0-9_]+"),
    ),
    (
        "ignore_core_call",
        re.compile(r"ignore\s*\(\s*(?:KS|RT|WB|WV|WR|W)\.[a-zA-Z0-9_]+"),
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


def parse_patch_targets(patch_path: pathlib.Path) -> list[str]:
    """Return sorted unique b/... paths modified by a unified diff patch."""
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return sorted(targets)


def check_composition(repo_root: pathlib.Path) -> dict[str, Any]:
    """Audit Layer 17 sub-patch disjointness, allowlist, zero vendored files,
    zero banned constructs on added lines, and hygiene of the 6 extracted cores."""
    layer_dir = repo_root / "dropin-integration" / "wp_rte_ks_v12_patch"
    patches_dir = layer_dir / "patches"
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
        p = patches_dir / f"{sub}.patch"
        if not p.is_file():
            errors.append(f"missing patch: {p}")
            continue
        raw = p.read_bytes()
        if b"\r\n" in raw:
            errors.append(f"CRLF line endings in {p.name}")
        targets = parse_patch_targets(p)
        subpatch_summary[sub] = targets
        expected = sorted(SUBPATCH_ALLOWLIST[sub])
        if targets != expected:
            errors.append(f"{p.name} targets {targets} != expected {expected}")
        for t in targets:
            if t in seen_files:
                errors.append(f"overlapping target {t} between {seen_files[t]} and {sub}")
            seen_files[t] = sub
        for lineno, line in enumerate(raw.decode("utf-8").splitlines(), 1):
            if not line.startswith("+") or line.startswith("+++"):
                continue
            body = line[1:]
            for rule, pat in BANNED_ADDED_PATTERNS:
                if pat.search(body):
                    banned_hits.append(f"{p.name}:{lineno}:{rule}: {body.strip()}")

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
        "layer": 17,
        "name": "wp_rte_ks_v12_patch",
        "passed": len(errors) == 0,
        "subpatch_count": len(SUBPATCHES),
        "target_file_count": len(seen_files),
        "subpatches": subpatch_summary,
        "vendored_files": vendored,
        "banned_added_hits": banned_hits,
        "core_hygiene": core_hygiene,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Layer 17 (wp_rte_ks_v12_patch) audit helper")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p_comp = sub.add_parser("check-composition", help="Audit Layer 17 composition and hygiene")
    p_comp.add_argument("--repo", type=pathlib.Path, required=True)
    args = parser.parse_args(argv)

    if args.cmd == "check-composition":
        res = check_composition(args.repo.resolve())
        print(json.dumps(res, indent=2))
        return 0 if res["passed"] else 1
    return 2


if __name__ == "__main__":
    sys.exit(main())
