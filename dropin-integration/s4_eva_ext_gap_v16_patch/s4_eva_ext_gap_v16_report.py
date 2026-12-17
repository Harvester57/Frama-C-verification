#!/usr/bin/env python3
"""Offline composition, hygiene, and reporting helper for
dropin-integration/s4_eva_ext_gap_v16_patch/ (Layer 21: S4 Eva extension and
gap Class B -> Class A1/A2 promotions across 4 pairwise-disjoint fork
sub-patches covering 28 fork files and 12 verified stages).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

SUBPATCHES: tuple[str, ...] = (
    "eva_gap_engine_v16",
    "eva_gap_domains_v16",
    "eva_ext_logic_init_v16",
    "eva_ext_v7_v16",
)

SUBPATCH_ALLOWLIST: dict[str, tuple[str, ...]] = {
    "eva_gap_engine_v16": (
        "plugins/eva/src/engine/iterator.ml",
        "plugins/eva/src/engine/recursion.ml",
        "plugins/eva/src/engine/transfer_logic.ml",
        "plugins/eva/src/engine/transfer_stmt.ml",
        "plugins/eva/src/legacy/eval_terms.ml",
        "plugins/eva/src/partitioning/partitioning_parameters.ml",
        "plugins/eva/src/partitioning/trace_partitioning.ml",
        "plugins/eva/src/utils/widen_hints_ext.ml",
        "plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml",
        "src/kernel/services/abstract_interp/addresses.ml",
        "src/lib/arithmetic/rational.ml",
    ),
    "eva_gap_domains_v16": (
        "plugins/eva/src/domains/cvalue/builtins_malloc.ml",
        "plugins/eva/src/domains/cvalue/builtins_memory.ml",
        "plugins/eva/src/domains/cvalue/builtins_split.ml",
        "plugins/eva/src/domains/domain_mode.ml",
        "plugins/eva/src/domains/inout_domain.ml",
        "plugins/eva/src/domains/mthread/mt_domain.ml",
        "plugins/eva/src/domains/mthread/mt_register.ml",
        "plugins/eva/src/domains/traces_domain.ml",
        "plugins/eva/src/mthread/mt_analysis_hooks.ml",
    ),
    "eva_ext_logic_init_v16": (
        "plugins/eva/src/utils/eva_ext_builtins_init.ml",
        "plugins/eva/src/utils/eva_ext_logic_eval.ml",
    ),
    "eva_ext_v7_v16": (
        "plugins/eva/src/utils/eva_ext_mthread.ml",
        "plugins/eva/src/utils/eva_ext_numerors.ml",
        "plugins/eva/src/utils/eva_ext_traces.ml",
        "plugins/eva/src/utils/eva_v7_domain_product.ml",
        "plugins/eva/src/utils/eva_v7_eval_subdiv_memexec.ml",
        "plugins/eva/src/utils/eva_v7_glue_engine.ml",
    ),
}

ALLOWED_TARGET_FILES: frozenset[str] = frozenset(
    path for paths in SUBPATCH_ALLOWLIST.values() for path in paths
)

S4_STAGES: tuple[str, ...] = (
    "eva-gap-verified",
    "builtins-float-verified",
    "logic-eval-verified",
    "logic-eval-ext-verified",
    "init-scoping-verified",
    "builtins-mem-verified",
    "numerors-verified",
    "mthread-verified",
    "traces-verified",
    "eva-glue-verified",
    "domain-product-verified",
    "memexec-verified",
)

STAGE_EXTRACTED_CORES: tuple[tuple[str, str], ...] = (
    ("Eva_gap_core_rocq", "eva-gap-verified/rocq/extracted/eva_gap_core_rocq"),
    ("Builtins_float_core_rocq", "builtins-float-verified/rocq/extracted/builtins_float_core_rocq"),
    ("Logic_eval_core_rocq", "logic-eval-verified/rocq/extracted/logic_eval_core_rocq"),
    ("Logic_eval_ext_core_rocq", "logic-eval-ext-verified/rocq/extracted/logic_eval_ext_core_rocq"),
    ("Init_scoping_core_rocq", "init-scoping-verified/rocq/extracted/init_scoping_core_rocq"),
    ("Builtins_mem_core_rocq", "builtins-mem-verified/rocq/extracted/builtins_mem_core_rocq"),
    ("Numerors_core_rocq", "numerors-verified/rocq/extracted/numerors_core_rocq"),
    ("Mthread_core_rocq", "mthread-verified/rocq/extracted/mthread_core_rocq"),
    ("Traces_core_rocq", "traces-verified/rocq/extracted/traces_core_rocq"),
    ("Eva_glue_core_rocq", "eva-glue-verified/rocq/extracted/eva_glue_core_rocq"),
    ("Domain_product_core_rocq", "domain-product-verified/rocq/extracted/domain_product_core_rocq"),
    ("Memexec_core_rocq", "memexec-verified/rocq/extracted/memexec_core_rocq"),
)

BANNED_ADDED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "ignored_core_call",
        re.compile(
            r"let\s+_\s*=\s*(?:BF|BM|DP|EG|G|IS|LE|LX|ME|MT|NC|TC"
            r"|Frama_c_verified_[a-zA-Z0-9_]+\.[a-zA-Z0-9_]+)\.[a-zA-Z0-9_]+"
        ),
    ),
    (
        "ignore_core_call",
        re.compile(
            r"ignore\s*\(\s*(?:BF|BM|DP|EG|G|IS|LE|LX|ME|MT|NC|TC"
            r"|Frama_c_verified_[a-zA-Z0-9_]+\.[a-zA-Z0-9_]+)\.[a-zA-Z0-9_]+"
        ),
    ),
    ("obj_magic", re.compile(r"\bObj\.magic\b")),
    ("assert_false", re.compile(r"\bassert\s+false\b")),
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
    """Audit a single Layer 21 upstream sub-patch. Returns (targets, banned_hits, errors)."""
    p = layer_dir / "patches" / f"{sub}.patch"
    return _check_patch_file(p, SUBPATCH_ALLOWLIST[sub])


def check_composition(repo_root: pathlib.Path) -> dict[str, Any]:
    """Audit Layer 21 sub-patch disjointness, allowlist, zero vendored files,
    zero banned constructs on added lines, and hygiene of the 12 extracted cores."""
    layer_dir = repo_root / "dropin-integration" / "s4_eva_ext_gap_v16_patch"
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
        "layer": 21,
        "name": "s4_eva_ext_gap_v16_patch",
        "passed": len(errors) == 0,
        "subpatch_count": len(SUBPATCHES),
        "target_file_count": len(seen_files),
        "stages": list(S4_STAGES),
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
    """Assemble the structured s4_eva_ext_gap_v16_report.json payload."""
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
        "layer": 21,
        "name": "s4_eva_ext_gap_v16_patch",
        "status": status,
        "stages": list(S4_STAGES),
        "subpatches": {sub: sorted(SUBPATCH_ALLOWLIST[sub]) for sub in SUBPATCHES},
        "target_file_count": len(ALLOWED_TARGET_FILES),
        "composition": comp,
        "saveload_check": saveload_check,
        "benchmark_metadata": benchmark_metadata,
        "fork_assessment": fork_assessment,
        "liveness_results": liveness_results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Layer 21 (s4_eva_ext_gap_v16_patch) audit and report helper")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_comp = sub.add_parser("check-composition", help="Audit Layer 21 composition and hygiene")
    p_comp.add_argument("--repo", type=pathlib.Path, required=True)

    p_rep = sub.add_parser("write-report", help="Generate s4_eva_ext_gap_v16_report.json")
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
