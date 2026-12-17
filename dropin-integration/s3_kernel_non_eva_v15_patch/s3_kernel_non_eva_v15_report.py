#!/usr/bin/env python3
"""Offline composition, hygiene, and reporting helper for
dropin-integration/s3_kernel_non_eva_v15_patch/ (Layer 20: S3 kernel and
non-Eva Class B -> Class A1 promotions across 5 pairwise-disjoint fork
sub-patches covering 54 fork files, 13 stages, and 13 read-only extracted
cores).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

SUBPATCHES: tuple[str, ...] = (
    "parser_v15",
    "kernel_aux_v15",
    "cil_acsl_v15",
    "slicing_specialized_v15",
    "eacsl_wp_v15",
)

SUBPATCH_ALLOWLIST: dict[str, tuple[str, ...]] = {
    "parser_v15": (
        "src/kernel/internals/parsing/clexer.mll",
        "src/kernel/internals/parsing/cparser.mly",
        "src/kernel/internals/parsing/logic_lexer.mll",
        "src/kernel/internals/parsing/logic_parser.mly",
        "src/kernel/internals/parsing/logic_preprocess.mll",
        "src/kernel/internals/parsing/parse_env.ml",
    ),
    "kernel_aux_v15": (
        "src/kernel/services/analysis/bit_utils.ml",
        "src/kernel/services/analysis/exn_flow.ml",
        "src/kernel/services/analysis/logic_deps.ml",
        "src/kernel/services/analysis/undefined_sequence.ml",
        "src/kernel/services/ast_printing/cil_printer.ml",
        "src/kernel/services/ast_transformations/variadic/format_parser.ml",
        "src/kernel/services/ast_transformations/variadic/format_typer.ml",
        "src/kernel/services/ast_transformations/variadic/generic.ml",
        "src/kernel/services/ast_transformations/variadic/standard.ml",
        "src/kernel/services/ast_transformations/variadic/translate.ml",
    ),
    "cil_acsl_v15": (
        "src/kernel/internals/typing/cabs2cil.ml",
        "src/kernel/internals/typing/unfold_loops.ml",
        "src/kernel/services/ast_queries/cil.ml",
        "src/kernel/services/ast_queries/logic_typing.ml",
        "src/kernel/services/ast_queries/logic_utils.ml",
        "src/kernel/services/ast_transformations/contract_special_float.ml",
        "src/lib/floating_point/typed_float.ml",
    ),
    "slicing_specialized_v15": (
        "plugins/aorai/src/aorai_utils.ml",
        "plugins/aorai/src/data_for_aorai.ml",
        "plugins/constant_propagation/src/api.ml",
        "plugins/from/src/from_compute.ml",
        "plugins/impact/src/compute_impact.ml",
        "plugins/impact/src/pdg_aux.ml",
        "plugins/instantiate/src/stdlib/basic_alloc.ml",
        "plugins/instantiate/src/string/memcmp.ml",
        "plugins/instantiate/src/string/memset.ml",
        "plugins/instantiate/src/transform.ml",
        "plugins/loop_analysis/src/region_analysis.ml",
        "plugins/nonterm/src/nonterm_run.ml",
        "plugins/pdg/src/build.ml",
        "plugins/pdg/src/ctrlDpds.ml",
        "plugins/pdg/src/sets.ml",
        "plugins/scope/src/datascope.ml",
        "plugins/scope/src/zones.ml",
        "plugins/slicing/src/fct_slice.ml",
        "plugins/slicing/src/slicingCmds.ml",
    ),
    "eacsl_wp_v15": (
        "plugins/alias/src/abstract_state.ml",
        "plugins/e-acsl/src/analyses/memory_tracking.ml",
        "plugins/e-acsl/src/code_generator/translate_terms.ml",
        "plugins/e-acsl/src/interlang/interlang_trans.ml",
        "plugins/region/src/annot.ml",
        "plugins/wp/src/Cvalues.ml",
        "plugins/wp/src/LogicCompiler.ml",
        "plugins/wp/src/MemZeroAlias.ml",
        "plugins/wp/src/MemoryContext.ml",
        "plugins/wp/src/ProofSession.ml",
        "plugins/wp/src/TacCongruence.ml",
        "plugins/wp/src/TacSplit.ml",
    ),
}

ALLOWED_TARGET_FILES: frozenset[str] = frozenset(
    path for paths in SUBPATCH_ALLOWLIST.values() for path in paths
)

S3_STAGES: tuple[str, ...] = (
    "parser-verified",
    "kernel-stdlib-aux-verified",
    "cil-verified",
    "cil-transform-verified",
    "acsl-typing-verified",
    "from-pdg-slicing-verified",
    "specialized-plugins-verified",
    "eacsl-verified",
    "eacsl-ext-verified",
    "wp-backend-verified",
    "wp-gap-verified",
    "wp-region-why3-verified",
    "wp-vc-verified",
)

STAGE_EXTRACTED_CORES: tuple[tuple[str, str], ...] = (
    ("Parser_core_rocq", "parser-verified/rocq/extracted/parser_core_rocq"),
    ("Kernel_stdlib_aux_core_rocq", "kernel-stdlib-aux-verified/rocq/extracted/kernel_stdlib_aux_core_rocq"),
    ("Cil_core_rocq", "cil-verified/rocq/extracted/cil_core_rocq"),
    ("Cil_transform_core_rocq", "cil-transform-verified/rocq/extracted/cil_transform_core_rocq"),
    ("Acsl_typing_core_rocq", "acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq"),
    ("From_pdg_slicing_core_rocq", "from-pdg-slicing-verified/rocq/extracted/from_pdg_slicing_core_rocq"),
    ("Specialized_plugins_core_rocq", "specialized-plugins-verified/rocq/extracted/specialized_plugins_core_rocq"),
    ("Eacsl_core_rocq", "eacsl-verified/rocq/extracted/eacsl_core_rocq"),
    ("Eacsl_ext_core_rocq", "eacsl-ext-verified/rocq/extracted/eacsl_ext_core_rocq"),
    ("Wp_backend_core_rocq", "wp-backend-verified/rocq/extracted/wp_backend_core_rocq"),
    ("Wp_gap_core_rocq", "wp-gap-verified/rocq/extracted/wp_gap_core_rocq"),
    ("Wp_region_why3_core_rocq", "wp-region-why3-verified/rocq/extracted/wp_region_why3_core_rocq"),
    ("Wp_vc_core_rocq", "wp-vc-verified/rocq/extracted/wp_vc_core_rocq"),
)

_CORE_PREFIX = (
    r"(?:AT|CC|CT|Core|EC|EE|Fps_rocq|Ksa|PC|SP|W|WB|WR|WV|Wg|"
    r"Frama_c_verified_[a-zA-Z0-9_]+\.[a-zA-Z0-9_]+)"
)

BANNED_ADDED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ignored_core_call", re.compile(rf"let\s+_\s*=\s*{_CORE_PREFIX}\.[a-zA-Z0-9_]+")),
    ("ignore_core_call", re.compile(rf"ignore\s*\(\s*{_CORE_PREFIX}\.[a-zA-Z0-9_]+")),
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
    """Audit a single Layer 20 upstream sub-patch. Returns (targets, banned_hits, errors)."""
    p = layer_dir / "patches" / f"{sub}.patch"
    return _check_patch_file(p, SUBPATCH_ALLOWLIST[sub])


def check_composition(repo_root: pathlib.Path) -> dict[str, Any]:
    """Audit Layer 20 sub-patch disjointness, allowlist, zero vendored files,
    zero banned constructs on added lines, and hygiene of the 13 extracted cores."""
    layer_dir = repo_root / "dropin-integration" / "s3_kernel_non_eva_v15_patch"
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
        "layer": 20,
        "name": "s3_kernel_non_eva_v15_patch",
        "passed": len(errors) == 0,
        "subpatch_count": len(SUBPATCHES),
        "target_file_count": len(seen_files),
        "stages": list(S3_STAGES),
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
    """Assemble the structured s3_kernel_non_eva_v15_report.json payload."""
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
        "layer": 20,
        "name": "s3_kernel_non_eva_v15_patch",
        "status": status,
        "stages": list(S3_STAGES),
        "subpatches": {sub: sorted(SUBPATCH_ALLOWLIST[sub]) for sub in SUBPATCHES},
        "target_file_count": len(ALLOWED_TARGET_FILES),
        "composition": comp,
        "saveload_check": saveload_check,
        "benchmark_metadata": benchmark_metadata,
        "fork_assessment": fork_assessment,
        "liveness_results": liveness_results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Layer 20 (s3_kernel_non_eva_v15_patch) audit and report helper")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_comp = sub.add_parser("check-composition", help="Audit Layer 20 composition and hygiene")
    p_comp.add_argument("--repo", type=pathlib.Path, required=True)

    p_rep = sub.add_parser("write-report", help="Generate s3_kernel_non_eva_v15_report.json")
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
