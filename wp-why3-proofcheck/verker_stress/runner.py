"""Offline VerKer external VC proof-checking stress runner for ``wp-why3-proofcheck``.

Evaluates a runtime-supplied checkout of ``evdenis/verker`` (GPL-3.0, never
vendored in this repository) through:
  1. Fail-closed Wave 1 ``mlw_sync`` pre-flight gate (SHA-256 + Rocq realization audit)
  2. Wave 1 ``WpWhy3IntMem`` and ``WpWhy3FloatMath`` precompilation
  3. Canonical 12-``.mlw`` Frama-C WP + RTE VC emission + ``WP_UNSOUND`` log audit
  4. Tier 1 Direct Rocq 9.2 VC replay (hygiene + ``coqc`` + ``Print Assumptions``)
  5. Tier 2 CVC5 1.5.0 CPC + Ethos 0.3.0 independent checking + Z3 4.13.3 proof-DAG telemetry + Alt-Ergo agreement
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

_PKG_ROOT = Path(__file__).resolve().parent.parent
if str(_PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(_PKG_ROOT))

from mlw_sync import CANONICAL_MLW_DIR, DEFAULT_MANIFEST_PATH  # noqa: E402
from smt_cert.wp_certify import (  # noqa: E402
    _certify_single_vc_tier1_rocq,
    _certify_single_vc_tier2_smt,
    _collect_tool_versions,
    _parse_wp_summary,
    _precompile_wave1_rocq_libs,
    _prepare_patched_wp_share,
    _run_cmd,
    run_preflight_mlw_gate,
    sha256_file,
)

WP_UNSOUND_PATTERNS: tuple[str, ...] = (
    r"might be unsound",
    r"not yet supported \(skipped\)",
    r"Missing RTE guards",
    r"annot:missing-spec",
    r"interpreted as reads nothing",
    r"using unguarded behavior assigns",
    r"using complete behaviors assigns",
    r"Memory model hypotheses for function",
)
_WP_UNSOUND_RE = re.compile("|".join(WP_UNSOUND_PATTERNS))

_UNSUPPORTED_OP_RE = re.compile(
    r"(?:Unsupported (?:SMT2 Prop|bool-level SMT2|indexed term|atomic SMT2|compound SMT2) (?:operator|sort)\s+`?([^`\s:]+)`?"
    r"|Unknown SMT2 term atom:\s*'([^']+)'"
    r"|Unsupported SMT2 term operator `([^`]+)`)"
)

VERKER_PROVED_FUNCTIONS: tuple[str, ...] = (
    "_parse_integer_fixup_radix",
    "hex2bin",
    "kstrtobool",
    "match_string",
    "memchr",
    "memcmp",
    "memcpy",
    "memmove",
    "memscan",
    "memset",
    "skip_spaces",
    "stpcpy",
    "strcasecmp",
    "strcat",
    "strchr",
    "strchrnul",
    "strcmp",
    "strcpy",
    "strcspn",
    "strim",
    "strlcat",
    "strlcpy",
    "strlen",
    "strncat",
    "strnchr",
    "strncmp",
    "strncpy",
    "strnlen",
    "strnstr",
    "strpbrk",
    "strrchr",
    "strreplace",
    "strsep",
    "strspn",
    "sysfs_streq",
)

VERKER_AXIOM_BEARING_FUNCTIONS: frozenset[str] = frozenset(
    {"_parse_integer_fixup_radix", "hex2bin", "skip_spaces", "strcasecmp", "strim"}
)


@dataclass(frozen=True)
class VerkerStressConfig:
    """Configuration for an offline VerKer VC proof-checking stress run."""

    verker_dir: Path
    report_path: Path
    project_root: Path = _PKG_ROOT
    active_mlw_dir: Path = CANONICAL_MLW_DIR
    manifest_path: Path = DEFAULT_MANIFEST_PATH
    rocq_root: Path = field(default_factory=lambda: _PKG_ROOT / "rocq")
    fc_bin: str = "frama-c"
    wp_timeout_sec: int = 10
    coqc_timeout_sec: int = 10
    smt_timeout_sec: int = 10
    tier2_fallback_only: bool = True
    axiom_free_only: bool = False
    limit: int | None = None
    max_vcs_per_file: int | None = None
    work_dir: Path | None = None
    jobs: int = 1


def scan_wp_unsound_diagnostics(log_text: str) -> list[str]:
    """Return unique WP diagnostic lines matching soundness-degrading patterns."""
    hits: list[str] = []
    seen: set[str] = set()
    for line in log_text.splitlines():
        if _WP_UNSOUND_RE.search(line):
            stripped = line.strip()
            if stripped not in seen:
                seen.add(stripped)
                hits.append(stripped)
    return hits


def discover_verker_targets(
    verker_dir: Path,
    *,
    axiom_free_only: bool = False,
    limit: int | None = None,
) -> list[dict[str, Any]]:
    """Locate the pinned WP-proved VerKer C targets inside ``verker_dir/src``."""
    src_dir = verker_dir.resolve() / "src"
    if not src_dir.is_dir():
        raise FileNotFoundError(f"VerKer src directory missing: {src_dir}")

    targets: list[dict[str, Any]] = []
    for fn_id in VERKER_PROVED_FUNCTIONS:
        uses_axioms = fn_id in VERKER_AXIOM_BEARING_FUNCTIONS
        if axiom_free_only and uses_axioms:
            continue
        c_path = src_dir / f"{fn_id}.c"
        if not c_path.is_file():
            raise FileNotFoundError(f"Expected VerKer source file missing: {c_path}")
        targets.append(
            {
                "id": fn_id,
                "source": f"src/{fn_id}.c",
                "abs_path": c_path,
                "uses_unproved_axioms": uses_axioms,
            }
        )
    if limit is not None and limit >= 0:
        targets = targets[:limit]
    return targets


def classify_tier1_failure(tier1_result: dict[str, Any]) -> str:
    """Bucket a non-passing Tier 1 Rocq replay result by failure stage."""
    if tier1_result.get("ok"):
        return "verified"
    stage = str(tier1_result.get("stage", "unknown"))
    err = str(tier1_result.get("error", ""))
    if stage == "translation":
        if "Unsupported" in err or "Unknown SMT2" in err:
            return "translation_unsupported_op"
        return "translation_other"
    if stage == "coqc":
        if "TIMEOUT" in err:
            return "coqc_timeout"
        return "coqc_proof_failed"
    return stage


def _extract_unsupported_operator(error_text: str) -> str | None:
    """Extract the failing SMT2 operator or sort token from a Tier-1 translation error."""
    match = _UNSUPPORTED_OP_RE.search(error_text)
    if not match:
        return None
    for grp in match.groups():
        if grp:
            return grp
    return None


def _find_alt_ergo_sibling(smt_path: Path) -> Path | None:
    """Locate the matching Alt-Ergo ``.ergo``/``.ae`` VC file alongside a CVC5 ``.smt2`` file."""
    prefix = smt_path.name.split("_CVC5", 1)[0]
    for ext in ("*Alt-Ergo*.ergo", "*Alt-Ergo*.ae", "*Alt-Ergo*.psmt2"):
        matches = sorted(smt_path.parent.glob(f"{prefix}{ext}"))
        if matches:
            return matches[0]
    return None


def _run_one_verker_file(
    target: dict[str, Any],
    config: VerkerStressConfig,
    patched_wp_share: Path,
    int_mem_vo: Path,
    float_math_vo: Path,
    work_dir: Path,
) -> dict[str, Any]:
    fn_id = str(target["id"])
    c_path: Path = target["abs_path"]
    src_dir = config.verker_dir.resolve() / "src"
    out_dir = work_dir / "wp_out" / fn_id
    out_dir.mkdir(parents=True, exist_ok=True)

    wp_cmd = [
        config.fc_bin,
        "-pp-annot",
        "-no-unicode",
        "-machdep",
        "gcc_x86_64",
        f"-cpp-extra-args=-CC -I{src_dir} -DSPEC",
        "-wp",
        "-wp-rte",
        "-wp-model",
        "Typed",
        "-wp-split",
        "-wp-share",
        str(patched_wp_share),
        "-wp-prover",
        "cvc5,z3,alt-ergo",
        "-wp-timeout",
        str(config.wp_timeout_sec),
        "-wp-cache",
        "none",
        "-wp-out",
        str(out_dir),
        str(c_path),
    ]
    wp_rc, wp_out, wp_err, wp_elapsed = _run_cmd(
        wp_cmd,
        cwd=config.verker_dir.resolve(),
        timeout_sec=max(120, config.wp_timeout_sec * 18),
    )
    combined_log = wp_out + "\n" + wp_err
    wp_summary = _parse_wp_summary(combined_log)
    unsound = scan_wp_unsound_diagnostics(combined_log)

    typed_dir = out_dir / "typed"
    smt_files = sorted(typed_dir.glob("*CVC5*.smt2")) if typed_dir.is_dir() else []
    emitted_total = len(smt_files)
    vcs_truncated = False
    if config.max_vcs_per_file is not None and len(smt_files) > config.max_vcs_per_file:
        smt_files = smt_files[: config.max_vcs_per_file]
        vcs_truncated = True

    tier1_ok = 0
    tier1_rocq_closed = 0
    tier1_rocq_stdlib_reals_only = 0
    tier1_rocq_classical_consistency_witness = 0
    consistency_witness_lemmas_total = 0
    assumption_class_counts: Counter[str] = Counter()
    tier2_ok = 0
    uncertified = 0
    cvc5_cert_ok = 0
    z3_cert_ok = 0
    ethos_checked = 0
    ethos_passed = 0
    ethos_rejected = 0
    ethos_incomplete = 0
    trust_step_count = 0
    tier2_ethos_certified = 0
    tier2_ethos_incomplete = 0
    tier2_z3_fallback_only = 0
    user_definitions_inlined_vcs = 0
    user_fixpoint_defs_vcs = 0
    user_ground_table_defs_vcs = 0
    user_recursive_defs_vcs = 0
    user_recursive_defs_attempted_vcs = 0
    tier1_failures: Counter[str] = Counter()
    unsupported_ops: Counter[str] = Counter()
    tier1_failure_samples: list[dict[str, str]] = []
    vc_work = work_dir / "vc_work" / fn_id
    vc_work.mkdir(parents=True, exist_ok=True)

    def _record_tier2(t2: dict[str, Any], *, is_fallback: bool) -> None:
        nonlocal tier2_ok, uncertified, cvc5_cert_ok, z3_cert_ok
        nonlocal ethos_checked, ethos_passed, ethos_rejected, ethos_incomplete, trust_step_count
        nonlocal tier2_ethos_certified, tier2_ethos_incomplete, tier2_z3_fallback_only

        c_info = t2["cvc5_alf"]
        z_info = t2["z3_proof"]
        if c_info.get("ok"):
            cvc5_cert_ok += 1
        if z_info.get("ok"):
            z3_cert_ok += 1
        if c_info.get("ethos_checked"):
            ethos_checked += 1
        if c_info.get("ethos_passed"):
            ethos_passed += 1
        if c_info.get("ethos_rejected"):
            ethos_rejected += 1
        if c_info.get("ethos_verdict") == "incomplete":
            ethos_incomplete += 1
        trust_step_count += int(c_info.get("trust_step_count", c_info.get("trust_steps", 0)))

        if is_fallback:
            if t2["ok"]:
                tier2_ok += 1
                if c_info.get("ethos_passed"):
                    tier2_ethos_certified += 1
                elif t2.get("z3_fallback_only"):
                    tier2_z3_fallback_only += 1
            else:
                uncertified += 1
                if c_info.get("ethos_verdict") == "incomplete":
                    tier2_ethos_incomplete += 1

    def _eval_one_vc(smt_p: Path) -> tuple[Path, dict[str, Any], dict[str, Any] | None]:
        vc_sub = vc_work / smt_p.stem
        vc_sub.mkdir(parents=True, exist_ok=True)
        smt_text = smt_p.read_text(encoding="utf-8", errors="replace")
        t1 = _certify_single_vc_tier1_rocq(
            smt_text,
            smt_p.stem,
            vc_sub,
            int_mem_vo,
            float_math_vo,
            config.coqc_timeout_sec,
        )
        t2: dict[str, Any] | None = None
        if t1["ok"]:
            if not config.tier2_fallback_only:
                ae_sib = _find_alt_ergo_sibling(smt_p)
                t2 = _certify_single_vc_tier2_smt(
                    smt_text,
                    smt_p.stem,
                    vc_sub,
                    ae_sib,
                    config.smt_timeout_sec,
                    require_ethos=True,
                    allow_incomplete=False,
                    allow_z3_fallback=False,
                )
        else:
            ae_sib = _find_alt_ergo_sibling(smt_p)
            t2 = _certify_single_vc_tier2_smt(
                smt_text,
                smt_p.stem,
                vc_sub,
                ae_sib,
                config.smt_timeout_sec,
                require_ethos=True,
                allow_incomplete=False,
                allow_z3_fallback=False,
            )
        return smt_p, t1, t2

    t_vc0 = time.monotonic()
    n_jobs = max(1, int(config.jobs))
    if n_jobs > 1 and len(smt_files) > 1:
        with ThreadPoolExecutor(max_workers=n_jobs) as pool:
            vc_outcomes = list(pool.map(_eval_one_vc, smt_files))
    else:
        vc_outcomes = [_eval_one_vc(smt_p) for smt_p in smt_files]

    for smt_p, t1, t2 in vc_outcomes:
        if t1.get("user_recursive_defs"):
            user_recursive_defs_attempted_vcs += 1

        if t1["ok"]:
            tier1_ok += 1
            aclass = str(t1.get("assumption_class") or "")
            if aclass:
                assumption_class_counts[aclass] += 1
            if aclass == "closed":
                tier1_rocq_closed += 1
            elif aclass == "stdlib_reals_only":
                tier1_rocq_stdlib_reals_only += 1
            elif aclass == "classical_consistency_witness":
                tier1_rocq_classical_consistency_witness += 1
            consistency_witness_lemmas_total += int(t1.get("consistency_witness_count", 0))
            if t1.get("user_definitions_inlined"):
                user_definitions_inlined_vcs += 1
            if t1.get("user_fixpoint_defs"):
                user_fixpoint_defs_vcs += 1
            if t1.get("user_ground_table_defs"):
                user_ground_table_defs_vcs += 1
            if t1.get("user_recursive_defs"):
                user_recursive_defs_vcs += 1
            if t2 is not None:
                _record_tier2(t2, is_fallback=False)
        else:
            cat = classify_tier1_failure(t1)
            tier1_failures[cat] += 1
            err_msg = str(t1.get("error", ""))
            op_tok = _extract_unsupported_operator(err_msg)
            if op_tok is not None:
                unsupported_ops[op_tok] += 1
            if len(tier1_failure_samples) < 5:
                tier1_failure_samples.append(
                    {
                        "vc": smt_p.stem,
                        "category": cat,
                        "error": err_msg[:240],
                    }
                )
            assert t2 is not None
            _record_tier2(t2, is_fallback=True)

    cert_elapsed = round(time.monotonic() - t_vc0, 3)
    return {
        "id": fn_id,
        "source": str(target["source"]),
        "source_sha256": sha256_file(c_path),
        "uses_unproved_axioms": bool(target["uses_unproved_axioms"]),
        "wp_exit_code": wp_rc,
        "wp_summary": wp_summary,
        "wp_elapsed_seconds": wp_elapsed,
        "unsound_diagnostic_count": len(unsound),
        "unsound_diagnostics": unsound[:10],
        "vcs_emitted_total": emitted_total,
        "vcs_checked": len(smt_files),
        "vcs_truncated": vcs_truncated,
        "tier1_rocq_certified": tier1_ok,
        "tier1_rocq_closed": tier1_rocq_closed,
        "tier1_rocq_stdlib_reals_only": tier1_rocq_stdlib_reals_only,
        "tier1_rocq_classical_consistency_witness": tier1_rocq_classical_consistency_witness,
        "consistency_witness_lemmas_total": consistency_witness_lemmas_total,
        "assumption_class_counts": dict(sorted(assumption_class_counts.items())),
        "tier2_smt_certified": tier2_ok,
        "tier2_ethos_certified": tier2_ethos_certified,
        "tier2_ethos_incomplete": tier2_ethos_incomplete,
        "tier2_z3_fallback_only": tier2_z3_fallback_only,
        "uncertified": uncertified,
        "cvc5_alf_passed": cvc5_cert_ok,
        "z3_proof_passed": z3_cert_ok,
        "ethos_checked": ethos_checked,
        "ethos_passed": ethos_passed,
        "ethos_rejected": ethos_rejected,
        "ethos_incomplete": ethos_incomplete,
        "trust_step_count": trust_step_count,
        "user_definitions_inlined_vcs": user_definitions_inlined_vcs,
        "user_fixpoint_defs_vcs": user_fixpoint_defs_vcs,
        "user_ground_table_defs_vcs": user_ground_table_defs_vcs,
        "user_recursive_defs_vcs": user_recursive_defs_vcs,
        "user_recursive_defs_attempted_vcs": user_recursive_defs_attempted_vcs,
        "tier1_failure_categories": dict(sorted(tier1_failures.items())),
        "unsupported_smt2_operators": dict(sorted(unsupported_ops.items())),
        "tier1_failure_samples": tier1_failure_samples,
        "certification_elapsed_seconds": cert_elapsed,
    }


def run_verker_stress(config: VerkerStressConfig) -> dict[str, Any]:
    """Execute the full fail-closed VerKer VC proof-checking stress campaign."""
    t_start = time.monotonic()
    preflight = run_preflight_mlw_gate(
        config.active_mlw_dir,
        config.rocq_root,
        manifest_path=config.manifest_path,
    )
    if not preflight.ok:
        report: dict[str, Any] = {
            "schema_version": "1.0",
            "status": "failed_preflight",
            "preflight": preflight.to_dict(),
            "targets": [],
            "summary": {},
        }
        config.report_path.parent.mkdir(parents=True, exist_ok=True)
        config.report_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
        return report

    targets = discover_verker_targets(
        config.verker_dir,
        axiom_free_only=config.axiom_free_only,
        limit=config.limit,
    )
    tool_versions = _collect_tool_versions()

    if config.work_dir is not None:
        config.work_dir.mkdir(parents=True, exist_ok=True)
        work_root = config.work_dir
        cleanup_ctx = None
    else:
        cleanup_ctx = tempfile.TemporaryDirectory(prefix="verker_stress_")
        work_root = Path(cleanup_ctx.name)

    try:
        patched_wp_share = _prepare_patched_wp_share(config.active_mlw_dir, work_root, framac_bin=config.fc_bin)
        int_mem_vo, float_math_vo, rocq_precompile_s = _precompile_wave1_rocq_libs(config.rocq_root, work_root)

        results: list[dict[str, Any]] = []
        agg_failures: Counter[str] = Counter()
        agg_unsupported_ops: Counter[str] = Counter()
        agg_assumption_classes: Counter[str] = Counter()
        agg_failure_samples: list[dict[str, str]] = []
        for idx, target in enumerate(targets, 1):
            print(f"[verker-stress] ({idx}/{len(targets)}) {target['id']}...")
            res = _run_one_verker_file(target, config, patched_wp_share, int_mem_vo, float_math_vo, work_root)
            results.append(res)
            agg_failures.update(res["tier1_failure_categories"])
            agg_unsupported_ops.update(res["unsupported_smt2_operators"])
            agg_assumption_classes.update(res["assumption_class_counts"])
            for sample in res["tier1_failure_samples"]:
                if len(agg_failure_samples) < 25:
                    agg_failure_samples.append({"target": res["id"], **sample})
            print(
                f"  wp={res['wp_summary']['proved']}/{res['wp_summary']['total']} "
                f"vcs={res['vcs_checked']}/{res['vcs_emitted_total']} "
                f"t1={res['tier1_rocq_certified']} "
                f"(closed={res['tier1_rocq_closed']},wit={res['tier1_rocq_classical_consistency_witness']}) "
                f"t2={res['tier2_smt_certified']} "
                f"uncert={res['uncertified']} unsound={res['unsound_diagnostic_count']} "
                f"({res['wp_elapsed_seconds']}+{res['certification_elapsed_seconds']}s)"
            )
    finally:
        if cleanup_ctx is not None:
            cleanup_ctx.cleanup()

    vcs_emitted_total = sum(r["vcs_emitted_total"] for r in results)
    vcs_checked = sum(r["vcs_checked"] for r in results)
    tier1_total = sum(r["tier1_rocq_certified"] for r in results)
    tier2_total = sum(r["tier2_smt_certified"] for r in results)
    uncert_total = sum(r["uncertified"] for r in results)
    certified_total = tier1_total + tier2_total

    summary = {
        "targets_total": len(results),
        "targets_axiom_free": sum(1 for r in results if not r["uses_unproved_axioms"]),
        "targets_axiom_bearing": sum(1 for r in results if r["uses_unproved_axioms"]),
        "targets_zero_unsound_diagnostics": sum(1 for r in results if r["unsound_diagnostic_count"] == 0),
        "targets_fully_certified_checked_vcs": sum(
            1 for r in results if r["vcs_checked"] > 0 and r["uncertified"] == 0 and r["unsound_diagnostic_count"] == 0
        ),
        "wp_goals_proved_total": sum(r["wp_summary"]["proved"] for r in results),
        "wp_goals_total": sum(r["wp_summary"]["total"] for r in results),
        "vcs_emitted_total": vcs_emitted_total,
        "vcs_checked_total": vcs_checked,
        "vcs_certified_total": certified_total,
        "tier1_rocq_certified": tier1_total,
        "tier1_rocq_closed": sum(r["tier1_rocq_closed"] for r in results),
        "tier1_rocq_stdlib_reals_only": sum(r["tier1_rocq_stdlib_reals_only"] for r in results),
        "tier1_rocq_classical_consistency_witness": sum(
            r["tier1_rocq_classical_consistency_witness"] for r in results
        ),
        "consistency_witness_lemmas_total": sum(r["consistency_witness_lemmas_total"] for r in results),
        "assumption_class_counts": dict(sorted(agg_assumption_classes.items())),
        "tier2_smt_certified": tier2_total,
        "tier2_ethos_certified": sum(r["tier2_ethos_certified"] for r in results),
        "tier2_ethos_incomplete": sum(r["tier2_ethos_incomplete"] for r in results),
        "tier2_z3_fallback_only": sum(r["tier2_z3_fallback_only"] for r in results),
        "uncertified_vcs": uncert_total,
        "cvc5_alf_passed": sum(r["cvc5_alf_passed"] for r in results),
        "z3_proof_passed": sum(r["z3_proof_passed"] for r in results),
        "ethos_checked": sum(r["ethos_checked"] for r in results),
        "ethos_passed": sum(r["ethos_passed"] for r in results),
        "ethos_rejected": sum(r["ethos_rejected"] for r in results),
        "ethos_incomplete": sum(r["ethos_incomplete"] for r in results),
        "trust_step_count": sum(r["trust_step_count"] for r in results),
        "user_definitions_inlined_vcs": sum(r["user_definitions_inlined_vcs"] for r in results),
        "user_fixpoint_defs_vcs": sum(r["user_fixpoint_defs_vcs"] for r in results),
        "user_ground_table_defs_vcs": sum(r["user_ground_table_defs_vcs"] for r in results),
        "user_recursive_defs_vcs": sum(r["user_recursive_defs_vcs"] for r in results),
        "user_recursive_defs_attempted_vcs": sum(r["user_recursive_defs_attempted_vcs"] for r in results),
        "certification_rate_checked": round(certified_total / vcs_checked, 4) if vcs_checked > 0 else 0.0,
        "tier1_rate_checked": round(tier1_total / vcs_checked, 4) if vcs_checked > 0 else 0.0,
        "tier1_failure_categories": dict(sorted(agg_failures.items())),
        "unsupported_smt2_operators": dict(sorted(agg_unsupported_ops.items())),
        "tier1_failure_samples": agg_failure_samples,
        "wave1_rocq_precompile_seconds": rocq_precompile_s,
        "total_elapsed_seconds": round(time.monotonic() - t_start, 3),
    }

    report = {
        "schema_version": "1.0",
        "status": "completed",
        "verker_source": {
            "url": "https://github.com/evdenis/verker",
            "commit": "8d2757738390fd5ab66b6d39335cc71466bb9d16",
            "license": "GPL-3.0",
            "vendored_in_repo": False,
        },
        "config": {
            "fc_bin": config.fc_bin,
            "wp_timeout_sec": config.wp_timeout_sec,
            "coqc_timeout_sec": config.coqc_timeout_sec,
            "smt_timeout_sec": config.smt_timeout_sec,
            "tier2_fallback_only": config.tier2_fallback_only,
            "axiom_free_only": config.axiom_free_only,
            "max_vcs_per_file": config.max_vcs_per_file,
        },
        "tool_versions": tool_versions,
        "preflight": preflight.to_dict(),
        "summary": summary,
        "targets": results,
    }
    config.report_path.parent.mkdir(parents=True, exist_ok=True)
    config.report_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(f"[verker-stress] COMPLETE: {config.report_path} summary={json.dumps(summary)}")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run offline wp-why3-proofcheck VC stress suite on evdenis/verker.")
    parser.add_argument("--verker-dir", type=Path, required=True, help="Path to external evdenis/verker checkout")
    parser.add_argument(
        "--report",
        type=Path,
        default=_PKG_ROOT / "reports" / "verker_stress_report.json",
        help="Output JSON report path",
    )
    parser.add_argument("--fc-bin", default="frama-c", help="Frama-C binary name")
    parser.add_argument("--wp-timeout", type=int, default=10)
    parser.add_argument("--coqc-timeout", type=int, default=10)
    parser.add_argument("--smt-timeout", type=int, default=10)
    parser.add_argument("--axiom-free-only", action="store_true")
    parser.add_argument("--limit", type=int, default=None)
    parser.add_argument("--max-vcs-per-file", type=int, default=None)
    parser.add_argument("--jobs", type=int, default=1, help="Parallel VC worker threads per target")
    args = parser.parse_args(argv)

    cfg = VerkerStressConfig(
        verker_dir=args.verker_dir,
        report_path=args.report,
        fc_bin=args.fc_bin,
        wp_timeout_sec=args.wp_timeout,
        coqc_timeout_sec=args.coqc_timeout,
        smt_timeout_sec=args.smt_timeout,
        axiom_free_only=args.axiom_free_only,
        limit=args.limit,
        max_vcs_per_file=args.max_vcs_per_file,
        jobs=args.jobs,
    )
    res = run_verker_stress(cfg)
    return 0 if res.get("status") == "completed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
