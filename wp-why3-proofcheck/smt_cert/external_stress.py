"""License-clean external corpus stress-test harness for ``wp-why3-proofcheck``.

Evaluates any user-supplied directory of annotated C99/ACSL programs (including
an external checkout of ``AutoRocq-bench`` ``source_programs/verker`` and
``source_programs/svcomp``) through the exact fail-closed Wave 1 ``mlw_sync``
pre-flight gate, patched 12-``.mlw`` Frama-C WP VC generation, Tier-1 direct
Rocq 9.2 VC replay (with ``__wp_target_invariance`` ``constr_eq`` check), and
Tier-2 CVC5/Z3 proof-certificate checking.

Zero third-party GPL benchmark sources are vendored in this repository; users
pass ``--corpus-dir <path>`` at runtime.
"""

from __future__ import annotations

import fnmatch
import json
import re
import sys
import tempfile
import time
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from mlw_sync import CANONICAL_MLW_DIR, DEFAULT_MANIFEST_PATH

from .strategy_selector import VALID_POLICIES
from .wp_certify import (
    _certify_single_vc_tier2_smt,
    _collect_tool_versions,
    _parse_wp_summary,
    _precompile_wave1_rocq_libs,
    _prepare_patched_wp_share,
    _run_cmd,
    _run_tier1_with_selector,
    _try_external_rocq_proofs,
    load_external_rocq_proof_index,
    run_preflight_mlw_gate,
    sha256_bytes,
    sha256_file,
)

_PKG_ROOT = Path(__file__).resolve().parent.parent

_UNSUPPORTED_OP_RE = re.compile(
    r"(?:Unsupported (?:SMT2 Prop|bool-level SMT2|indexed term|atomic SMT2|compound SMT2) (?:operator|sort)\s+`?([^`\s:]+)`?"
    r"|Unknown SMT2 term atom:\s*'([^']+)'"
    r"|Unsupported SMT2 term operator `([^`]+)`)"
)


@dataclass(frozen=True)
class ExternalTarget:
    """One discovered external C source file and its corpus metadata."""

    subset: str
    rel_path: str
    abs_path: Path
    include_dirs: tuple[Path, ...] = ()


@dataclass(frozen=True)
class ExternalStressConfig:
    """Configuration for an offline external corpus stress-test run."""

    corpus_dir: Path
    report_path: Path
    project_root: Path = _PKG_ROOT
    active_mlw_dir: Path = CANONICAL_MLW_DIR
    manifest_path: Path = DEFAULT_MANIFEST_PATH
    rocq_root: Path = field(default_factory=lambda: _PKG_ROOT / "rocq")
    subset: str = "all"  # "all", "verker", "svcomp", or "flat"
    limit: int | None = None
    name_filter: str = ""
    extra_cpp_args: tuple[str, ...] = ()
    wp_timeout_sec: int = 10
    coqc_timeout_sec: int = 10
    smt_timeout_sec: int = 10
    tier2_fallback_only: bool = True
    work_dir: Path | None = None
    rocq_proofs_dir: Path | None = None
    strategy_policy: str = "rules"


def discover_external_targets(
    corpus_dir: Path,
    *,
    subset: str = "all",
    limit: int | None = None,
    name_filter: str = "",
) -> list[ExternalTarget]:
    """Discover C99/ACSL files from an AutoRocq-bench tree or flat directory.

    Auto-detects ``source_programs/verker`` and ``source_programs/svcomp`` when
    present (skipping preprocessed ``*.pp.c`` duplicates in ``verker``). Falls
    back to scanning ``*.c`` recursively under ``corpus_dir``.
    """
    root = corpus_dir.resolve()
    if not root.is_dir():
        raise FileNotFoundError(f"External corpus directory does not exist: {root}")

    src_root = root / "source_programs" if (root / "source_programs").is_dir() else root
    verker_dir = src_root / "verker"
    svcomp_dir = src_root / "svcomp"

    targets: list[ExternalTarget] = []

    if verker_dir.is_dir() or svcomp_dir.is_dir():
        if subset in ("all", "verker") and verker_dir.is_dir():
            for p in sorted(verker_dir.glob("*.c"), key=lambda x: x.name):
                if p.name.endswith(".pp.c"):
                    continue
                rel = p.relative_to(root).as_posix()
                targets.append(
                    ExternalTarget(
                        subset="verker",
                        rel_path=rel,
                        abs_path=p,
                        include_dirs=(verker_dir,),
                    )
                )
        if subset in ("all", "svcomp") and svcomp_dir.is_dir():
            for p in sorted(svcomp_dir.rglob("*.c"), key=lambda x: x.as_posix()):
                rel = p.relative_to(root).as_posix()
                targets.append(
                    ExternalTarget(
                        subset="svcomp",
                        rel_path=rel,
                        abs_path=p,
                        include_dirs=(p.parent,),
                    )
                )
    else:
        for p in sorted(root.rglob("*.c"), key=lambda x: x.as_posix()):
            if p.name.endswith(".pp.c"):
                continue
            rel = p.relative_to(root).as_posix()
            targets.append(
                ExternalTarget(
                    subset="flat",
                    rel_path=rel,
                    abs_path=p,
                    include_dirs=(p.parent,),
                )
            )

    if name_filter:
        targets = [
            t
            for t in targets
            if fnmatch.fnmatch(t.abs_path.name, name_filter) or fnmatch.fnmatch(t.rel_path, name_filter)
        ]

    if limit is not None and limit >= 0:
        targets = targets[:limit]

    return targets


def classify_tier1_failure(tier1_result: dict[str, Any]) -> tuple[str, str]:
    """Classify a non-passing Tier-1 Rocq VC result into ``(category, detail_token)``."""
    if tier1_result.get("ok"):
        return ("verified", "")
    stage = str(tier1_result.get("stage", "unknown"))
    err = str(tier1_result.get("error", ""))

    if stage == "translation":
        match = _UNSUPPORTED_OP_RE.search(err)
        if match:
            tok = next((g for g in match.groups() if g), "unknown_op")
            return ("translation_unsupported_operator", tok)
        return ("translation_other", err[:120])

    if stage in ("hygiene", "assumptions"):
        return ("hygiene_or_assumptions_failed", err[:120])

    if stage == "coqc":
        if "TIMEOUT" in err:
            return ("coqc_timeout", "timeout")
        if "Attempt to save an incomplete proof" in err or "remaining subgoals" in err:
            return ("coqc_incomplete_proof", "incomplete_proof")
        return ("coqc_type_or_invariance_error", err[:120])

    if stage == "selector_skipped":
        return ("selector_skipped_unsupported", str(tier1_result.get("tier1_skipped_reason", err))[:120])

    return ("other", err[:120])


def run_external_stress(config: ExternalStressConfig) -> dict[str, Any]:
    """Run fail-closed WP VC proof-checking stress tests on an external C/ACSL corpus."""
    if config.strategy_policy not in VALID_POLICIES:
        raise ValueError(f"Invalid strategy_policy {config.strategy_policy!r}; expected one of {VALID_POLICIES}")
    run_t0 = time.monotonic()

    preflight = run_preflight_mlw_gate(config.active_mlw_dir, config.rocq_root, config.manifest_path)
    if not preflight.ok:
        report: dict[str, Any] = {
            "schema_version": "1.0.0",
            "status": "rejected_preflight",
            "corpus_dir": str(config.corpus_dir),
            "strategy_policy": config.strategy_policy,
            "selector_overhead_ms_total": 0.0,
            "tier1_skipped_unsupported": 0,
            "winning_strategy_counts": {},
            "vcs_tier1_rocq_manual": 0,
            "manual_rocq_proofs": [],
            "preflight_mlw_gate": preflight.to_dict(),
            "summary": {
                "targets_discovered": 0,
                "targets_processed": 0,
                "vcs_emitted_total": 0,
                "vcs_rocq_replayed": 0,
                "vcs_tier1_rocq_manual": 0,
                "vcs_rocq_closed_under_global_context": 0,
                "vcs_rocq_stdlib_reals_only": 0,
                "vcs_rocq_classical_consistency_witness": 0,
                "consistency_witness_lemmas_total": 0,
                "vcs_with_user_fixpoint_defs": 0,
                "vcs_with_user_ground_table_defs": 0,
                "assumption_class_counts": {},
                "vcs_smt_proof_checked": 0,
                "vcs_uncertified": 0,
                "strategy_policy": config.strategy_policy,
                "selector_overhead_ms_total": 0.0,
                "tier1_skipped_unsupported": 0,
                "winning_strategy_counts": {},
            },
            "tier1_failure_taxonomy": {},
            "unsupported_smt2_operators": {},
            "targets": [],
        }
        config.report_path.parent.mkdir(parents=True, exist_ok=True)
        config.report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
        return report

    targets = discover_external_targets(
        config.corpus_dir,
        subset=config.subset,
        limit=config.limit,
        name_filter=config.name_filter,
    )
    tool_versions = _collect_tool_versions()

    tmp_ctx = tempfile.TemporaryDirectory(prefix="wp_ext_stress_") if config.work_dir is None else None
    work_dir = config.work_dir if config.work_dir is not None else Path(tmp_ctx.name)  # type: ignore[union-attr]
    work_dir.mkdir(parents=True, exist_ok=True)

    try:
        patched_wp_share = _prepare_patched_wp_share(config.active_mlw_dir, work_dir)
        int_mem_vo, float_math_vo, lib_compile_sec = _precompile_wave1_rocq_libs(config.rocq_root, work_dir)
        proof_index = load_external_rocq_proof_index(config.rocq_proofs_dir)

        failure_counts: Counter[str] = Counter()
        unsupported_ops: Counter[str] = Counter()
        winning_strategy_counts: Counter[str] = Counter()
        assumption_class_counts: Counter[str] = Counter()
        manual_rocq_proofs: list[dict[str, Any]] = []
        target_reports: list[dict[str, Any]] = []

        total_vcs = 0
        total_rocq = 0
        total_rocq_manual = 0
        total_rocq_closed = 0
        total_rocq_reals = 0
        total_rocq_classical_witness = 0
        total_consistency_witness_lemmas = 0
        total_user_fixpoint_vcs = 0
        total_user_ground_table_vcs = 0
        total_smt = 0
        total_uncert = 0
        wp_parse_errors = 0
        selector_overhead_ms_total = 0.0
        tier1_skipped_unsupported = 0

        for idx, tgt in enumerate(targets, 1):
            t_work = work_dir / f"target_{idx:04d}_{tgt.abs_path.stem}"
            wp_out = t_work / "wp_out"
            vc_work = t_work / "vc_check"
            wp_out.mkdir(parents=True, exist_ok=True)
            vc_work.mkdir(parents=True, exist_ok=True)

            cpp_flags = [f"-I{d}" for d in tgt.include_dirs] + list(config.extra_cpp_args)
            wp_cmd: list[str] = [
                "frama-c",
                "-wp",
                "-wp-share",
                str(patched_wp_share),
                "-wp-no-qed",
                "-wp-prover",
                "cvc5,z3,alt-ergo",
                "-wp-timeout",
                str(config.wp_timeout_sec),
                "-wp-cache",
                "none",
                "-wp-out",
                str(wp_out),
            ]
            if cpp_flags:
                wp_cmd.append(f"-cpp-extra-args={' '.join(cpp_flags)}")
            wp_cmd.append(str(tgt.abs_path))

            wp_rc, wp_stdout, wp_stderr, wp_elapsed = _run_cmd(wp_cmd, timeout_sec=max(60, config.wp_timeout_sec * 4))
            wp_sum = _parse_wp_summary(wp_stdout + "\n" + wp_stderr)

            typed_dir = wp_out / "typed"
            smt_files = sorted(typed_dir.glob("*_Why3_CVC5_1_1_2.smt2")) if typed_dir.is_dir() else []
            if wp_rc != 0 and not smt_files:
                wp_parse_errors += 1

            t_rocq = 0
            t_smt = 0
            t_uncert = 0
            vc_entries: list[dict[str, Any]] = []

            for smt_path in smt_files:
                vc_name = smt_path.name.replace("_Why3_CVC5_1_1_2.smt2", "")
                smt_text = smt_path.read_text(encoding="utf-8")
                smt_sha = sha256_bytes(smt_text.encode("utf-8"))
                ae_path = typed_dir / f"{vc_name}_Why3_Alt_Ergo_2_6_4.psmt2"

                manual_t1, manual_audit, manual_warnings = _try_external_rocq_proofs(
                    smt_text,
                    vc_name,
                    smt_sha,
                    proof_index,
                    int_mem_vo,
                    float_math_vo,
                    coqc_timeout_sec=config.coqc_timeout_sec,
                )
                for w in manual_warnings:
                    print(f"  [warn] {w}", file=sys.stderr)

                if manual_t1 is not None and manual_audit is not None:
                    t1 = manual_t1
                    total_rocq_manual += 1
                    manual_rocq_proofs.append(manual_audit)
                else:
                    t1, decision = _run_tier1_with_selector(
                        smt_text,
                        vc_name,
                        vc_work,
                        int_mem_vo,
                        float_math_vo,
                        strategy_policy=config.strategy_policy,
                        coqc_timeout_sec=config.coqc_timeout_sec,
                        smt_timeout_sec=config.smt_timeout_sec,
                    )
                    selector_overhead_ms_total += decision.selector_overhead_ms
                    if decision.tier1_skipped_reason:
                        tier1_skipped_unsupported += 1

                t2: dict[str, Any] | None = None
                if (not t1["ok"]) or (not config.tier2_fallback_only):
                    t2 = _certify_single_vc_tier2_smt(
                        smt_text,
                        vc_name,
                        vc_work,
                        ae_path if ae_path.is_file() else None,
                        config.smt_timeout_sec,
                    )

                winning_strategy = ""
                if t1["ok"]:
                    tier = "rocq_replayed"
                    t_rocq += 1
                    total_rocq += 1
                    winning_strategy = str(t1.get("winning_strategy") or t1.get("strategy") or "default")
                    winning_strategy_counts[winning_strategy] += 1
                    aclass = str(t1.get("assumption_class") or "")
                    if aclass:
                        assumption_class_counts[aclass] += 1
                    if aclass == "closed":
                        total_rocq_closed += 1
                    elif aclass == "stdlib_reals_only":
                        total_rocq_reals += 1
                    elif aclass == "classical_consistency_witness":
                        total_rocq_classical_witness += 1
                    total_consistency_witness_lemmas += int(t1.get("consistency_witness_count", 0))
                    if t1.get("user_fixpoint_defs"):
                        total_user_fixpoint_vcs += 1
                    if t1.get("user_ground_table_defs"):
                        total_user_ground_table_vcs += 1
                else:
                    cat, tok = classify_tier1_failure(t1)
                    failure_counts[cat] += 1
                    if cat == "translation_unsupported_operator" and tok:
                        unsupported_ops[tok] += 1
                    if t2 is not None and t2["ok"]:
                        tier = "smt_proof_checked"
                        t_smt += 1
                        total_smt += 1
                        winning_strategy = "z3_proof" if t2.get("z3_fallback_only") else "cvc5_cpc_ethos"
                        winning_strategy_counts[winning_strategy] += 1
                    else:
                        tier = "uncertified"
                        t_uncert += 1
                        total_uncert += 1

                total_vcs += 1
                vc_entries.append(
                    {
                        "vc_name": vc_name,
                        "smt2_sha256": smt_sha,
                        "certification_tier": tier,
                        "proof_origin": t1.get("proof_origin", "") if t1["ok"] else "",
                        "winning_strategy": winning_strategy,
                        "tier1_stage": t1.get("stage", ""),
                        "tier1_error": t1.get("error", "")[:240],
                        "assumption_class": str(t1.get("assumption_class") or ""),
                        "consistency_witness_count": int(t1.get("consistency_witness_count", 0)),
                        "consistency_witness_lemmas": list(t1.get("consistency_witness_lemmas", [])),
                        "user_fixpoint_defs": list(t1.get("user_fixpoint_defs", [])),
                        "user_ground_table_defs": list(t1.get("user_ground_table_defs", [])),
                        "tier2_ok": bool(t2["ok"]) if t2 is not None else None,
                        "manual_proof_warnings": manual_warnings,
                    }
                )

            print(
                f"  [stress:{tgt.subset}] {tgt.rel_path:48s} wp_rc={wp_rc} vcs={len(smt_files):2d} "
                f"rocq={t_rocq:2d} smt={t_smt:2d} uncert={t_uncert:2d}",
                flush=True,
            )
            target_reports.append(
                {
                    "subset": tgt.subset,
                    "rel_path": tgt.rel_path,
                    "source_sha256": sha256_file(tgt.abs_path),
                    "wp_rc": wp_rc,
                    "wp_elapsed_seconds": wp_elapsed,
                    "wp_goals": wp_sum,
                    "wp_error_tail": (wp_stderr.strip() or wp_stdout.strip())[-240:] if wp_rc != 0 else "",
                    "vcs_emitted": len(smt_files),
                    "rocq_replayed": t_rocq,
                    "smt_proof_checked": t_smt,
                    "uncertified": t_uncert,
                    "vcs": vc_entries,
                }
            )

        certified = total_rocq + total_smt
        report = {
            "schema_version": "1.0.0",
            "status": "completed",
            "corpus_dir": str(config.corpus_dir),
            "subset": config.subset,
            "strategy_policy": config.strategy_policy,
            "selector_overhead_ms_total": round(selector_overhead_ms_total, 4),
            "tier1_skipped_unsupported": tier1_skipped_unsupported,
            "winning_strategy_counts": dict(sorted(winning_strategy_counts.items())),
            "vcs_tier1_rocq_manual": total_rocq_manual,
            "manual_rocq_proofs": manual_rocq_proofs,
            "total_elapsed_seconds": round(time.monotonic() - run_t0, 3),
            "wave1_rocq_lib_compile_seconds": lib_compile_sec,
            "tool_versions": tool_versions,
            "preflight_mlw_gate": preflight.to_dict(),
            "summary": {
                "targets_discovered": len(targets),
                "targets_processed": len(target_reports),
                "wp_parse_or_cli_errors": wp_parse_errors,
                "vcs_emitted_total": total_vcs,
                "vcs_rocq_replayed": total_rocq,
                "vcs_tier1_rocq_manual": total_rocq_manual,
                "vcs_rocq_closed_under_global_context": total_rocq_closed,
                "vcs_rocq_stdlib_reals_only": total_rocq_reals,
                "vcs_rocq_classical_consistency_witness": total_rocq_classical_witness,
                "consistency_witness_lemmas_total": total_consistency_witness_lemmas,
                "vcs_with_user_fixpoint_defs": total_user_fixpoint_vcs,
                "vcs_with_user_ground_table_defs": total_user_ground_table_vcs,
                "assumption_class_counts": dict(sorted(assumption_class_counts.items())),
                "vcs_smt_proof_checked": total_smt,
                "vcs_uncertified": total_uncert,
                "tier1_rocq_replay_percent": round(100.0 * total_rocq / total_vcs, 2) if total_vcs else 0.0,
                "total_vc_certification_percent": round(100.0 * certified / total_vcs, 2) if total_vcs else 0.0,
                "strategy_policy": config.strategy_policy,
                "selector_overhead_ms_total": round(selector_overhead_ms_total, 4),
                "tier1_skipped_unsupported": tier1_skipped_unsupported,
                "winning_strategy_counts": dict(sorted(winning_strategy_counts.items())),
            },
            "tier1_failure_taxonomy": dict(failure_counts.most_common()),
            "unsupported_smt2_operators": dict(unsupported_ops.most_common()),
            "targets": target_reports,
        }
        config.report_path.parent.mkdir(parents=True, exist_ok=True)
        config.report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
        return report
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()
