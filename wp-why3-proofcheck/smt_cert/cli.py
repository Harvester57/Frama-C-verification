"""Command-line interface for the Proof-Checked Frama-C WP VC Certification Engine."""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
from pathlib import Path
from typing import Any

from .external_stress import ExternalStressConfig, run_external_stress
from .smt_proof_checker import check_cvc5_alf_proof, check_z3_proof
from .strategy_selector import VALID_POLICIES
from .vc_to_rocq import export_rocq_skeleton, translate_smt2_file_to_rocq, verify_external_rocq_proof
from .wp_certify import (
    CertificationConfig,
    _canonical_vc_name,
    _expected_theorem_name,
    _resolve_wave1_rocq_libs,
    _write_json_lf,
    certify_wp_out_dir,
    run_full_certification,
    run_preflight_mlw_gate,
)


def _cmd_certify(args: argparse.Namespace) -> int:
    root = Path(args.root).resolve()
    cfg = CertificationConfig(
        project_root=root,
        active_mlw_dir=Path(args.mlw_dir).resolve() if args.mlw_dir else root / "mlw_sync" / "canonical_mlw",
        manifest_path=Path(args.manifest).resolve() if args.manifest else root / "mlw_sync" / "mlw_manifest.json",
        rocq_root=root / "rocq",
        bench_positive_dir=root / "bench" / "positive",
        bench_negative_dir=root / "bench" / "negative",
        report_path=Path(args.report).resolve() if args.report else root / "reports" / "wp_proofcheck_report.json",
        wp_timeout_sec=args.wp_timeout,
        coqc_timeout_sec=args.coqc_timeout,
        smt_timeout_sec=args.smt_timeout,
        cross_check_tier2_on_all=not args.tier2_fallback_only,
        rocq_proofs_dir=Path(args.rocq_proofs_dir).resolve() if args.rocq_proofs_dir else None,
        strategy_policy=args.strategy_policy,
    )
    report = run_full_certification(cfg)
    s = report.get("summary", {})
    print(
        f"[wp-proofcheck] status={report['status']} "
        f"benchmarks={s.get('benchmarks_certified', 0)}/{s.get('benchmarks_total', 0)} "
        f"vcs={s.get('vcs_emitted_total', 0)} "
        f"(tier1_rocq={s.get('vcs_rocq_replayed', 0)}, "
        f"tier2_smt={s.get('vcs_smt_proof_checked', 0)}, "
        f"uncertified={s.get('vcs_uncertified', 0)}) "
        f"neg_rejected={s.get('negative_cases_rejected', 0)}/{s.get('negative_cases_total', 0)}"
    )
    return 0 if report.get("status") == "passed" else 1


def _cmd_preflight(args: argparse.Namespace) -> int:
    root = Path(args.root).resolve()
    mlw_dir = Path(args.mlw_dir).resolve() if args.mlw_dir else root / "mlw_sync" / "canonical_mlw"
    res = run_preflight_mlw_gate(mlw_dir, root / "rocq", root / "mlw_sync" / "mlw_manifest.json")
    print(json.dumps(res.to_dict(), indent=2))
    return 0 if res.ok else 1


def _cmd_translate(args: argparse.Namespace) -> int:
    res = translate_smt2_file_to_rocq(Path(args.smt2).resolve(), args.vc_name)
    if not res.ok:
        print(f"Translation failed: {res.error}", file=sys.stderr)
        return 1
    if args.out:
        Path(args.out).write_text(res.rocq_source, encoding="utf-8")
    else:
        print(res.rocq_source)
    return 0


def _cmd_check_smt_cert(args: argparse.Namespace) -> int:
    proof_text = Path(args.proof).read_text(encoding="utf-8")
    smt2_text = Path(args.smt2).read_text(encoding="utf-8")
    if args.solver == "cvc5":
        res = check_cvc5_alf_proof(proof_text, smt2_text)
    else:
        res = check_z3_proof(proof_text, smt2_text)
    print(json.dumps(res.to_dict(), indent=2))
    return 0 if res.ok else 1


def _cmd_export_rocq_skeleton(args: argparse.Namespace) -> int:
    smt2_path = Path(args.smt2).resolve()
    out_v = Path(args.out_v).resolve()
    out_json = Path(args.out_json).resolve()
    vc_name = args.vc_name if args.vc_name else _canonical_vc_name(smt2_path)
    if not smt2_path.is_file():
        payload: dict[str, Any] = {
            "ok": False,
            "vc_name": vc_name,
            "theorem_name": "",
            "smt2_sha256": "",
            "skeleton_v": "",
            "metadata": {},
            "error": f"smt2_file_not_found:{smt2_path}",
        }
        _write_json_lf(out_json, payload)
        print(f"Error: SMT2 file not found: {smt2_path}", file=sys.stderr)
        return 1

    smt2_text = smt2_path.read_text(encoding="utf-8")
    res = export_rocq_skeleton(smt2_text, vc_name)
    if res.ok:
        out_v.parent.mkdir(parents=True, exist_ok=True)
        out_v.write_text(res.skeleton_v, encoding="utf-8", newline="\n")
    _write_json_lf(out_json, res.to_dict())
    if not res.ok:
        print(f"Skeleton export failed: {res.error}", file=sys.stderr)
        return 1
    return 0


def _cmd_verify_rocq_proof(args: argparse.Namespace) -> int:
    smt2_path = Path(args.smt2).resolve()
    proof_json_path = Path(args.proof_json).resolve()
    rocq_root = Path(args.rocq_root).resolve()
    out_json = Path(args.out_json).resolve()

    def _fail_payload(stage: str, msg: str, *, vc_name: str = "") -> int:
        payload: dict[str, Any] = {
            "ok": False,
            "vc_name": vc_name,
            "theorem_name": "",
            "smt2_sha256": "",
            "rocq_sha256": "",
            "assumption_class": "invalid",
            "assumptions": [],
            "unexpected_axioms": [],
            "elapsed_ms": 0.0,
            "coqc_error": msg,
            "stage_failed": stage,
            "hygiene_violations": [],
        }
        _write_json_lf(out_json, payload)
        print(f"Error: {msg}", file=sys.stderr)
        return 1

    if not smt2_path.is_file():
        return _fail_payload("smt2_missing", f"SMT2 file not found: {smt2_path}")
    if not proof_json_path.is_file():
        return _fail_payload("proof_json_missing", f"Proof JSON file not found: {proof_json_path}")

    try:
        proof_data = json.loads(proof_json_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
        return _fail_payload("invalid_proof_json", f"Invalid proof JSON ({proof_json_path}): {exc}")

    if not isinstance(proof_data, dict):
        return _fail_payload("invalid_proof_json", "Proof JSON must be a JSON object")

    proof_sha = proof_data.get("smt2_sha256")
    helper_block = proof_data.get("helper_block")
    proof_body = proof_data.get("proof_body")
    if not isinstance(proof_sha, str) or not proof_sha.strip():
        return _fail_payload("invalid_proof_json", "Proof JSON missing required string field 'smt2_sha256'")
    if not isinstance(helper_block, str):
        return _fail_payload("invalid_proof_json", "Proof JSON missing required string field 'helper_block'")
    if not isinstance(proof_body, str):
        return _fail_payload("invalid_proof_json", "Proof JSON missing required string field 'proof_body'")

    vc_name = _canonical_vc_name(smt2_path)
    if "vc_name" in proof_data and proof_data["vc_name"] is not None:
        vc_name_raw = proof_data["vc_name"]
        if not isinstance(vc_name_raw, str) or vc_name_raw.strip() != vc_name:
            return _fail_payload(
                "vc_name_mismatch",
                f"Proof JSON vc_name {vc_name_raw!r} does not match canonical vc_name {vc_name!r}",
                vc_name=vc_name,
            )

    expected_thm = _expected_theorem_name(vc_name)
    if "theorem_name" in proof_data and proof_data["theorem_name"] is not None:
        thm_raw = proof_data["theorem_name"]
        if not isinstance(thm_raw, str) or thm_raw.strip() != expected_thm:
            return _fail_payload(
                "theorem_name_mismatch",
                f"Proof JSON theorem_name {thm_raw!r} does not match expected {expected_thm!r}",
                vc_name=vc_name,
            )

    smt2_text = smt2_path.read_text(encoding="utf-8")

    explicit_int_vo = Path(args.int_mem_vo).resolve() if args.int_mem_vo else None
    explicit_float_vo = Path(args.float_math_vo).resolve() if args.float_math_vo else None

    tmp_ctx = tempfile.TemporaryDirectory(prefix="wp_verify_rocq_")
    try:
        if explicit_int_vo is not None and explicit_float_vo is not None:
            int_mem_vo, float_math_vo = explicit_int_vo, explicit_float_vo
        else:
            try:
                resolved_int, resolved_float, _ = _resolve_wave1_rocq_libs(rocq_root, Path(tmp_ctx.name))
            except Exception as exc:
                return _fail_payload("rocq_libs", f"Failed to resolve/compile Wave 1 Rocq libs: {exc}", vc_name=vc_name)
            int_mem_vo = explicit_int_vo if explicit_int_vo is not None else resolved_int
            float_math_vo = explicit_float_vo if explicit_float_vo is not None else resolved_float

        res = verify_external_rocq_proof(
            smt2_text,
            vc_name,
            helper_block,
            proof_body,
            int_mem_vo,
            float_math_vo,
            timeout_sec=args.coqc_timeout,
            expected_smt2_sha256=proof_sha.strip(),
            expected_theorem_name=expected_thm,
        )
    finally:
        tmp_ctx.cleanup()

    _write_json_lf(out_json, res.to_dict())
    return 0 if res.ok else 1


def _cmd_certify_wp_out(args: argparse.Namespace) -> int:
    wp_out_dir = Path(args.wp_out).resolve()
    mlw_dir = Path(args.mlw_dir).resolve()
    rocq_root = Path(args.rocq_root).resolve()
    manifest_path = Path(args.manifest).resolve()
    out_json = Path(args.out_json).resolve()
    wp_report_json = Path(args.wp_report_json).resolve() if args.wp_report_json else None
    rocq_proofs_dir = Path(args.rocq_proofs_dir).resolve() if args.rocq_proofs_dir else None

    report, exit_code = certify_wp_out_dir(
        wp_out_dir=wp_out_dir,
        mlw_dir=mlw_dir,
        rocq_root=rocq_root,
        manifest_path=manifest_path,
        out_json=out_json,
        wp_report_json=wp_report_json,
        coqc_timeout_sec=args.coqc_timeout,
        smt_timeout_sec=args.smt_timeout,
        tier2_fallback_only=args.tier2_fallback_only,
        strict=args.strict,
        rocq_proofs_dir=rocq_proofs_dir,
        strategy_policy=args.strategy_policy,
    )
    print(
        f"[wp-certify-out] status={report['status']} "
        f"preflight_ok={report['preflight']['ok']} "
        f"vcs={report['vcs_total']} "
        f"(tier1_rocq={report['vcs_tier1_rocq']}, "
        f"tier2_smt={report['vcs_tier2_smt']}, "
        f"uncertified={report['vcs_uncertified']}, "
        f"missing={len(report['missing_vc_goals'])})"
    )
    return exit_code


def _cmd_stress_external(args: argparse.Namespace) -> int:
    root = Path(args.root).resolve()
    cfg = ExternalStressConfig(
        corpus_dir=Path(args.corpus_dir).resolve(),
        report_path=Path(args.report).resolve(),
        project_root=root,
        active_mlw_dir=Path(args.mlw_dir).resolve() if args.mlw_dir else root / "mlw_sync" / "canonical_mlw",
        manifest_path=Path(args.manifest).resolve() if args.manifest else root / "mlw_sync" / "mlw_manifest.json",
        rocq_root=root / "rocq",
        subset=args.subset,
        limit=args.limit,
        name_filter=args.filter,
        extra_cpp_args=tuple(args.cpp_arg),
        wp_timeout_sec=args.wp_timeout,
        coqc_timeout_sec=args.coqc_timeout,
        smt_timeout_sec=args.smt_timeout,
        tier2_fallback_only=not args.cross_check_tier2,
        rocq_proofs_dir=Path(args.rocq_proofs_dir).resolve() if args.rocq_proofs_dir else None,
        strategy_policy=args.strategy_policy,
    )
    report = run_external_stress(cfg)
    s = report.get("summary", {})
    print(
        f"[wp-stress] status={report['status']} "
        f"targets={s.get('targets_processed', 0)}/{s.get('targets_discovered', 0)} "
        f"vcs={s.get('vcs_emitted_total', 0)} "
        f"(tier1_rocq={s.get('vcs_rocq_replayed', 0)}, "
        f"tier2_smt={s.get('vcs_smt_proof_checked', 0)}, "
        f"uncertified={s.get('vcs_uncertified', 0)})"
    )
    return 0 if report.get("status") == "completed" else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="smt_cert",
        description="Proof-checked Frama-C WP VC certification engine (Tier 1 Rocq 9.2 + Tier 2 SMT proof checking).",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_cert = sub.add_parser("certify", help="Run full offline WP VC certification pipeline.")
    p_cert.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    p_cert.add_argument("--mlw-dir", default=None)
    p_cert.add_argument("--manifest", default=None)
    p_cert.add_argument("--report", default=None)
    p_cert.add_argument("--wp-timeout", type=int, default=10)
    p_cert.add_argument("--coqc-timeout", type=int, default=10)
    p_cert.add_argument("--smt-timeout", type=int, default=10)
    p_cert.add_argument("--tier2-fallback-only", action="store_true")
    p_cert.add_argument(
        "--rocq-proofs-dir", default=None, help="Optional directory of external manual Rocq proof JSONs."
    )
    p_cert.add_argument("--strategy-policy", choices=list(VALID_POLICIES), default="rules")
    p_cert.set_defaults(func=_cmd_certify)

    p_pre = sub.add_parser("preflight", help="Run fail-closed Wave 1 mlw_sync pre-flight gate.")
    p_pre.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    p_pre.add_argument("--mlw-dir", default=None)
    p_pre.set_defaults(func=_cmd_preflight)

    p_tr = sub.add_parser("translate", help="Translate one WP SMT2 VC to Rocq 9.2.")
    p_tr.add_argument("smt2")
    p_tr.add_argument("--vc-name", default=None)
    p_tr.add_argument("--out", default=None)
    p_tr.set_defaults(func=_cmd_translate)

    p_chk = sub.add_parser("check-cert", help="Independently check a CVC5 ALF or Z3 proof certificate.")
    p_chk.add_argument("--solver", choices=["cvc5", "z3"], required=True)
    p_chk.add_argument("--smt2", required=True)
    p_chk.add_argument("--proof", required=True)
    p_chk.set_defaults(func=_cmd_check_smt_cert)

    p_out = sub.add_parser(
        "certify-wp-out",
        help="Certify emitted *.smt2 VCs inside an existing Frama-C -wp-out directory (fail-closed).",
    )
    p_out.add_argument("--wp-out", required=True, help="Path to Frama-C -wp-out directory.")
    p_out.add_argument("--mlw-dir", required=True, help="Path to active frama_c_wp .mlw directory.")
    p_out.add_argument("--rocq-root", required=True, help="Path to wp-why3-proofcheck rocq directory.")
    p_out.add_argument("--manifest", required=True, help="Path to canonical mlw_manifest.json.")
    p_out.add_argument("--out-json", required=True, help="Output JSON report path.")
    p_out.add_argument(
        "--wp-report-json",
        default=None,
        help="Optional Frama-C -wp-report-json file for solver-goal completeness cross-checking.",
    )
    p_out.add_argument("--coqc-timeout", type=int, default=10)
    p_out.add_argument("--smt-timeout", type=int, default=10)
    p_out.add_argument("--tier2-fallback-only", action="store_true")
    p_out.add_argument("--strict", action="store_true")
    p_out.add_argument(
        "--rocq-proofs-dir", default=None, help="Optional directory of external manual Rocq proof JSONs."
    )
    p_out.add_argument("--strategy-policy", choices=list(VALID_POLICIES), default="rules")
    p_out.set_defaults(func=_cmd_certify_wp_out)

    p_skel = sub.add_parser(
        "export-rocq-skeleton",
        help="Export a read-only Rocq 9.2 skeleton and cryptographic metadata JSON for one WP SMT2 VC.",
    )
    p_skel.add_argument("--smt2", required=True, help="Input WP SMT2 VC file.")
    p_skel.add_argument("--out-v", required=True, help="Output read-only Rocq skeleton .v path.")
    p_skel.add_argument("--out-json", required=True, help="Output skeleton metadata JSON path.")
    p_skel.add_argument("--vc-name", default=None, help="Optional explicit VC name.")
    p_skel.set_defaults(func=_cmd_export_rocq_skeleton)

    p_ver = sub.add_parser(
        "verify-rocq-proof",
        help="Zero-trust verify an externally supplied Rocq 9.2 proof JSON against one WP SMT2 VC.",
    )
    p_ver.add_argument("--smt2", required=True, help="Input WP SMT2 VC file.")
    p_ver.add_argument("--proof-json", required=True, help="Input external Rocq proof JSON file.")
    p_ver.add_argument("--rocq-root", required=True, help="Path to wp-why3-proofcheck rocq directory.")
    p_ver.add_argument("--out-json", required=True, help="Output verification verdict JSON path.")
    p_ver.add_argument("--coqc-timeout", type=int, default=30)
    p_ver.add_argument("--int-mem-vo", default=None, help="Optional precompiled WpWhy3IntMem .vo directory.")
    p_ver.add_argument("--float-math-vo", default=None, help="Optional precompiled WpWhy3FloatMath .vo directory.")
    p_ver.set_defaults(func=_cmd_verify_rocq_proof)

    p_ext = sub.add_parser(
        "stress-external",
        help="Run fail-closed WP VC proof-checking stress test on an external C/ACSL corpus (e.g. AutoRocq-bench).",
    )
    p_ext.add_argument("--corpus-dir", required=True, help="Path to external corpus directory.")
    p_ext.add_argument("--report", required=True, help="Output JSON report path.")
    p_ext.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    p_ext.add_argument("--mlw-dir", default=None)
    p_ext.add_argument("--manifest", default=None)
    p_ext.add_argument("--subset", choices=["all", "verker", "svcomp", "flat"], default="all")
    p_ext.add_argument("--limit", type=int, default=None)
    p_ext.add_argument("--filter", default="")
    p_ext.add_argument("--cpp-arg", action="append", default=[])
    p_ext.add_argument("--wp-timeout", type=int, default=10)
    p_ext.add_argument("--coqc-timeout", type=int, default=10)
    p_ext.add_argument("--smt-timeout", type=int, default=10)
    p_ext.add_argument("--cross-check-tier2", action="store_true")
    p_ext.add_argument(
        "--rocq-proofs-dir", default=None, help="Optional directory of external manual Rocq proof JSONs."
    )
    p_ext.add_argument("--strategy-policy", choices=list(VALID_POLICIES), default="rules")
    p_ext.set_defaults(func=_cmd_stress_external)

    ns = parser.parse_args(argv)
    return int(ns.func(ns))


if __name__ == "__main__":
    raise SystemExit(main())
