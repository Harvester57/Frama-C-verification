"""Command-line interface for the Proof-Checked Frama-C WP VC Certification Engine."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .external_stress import ExternalStressConfig, run_external_stress
from .smt_proof_checker import check_cvc5_alf_proof, check_z3_proof
from .vc_to_rocq import translate_smt2_file_to_rocq
from .wp_certify import CertificationConfig, certify_wp_out_dir, run_full_certification, run_preflight_mlw_gate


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


def _cmd_certify_wp_out(args: argparse.Namespace) -> int:
    wp_out_dir = Path(args.wp_out).resolve()
    mlw_dir = Path(args.mlw_dir).resolve()
    rocq_root = Path(args.rocq_root).resolve()
    manifest_path = Path(args.manifest).resolve()
    out_json = Path(args.out_json).resolve()
    wp_report_json = Path(args.wp_report_json).resolve() if args.wp_report_json else None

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
    p_out.set_defaults(func=_cmd_certify_wp_out)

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
    p_ext.set_defaults(func=_cmd_stress_external)

    ns = parser.parse_args(argv)
    return int(ns.func(ns))


if __name__ == "__main__":
    raise SystemExit(main())
