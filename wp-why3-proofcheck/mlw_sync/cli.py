"""CLI entrypoint for ``mlw_sync`` fail-closed drift auditing and manifest generation."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .drift_auditor import (
    CANONICAL_MLW_DIR,
    DEFAULT_LIVE_HOST_MLW_DIR,
    DEFAULT_MANIFEST_PATH,
    audit_live_host_mlw,
    audit_mlw_against_manifest,
    audit_mlw_against_rocq,
    load_manifest,
    write_manifest,
)
from .why3_typecheck import DEFAULT_IMAGE, DEFAULT_TIMEOUT_SECS, run_offline_why3_typecheck


def _write_json(path: Path, data: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(data, indent=2) + "\n").encode("utf-8"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m mlw_sync.cli",
        description="Fail-closed WhyML .mlw sync, manifest, and Rocq realization drift auditor.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    # manifest subcommand
    p_man = sub.add_parser("manifest", help="Generate canonical mlw_manifest.json.")
    p_man.add_argument("--mlw-dir", type=Path, default=CANONICAL_MLW_DIR)
    p_man.add_argument("--out", type=Path, default=DEFAULT_MANIFEST_PATH)

    # audit subcommand
    p_aud = sub.add_parser("audit", help="Run fail-closed structural drift audit.")
    p_aud.add_argument("--mlw-dir", type=Path, default=CANONICAL_MLW_DIR)
    p_aud.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST_PATH)
    p_aud.add_argument("--rocq-root", type=Path, default=None)
    p_aud.add_argument("--no-sha256", action="store_true")
    p_aud.add_argument("--json-out", type=Path, default=None)

    # check-live subcommand
    p_live = sub.add_parser("check-live", help="Check live frama-c-verified .mlw files against canonical manifest.")
    p_live.add_argument("--live-dir", type=Path, default=DEFAULT_LIVE_HOST_MLW_DIR)
    p_live.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST_PATH)
    p_live.add_argument("--json-out", type=Path, default=None)

    # typecheck subcommand
    p_tc = sub.add_parser("typecheck", help="Run offline Why3 1.8.2 typecheck over all 12 canonical .mlw files.")
    p_tc.add_argument("--mlw-dir", type=Path, default=CANONICAL_MLW_DIR)
    p_tc.add_argument("--image", default=DEFAULT_IMAGE)
    p_tc.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_SECS)
    p_tc.add_argument("--json-out", type=Path, default=None)

    args = parser.parse_args(argv)

    if args.command == "manifest":
        manifest = write_manifest(manifest_path=args.out, mlw_dir=args.mlw_dir)
        totals = manifest["totals"]
        print(
            f"Wrote {args.out} ({totals['files']} files, {totals['axioms']} axioms + "
            f"{totals['ac_clones']} AC clones -> {totals['ac_axioms']} AC axioms, "
            f"{totals['lemmas']} lemmas, {totals['goals']} goals, "
            f"{totals['total_obligations']} total obligations)"
        )
        return 0

    if args.command == "audit":
        manifest_data = load_manifest(args.manifest) if args.manifest.is_file() else None
        if args.rocq_root is not None:
            report = audit_mlw_against_rocq(
                mlw_dir=args.mlw_dir,
                rocq_root=args.rocq_root,
                manifest=manifest_data,
            )
        else:
            report = audit_mlw_against_manifest(
                mlw_dir=args.mlw_dir,
                manifest=manifest_data,
                check_sha256=not args.no_sha256,
            )
        if args.json_out is not None:
            _write_json(args.json_out, report.to_dict())
        status = "PASS" if report.ok else "FAIL"
        print(
            f"[{status}] mode={report.mode} files={report.files_checked} "
            f"obligations={report.obligations_checked} definitions={report.definitions_checked} "
            f"errors={report.error_count} warnings={report.warning_count}"
        )
        for finding in report.findings[:25]:
            print(
                f"  - [{finding.severity}] {finding.category} {finding.file}:{finding.theory}.{finding.symbol}: {finding.message}"
            )
        if len(report.findings) > 25:
            print(f"  ... ({len(report.findings) - 25} more findings omitted; see --json-out)")
        return 0 if report.ok else 1

    if args.command == "check-live":
        manifest_data = load_manifest(args.manifest)
        report = audit_live_host_mlw(live_mlw_dir=args.live_dir, manifest=manifest_data)
        if args.json_out is not None:
            _write_json(args.json_out, report.to_dict())
        status = "PASS" if report.ok else "DRIFT_DETECTED"
        print(
            f"[{status}] live_dir={args.live_dir} files={report.files_checked} "
            f"errors={report.error_count} warnings={report.warning_count}"
        )
        for finding in report.findings:
            print(
                f"  - [{finding.severity}] {finding.category} {finding.file}:{finding.theory}.{finding.symbol}: {finding.message}"
            )
        return 0 if report.ok else 1

    if args.command == "typecheck":
        res = run_offline_why3_typecheck(
            mlw_dir=args.mlw_dir,
            image=args.image,
            timeout_secs=args.timeout,
        )
        if args.json_out is not None:
            summary = {k: v for k, v in res.items() if k not in ("stdout", "stderr")}
            _write_json(args.json_out, summary)
        if res["ok"]:
            print(f"[PASS] Why3 typecheck OK ({len(res['files_checked'])}/12) via {res['why3_version']}")
            return 0
        print(f"[FAIL] Why3 typecheck failed (rc={res['returncode']})", file=sys.stderr)
        return 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
