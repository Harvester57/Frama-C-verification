#!/usr/bin/env python3
"""Unified offline Rocq 9.2 verification runner driven by `<stage>/rocq/stage.toml`.

Executes the 6 verification gates using Python 3 stdlib only (no third-party
dependencies inside Track B Docker images):
  1. source_hygiene
  2. clean_build
  3. assumption_audit
  4. extraction_hygiene
  5. ocaml_compile_and_smoke
  6. negative_witnesses_and_report
"""

from __future__ import annotations

import argparse
import sys
import tempfile
from pathlib import Path

# Support direct execution (`python3 tools/verify/run_verify.py`) without PYTHONPATH.
_TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from verify.assumptions import run_assumptions  # noqa: E402
from verify.build import run_build  # noqa: E402
from verify.config import StageConfig, load_config  # noqa: E402
from verify.extraction import run_extraction  # noqa: E402
from verify.hygiene import GateError, run_hygiene  # noqa: E402
from verify.ocaml_check import run_ocaml_check  # noqa: E402
from verify.report import build_report, write_failure_report, write_report  # noqa: E402
from verify.witnesses import run_witnesses  # noqa: E402


def run_stage(config_path: Path, *, quiet: bool = False) -> int:
    """Run all 6 gates for `config_path` and write `rocq_report.json`."""
    config_path = config_path.resolve()
    rocq_dir = config_path.parent
    report_path = rocq_dir / "rocq_report.json"

    cfg: StageConfig = load_config(config_path)
    if report_path.exists():
        report_path.unlink()

    current_gate = 0
    gate_names = cfg.gates

    def _log(msg: str) -> None:
        if not quiet:
            print(msg, flush=True)

    try:
        with tempfile.TemporaryDirectory(prefix=f"verify-{cfg.stage}-") as tmp_root_s:
            tmp_root = Path(tmp_root_s)
            work_dir = tmp_root / "work"
            build_dir = tmp_root / "build"
            tmp_compile = tmp_root / "compile"
            work_dir.mkdir()
            build_dir.mkdir()
            tmp_compile.mkdir()
            build_log = tmp_root / "build.log"

            current_gate = 1
            _log(f"[1/6] Source hygiene ({cfg.stage})...")
            hygiene_res = run_hygiene(cfg, rocq_dir)
            _log(f"  OK: {hygiene_res.files_checked} .v files checked, 0 forbidden holes/axioms.")

            current_gate = 2
            _log(f"[2/6] Clean offline Rocq 9.2 dune build ({cfg.stage})...")
            build_res = run_build(cfg, rocq_dir, work_dir, build_dir, build_log)
            _log(
                f"  OK: dune build succeeded in {build_res.build_time_seconds}s "
                f"(warnings: {build_res.stage_warning_count})."
            )

            current_gate = 3
            _log(f"[3/6] Print Assumptions audit ({cfg.stage})...")
            assump_res = run_assumptions(cfg, rocq_dir, build_res.build_log_text)
            _log(
                f"  OK: {assump_res.assumptions_checked} theorems audited "
                f"({len(assump_res.closed_theorems)} closed, "
                f"{len(assump_res.reals_theorems)} reals, "
                f"{len(assump_res.reals_compcert_theorems)} reals+compcert, 0 unexpected)."
            )

            current_gate = 4
            _log(f"[4/6] Extraction parity and hygiene ({cfg.stage})...")
            ext_res = run_extraction(cfg, rocq_dir, build_dir)
            _log(f"  OK: {len(ext_res.extracted_sha256)} extracted files verified.")

            current_gate = 5
            _log(f"[5/6] OCaml compilation, interface check, and smoke test ({cfg.stage})...")
            ocaml_res = run_ocaml_check(cfg, rocq_dir, ext_res, tmp_compile)
            _log(f"  OK: OCaml compile + smoke passed (exported_ops={ocaml_res.exported_operations_count}).")

            current_gate = 6
            _log(f"[6/6] Negative witnesses and rocq_report.json ({cfg.stage})...")
            wit_res = run_witnesses(cfg, rocq_dir, assump_res)
            for note in wit_res.notes:
                _log(f"  NOTE: {note}")
            report = build_report(cfg, rocq_dir, hygiene_res, build_res, assump_res, ext_res, ocaml_res, wit_res)
            write_report(report_path, report)
            _log("  Wrote rocq_report.json successfully.")
            _log(f"VERIFY PASSED: {len(gate_names)}/{len(gate_names)} gates.")
            return 0
    except (GateError, Exception) as exc:
        gate_name = gate_names[current_gate - 1] if 1 <= current_gate <= len(gate_names) else "setup"
        if cfg.write_failure_report:
            write_failure_report(report_path, current_gate, gate_name)
        print(str(exc), file=sys.stderr, flush=True)
        print(f"VERIFY FAILED at gate {current_gate}/{len(gate_names)} ({gate_name}).", file=sys.stderr, flush=True)
        return 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run offline Rocq verification gates from stage.toml.")
    parser.add_argument(
        "--config",
        type=Path,
        default=Path("stage.toml"),
        help="Path to the stage's stage.toml file (default: ./stage.toml).",
    )
    parser.add_argument("--quiet", action="store_true", help="Suppress progress output on stdout.")
    args = parser.parse_args(argv)
    return run_stage(args.config, quiet=args.quiet)


if __name__ == "__main__":
    raise SystemExit(main())
