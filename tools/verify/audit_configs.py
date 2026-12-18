#!/usr/bin/env python3
"""Audit all `<stage>/rocq/stage.toml` configurations against on-disk sources.

Checks every `stage.toml` against:
  - `ledger/stages.toml` coverage and explicitly documented standalone scripts
  - ASCII + LF file hygiene
  - on-disk `*.v` files in `<stage>/rocq/`
  - `<stage>/rocq/dune` sibling `*Verified` theory dependencies
  - `<stage>/rocq/extracted/` filenames and `Extract.v` / `ExtractDiff.v`
  - `<stage>/rocq/rocq_report.json` key-for-key schema and key order
  - existing `<stage>/rocq/verify.sh` (`ROCQ_FILES`, `FILE_MAX_CLASS`, shims) when not yet shimmed
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import sys
import tomllib
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[2]
_TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from verify.config import load_config  # noqa: E402

# Scripts intentionally kept standalone (not forced into the 6-gate extraction runner).
STANDALONE_SCRIPTS: dict[str, str] = {
    "hptmap-verified/verify.sh": (
        "Host-side two-container orchestrator driving both hptmap-rocq:local (including "
        "diff/hc_hptmap.{ml,mli}) and framac-dropin-src:local (differential harness + scaling "
        "microbenchmark), writing diff/rocq_report.json, diff/diff_report.json, and diff/bench_report.json."
    ),
    "ival-verified/cameleer/verify.sh": (
        "5-line Track A Why3/Cameleer shim invoking ival-verified/cameleer/run_verify.py (not Rocq)."
    ),
    "wp-why3-proofcheck/rocq/verify.sh": (
        "Wrapper invoking two Why3-realization sub-harnesses (realizations_int_mem and "
        "realizations_float_math) and merging their sub-reports into a Why3-obligation report."
    ),
    "aes128-case-study/rocq/verify.sh": (
        "Standalone 3-step proof-only case study (no OCaml extraction or shims; runs Audit.v "
        "via rocq compile and writes ../reports/rocq_report.json)."
    ),
    "p384-case-study/rocq/verify.sh": (
        "Standalone 3-step proof-only case study (no OCaml extraction or shims; runs Audit.v "
        "via rocq compile and writes ../reports/rocq_report.json)."
    ),
    "sha3-kdf-case-study/rocq/verify.sh": (
        "Standalone proof-only case study (no OCaml extraction or shims; runs Audit.v "
        "via rocq compile and writes ../reports/rocq_report.json)."
    ),
    "mlkem1024-case-study/rocq/verify.sh": (
        "Standalone proof-only case study composing Sha3KdfVerified (no OCaml extraction or shims; "
        "runs Audit.v via rocq compile and writes ../reports/rocq_report.json)."
    ),
    "ecgdsa-case-study/rocq/verify.sh": (
        "Standalone proof-only case study (no OCaml extraction or shims; runs Audit.v "
        "via rocq compile and writes ../reports/rocq_report.json)."
    ),
}

_THEORY_NAME_RE = re.compile(r"\(name\s+(\w+)\)")
_THEORIES_RE = re.compile(r"\(theories\s+([^)]+)\)")


def _theory_to_dir(root: Path) -> dict[str, str]:
    mapping: dict[str, str] = {}
    for dune in sorted(root.glob("*/rocq/dune")):
        m = _THEORY_NAME_RE.search(dune.read_text(encoding="utf-8"))
        if m:
            mapping[m.group(1)] = dune.parts[-3]
    return mapping


def _transitive_dune_siblings(root: Path, stage: str, theories: dict[str, str]) -> set[str]:
    seen: set[str] = set()
    todo = [stage]
    while todo:
        cur = todo.pop()
        dune = root / cur / "rocq" / "dune"
        if not dune.is_file():
            continue
        m = _THEORIES_RE.search(dune.read_text(encoding="utf-8"))
        if not m:
            continue
        for tname in m.group(1).split():
            dep_dir = theories.get(tname)
            if dep_dir and dep_dir != stage and dep_dir not in seen:
                seen.add(dep_dir)
                todo.append(dep_dir)
    return seen


def audit_stage(root: Path, stage: str, theories: dict[str, str]) -> list[str]:
    """Return a list of audit errors for `<stage>/rocq/stage.toml` (empty if clean)."""
    errors: list[str] = []
    rocq_dir = root / stage / "rocq"
    toml_path = rocq_dir / "stage.toml"

    if not toml_path.is_file():
        return [f"{stage}: missing {toml_path.relative_to(root).as_posix()}"]

    raw = toml_path.read_bytes()
    if b"\r" in raw:
        errors.append(f"{stage}: stage.toml contains CR bytes (must be LF)")
    if any(b > 127 for b in raw):
        errors.append(f"{stage}: stage.toml contains non-ASCII bytes")

    try:
        cfg = load_config(toml_path)
    except Exception as exc:
        return errors + [f"{stage}: failed to parse stage.toml: {exc}"]

    if cfg.stage != stage:
        errors.append(f"{stage}: stage.name={cfg.stage!r} does not match directory name {stage!r}")

    # 1. Exact .v file parity
    on_disk_v = sorted(p.name for p in rocq_dir.glob("*.v"))
    if sorted(cfg.rocq_files) != on_disk_v:
        errors.append(f"{stage}: rocq_files {sorted(cfg.rocq_files)} != on-disk *.v {on_disk_v}")

    # 2. Dune sibling theory dependencies
    needed_sibs = _transitive_dune_siblings(root, stage, theories)
    configured_sibs = {Path(d.dir).parts[-2] for d in cfg.build.deps if len(Path(d.dir).parts) >= 2}
    missing_sibs = sorted(needed_sibs - configured_sibs)
    if missing_sibs:
        errors.append(f"{stage}: build.deps missing transitive dune sibling(s): {missing_sibs}")
    if cfg.build.deps and not cfg.build.stage_subdir:
        errors.append(f"{stage}: build.deps is non-empty but build.stage_subdir is empty")

    # 3. Extracted module parity
    ext_dir = rocq_dir / "extracted"
    if not ext_dir.is_dir():
        errors.append(f"{stage}: missing extracted/ directory")
    else:
        on_disk_ext = sorted(p.name for p in ext_dir.iterdir() if p.is_file())
        mods = [cfg.extraction.core_module] + ([cfg.extraction.diff_module] if cfg.extraction.diff_module else [])
        expected_ext = sorted(f"{m}.{ext}" for m in mods for ext in ("ml", "mli"))
        if on_disk_ext != expected_ext:
            errors.append(f"{stage}: extracted/ files {on_disk_ext} != configured {expected_ext}")
    if (rocq_dir / "ExtractDiff.v").is_file() and not cfg.extraction.diff_module:
        errors.append(f"{stage}: ExtractDiff.v exists but extraction.diff_module is empty")

    # 4. Shims parity
    for shim in cfg.hygiene.shims:
        if not (rocq_dir / shim).is_file():
            errors.append(f"{stage}: configured shim {shim} missing on disk")
    for dead in cfg.hygiene.forbidden_shims:
        if (rocq_dir / dead).exists():
            errors.append(f"{stage}: forbidden shim {dead} exists on disk")

    # 5. OCaml compile commands
    if not cfg.ocaml.compile_commands:
        errors.append(f"{stage}: ocaml.compile_commands is empty")
    for cmd in cfg.ocaml.compile_commands:
        if not cmd or "=" in cmd[0] or "$(" in cmd[0]:
            errors.append(f"{stage}: invalid shell syntax in ocaml.compile_commands: {cmd}")
        for tok in cmd:
            stripped_tok = tok.replace("${OCAML_INC}", "")
            if "$" in stripped_tok:
                errors.append(f"{stage}: unexpanded shell variable in ocaml.compile_commands: {tok!r}")
    if not (
        cfg.ocaml.sig_check_ml or cfg.ocaml.smoke_ml or cfg.ocaml.check_sig_block_in_file or cfg.ocaml.sig_check_file
    ):
        errors.append(f"{stage}: no sig_check_ml, smoke_ml, sig_check_file, or check_sig_block_in_file configured")

    # 6. Committed rocq_report.json key-order parity
    rep_path = rocq_dir / "rocq_report.json"
    if rep_path.is_file():
        rep = json.loads(rep_path.read_text(encoding="utf-8"))
        if list(cfg.report.key_order) != list(rep.keys()):
            errors.append(
                f"{stage}: report.key_order differs from committed rocq_report.json keys "
                f"(missing={sorted(set(rep) - set(cfg.report.key_order))}, "
                f"extra={sorted(set(cfg.report.key_order) - set(rep))})"
            )

    # 7. Cross-check legacy verify.sh (if not yet replaced by thin shim)
    verify_sh = rocq_dir / "verify.sh"
    if verify_sh.is_file():
        vtxt = verify_sh.read_text(encoding="utf-8")
        if "tools/verify/run_verify.py" not in vtxt:
            m_rf = re.search(r"ROCQ_FILES=\((.*?)\)", vtxt, re.S)
            if m_rf:
                sh_files = [t.strip().strip('"').strip("'") for t in m_rf.group(1).split() if t.strip().endswith(".v")]
                if sh_files and list(cfg.rocq_files) != sh_files:
                    errors.append(f"{stage}: rocq_files order differs from verify.sh ROCQ_FILES")
            m_fmc = re.search(r"FILE_MAX_CLASS\s*=\s*(\{.*?\})", vtxt, re.S)
            if m_fmc:
                try:
                    sh_fmc = ast.literal_eval(m_fmc.group(1))
                    if isinstance(sh_fmc, dict) and cfg.assumptions.file_max_class != sh_fmc:
                        errors.append(f"{stage}: file_max_class differs from verify.sh FILE_MAX_CLASS")
                except Exception:
                    pass
            m_wp = re.search(r"""log_lines\[i\]\.startswith\((?:'([^']+)'|"([^"]+)")\)""", vtxt)
            if m_wp:
                sh_wp = m_wp.group(1) or m_wp.group(2)
                if cfg.build.warning_prefix != sh_wp:
                    errors.append(f"{stage}: build.warning_prefix={cfg.build.warning_prefix!r} != verify.sh {sh_wp!r}")

    return errors


def audit_all(root: Path) -> tuple[list[str], list[str]]:
    """Audit all registered stages and companions. Returns (covered_stages, errors)."""
    errors: list[str] = []
    theories = _theory_to_dir(root)

    stages_toml = tomllib.loads((root / "ledger" / "stages.toml").read_text(encoding="utf-8"))
    registered = [str(s["dir"]) for s in stages_toml["stage"]]

    # Every verify.sh in the repo must be either covered by a stage.toml or in STANDALONE_SCRIPTS.
    all_verify = sorted(p.relative_to(root).as_posix() for p in root.rglob("verify.sh"))
    covered_stages: list[str] = []
    for rel in all_verify:
        if rel in STANDALONE_SCRIPTS:
            continue
        parts = rel.split("/")
        if len(parts) == 3 and parts[1] == "rocq" and parts[2] == "verify.sh":
            covered_stages.append(parts[0])
        else:
            errors.append(f"Uncategorized verify.sh script: {rel}")

    for reg in registered:
        if f"{reg}/verify.sh" in STANDALONE_SCRIPTS:
            continue
        if reg not in covered_stages:
            errors.append(f"Registered stage {reg} has neither rocq/stage.toml nor standalone entry")

    for standalone in STANDALONE_SCRIPTS:
        if not (root / standalone).is_file():
            errors.append(f"Standalone script listed in STANDALONE_SCRIPTS does not exist: {standalone}")

    for stage in sorted(covered_stages):
        errors.extend(audit_stage(root, stage, theories))

    return sorted(covered_stages), errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit all per-stage stage.toml files.")
    parser.add_argument("--root", type=Path, default=_REPO_ROOT, help="Repository root directory.")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary.")
    args = parser.parse_args(argv)

    covered, errors = audit_all(args.root.resolve())
    if args.json:
        print(
            json.dumps(
                {
                    "covered_count": len(covered),
                    "covered_stages": covered,
                    "standalone_scripts": STANDALONE_SCRIPTS,
                    "error_count": len(errors),
                    "errors": errors,
                },
                indent=2,
            )
        )
    else:
        print(
            f"Audited {len(covered)} stage.toml configs ({len(STANDALONE_SCRIPTS)} standalone scripts accounted for)."
        )
        for err in errors:
            print(f"  ERROR: {err}", file=sys.stderr)
        if not errors:
            print("AUDIT PASSED: 0 errors.")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
