#!/usr/bin/env python3
"""Offline composition, hygiene, and reproducer-pair helper for
dropin-integration/pipeline_compat_v18_patch/ (Layer 23).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

SUBPATCHES: tuple[str, ...] = (
    "cil_acsl_v18",
    "wp_soundness_v18",
    "eacsl_runtime_v18",
    "libc_soundness_v18",
)

EMOJI_RE = re.compile("[" + chr(0x1F000) + "-" + chr(0x1FAFF) + chr(0x2600) + "-" + chr(0x27BF) + "]")

BUCKET_2_3_PAIRS: tuple[dict[str, Any], ...] = (
    {
        "patch_id": "56",
        "subsystem": "cil_acsl",
        "reproducers": ("reproducers/cil_acsl/56_float_cast_exact.c",),
        "control": "reproducers/cil_acsl/ctl_56_float_cast_exact.c",
        "summary": "Cil.isExactFloat checks single-precision exactness before dropping (float) cast",
    },
    {
        "patch_id": "57",
        "subsystem": "cil_acsl",
        "reproducers": ("reproducers/cil_acsl/57_bool_cast_logic.c",),
        "control": "reproducers/cil_acsl/ctl_57_bool_cast_logic.c",
        "summary": "Cil.fitsInInt and truncateInteger64 enforce IBool {0,1} semantics",
    },
    {
        "patch_id": "59",
        "subsystem": "cil_acsl",
        "reproducers": (
            "reproducers/cil_acsl/59_acsl_hex_octal_escapes.c",
            "reproducers/cil_acsl/59_acsl_oct_overflow.c",
        ),
        "control": "reproducers/cil_acsl/ctl_59_acsl_hex_octal_escapes.c",
        "summary": "ACSL hex/octal escapes and wide-character truncation",
    },
    {
        "patch_id": "19",
        "subsystem": "wp",
        "reproducers": ("reproducers/wp/bug_19_probe_frame.c",),
        "control": "reproducers/wp/ctl_19_probe_frame.c",
        "summary": "cfgWP.probe_vc preserves frame equalities in vc.vars",
    },
    {
        "patch_id": "64",
        "subsystem": "wp",
        "reproducers": ("reproducers/wp/bug_64_void_size.c",),
        "control": "reproducers/wp/ctl_64_void_size.c",
        "summary": "WP sizes TVoid/TFun objects as char/ptr and omits variable function sizeof",
    },
    {
        "patch_id": "65",
        "subsystem": "wp",
        "reproducers": ("reproducers/wp/bug_65_truncate_const.c",),
        "control": "reproducers/wp/ctl_65_truncate_const.c",
        "summary": "Cmath.builtin_truncate evaluates floor/ceil/truncate with exact Zarith",
    },
    {
        "patch_id": "66",
        "subsystem": "wp",
        "reproducers": ("reproducers/wp/bug_66_empty_range.c",),
        "control": "reproducers/wp/ctl_66_empty_range.c",
        "summary": "Vset/Cvalues guard range addition/subtraction and shifts on non-emptiness",
    },
    {
        "patch_id": "67",
        "subsystem": "wp",
        "reproducers": ("reproducers/wp/bug_67_double_rounding.c",),
        "control": "reproducers/wp/ctl_67_double_rounding.c",
        "summary": "Cfloat.qmake single-rounds rationals to float32",
    },
    {
        "patch_id": "68",
        "subsystem": "wp",
        "reproducers": ("reproducers/wp/bug_68_non_finite_float.c",),
        "control": "reproducers/wp/ctl_68_non_finite_float.c",
        "summary": "Cfloat rejects non-finite floating-point constants cleanly",
    },
    {
        "patch_id": "95",
        "subsystem": "wp",
        "reproducers": ("reproducers/wp/bug_95_dangling_pred.c",),
        "control": "reproducers/wp/ctl_95_dangling_pred.c",
        "summary": "LogicCompiler compiles predicate definitions with NoPolarity and propagates ERR",
    },
    {
        "patch_id": "43",
        "subsystem": "eacsl",
        "reproducers": (
            "reproducers/eacsl/bug_43_real_const_exponent.c",
            "reproducers/eacsl/bug_43_real_const_long_double_suffix.c",
        ),
        "control": "reproducers/eacsl/ctrl_43_real_const_decimal.c",
        "summary": "Gmp.Q.normalize_str parses exponent/hex real constants and rejects 0.1L cleanly",
    },
    {
        "patch_id": "52",
        "subsystem": "eacsl",
        "reproducers": (
            "reproducers/eacsl/bug_52_rational_cast_double_rounding.c",
            "reproducers/eacsl/bug_52_rational_cast_truncation.c",
        ),
        "control": "reproducers/eacsl/ctrl_52_rational_cast_exact.c",
        "summary": "Gmp.Q.add_cast uses mpq_get_f/mpq_get_d for single nearest-even rounding",
    },
    {
        "patch_id": "44",
        "subsystem": "libc",
        "reproducers": ("reproducers/libc/bug_44_strlcat.c",),
        "control": "reproducers/libc/ctl_44_strlcat.c",
        "summary": "share/libc/string.h strlcat ensures/assigns/separation contract",
    },
    {
        "patch_id": "72",
        "subsystem": "libc",
        "reproducers": ("reproducers/libc/bug_72_pclose.c",),
        "control": "reproducers/libc/ctl_72_pclose.c",
        "summary": "share/libc/stdio.h pclose ghost pipe state tracking",
    },
    {
        "patch_id": "93",
        "subsystem": "libc",
        "reproducers": ("reproducers/libc/bug_93_realpath.c",),
        "control": "reproducers/libc/ctl_93_realpath.c",
        "summary": "share/libc/stdlib.h realpath non-overlapping behaviors and assigns",
    },
    {
        "patch_id": "96",
        "subsystem": "libc",
        "reproducers": ("reproducers/libc/bug_96_freopen.c",),
        "control": "reproducers/libc/ctl_96_freopen.c",
        "summary": "share/libc/stdio.h freopen/fdopen assigns and return contract",
    },
    {
        "patch_id": "97",
        "subsystem": "libc",
        "reproducers": ("reproducers/libc/bug_97_iconv.c",),
        "control": "reproducers/libc/ctl_97_iconv.c",
        "summary": "share/libc/iconv.h \\from, \\result, and buffer assigns",
    },
    {
        "patch_id": "101",
        "subsystem": "libc",
        "reproducers": ("reproducers/libc/bug_101_format_length.c",),
        "control": "reproducers/libc/ctl_101_format_length.c",
        "summary": "share/libc/stdio.h format_length reads clause",
    },
    {
        "patch_id": "102",
        "subsystem": "libc",
        "reproducers": ("reproducers/libc/bug_102_wformat_length.c",),
        "control": "reproducers/libc/ctl_102_wformat_length.c",
        "summary": "share/libc/wchar.h wformat_length reads clause",
    },
)


def parse_patch_targets(patch_path: pathlib.Path) -> list[str]:
    """Return sorted unique b/... paths modified by a unified diff patch."""
    targets: set[str] = set()
    for line in patch_path.read_text(encoding="utf-8").splitlines():
        if line.startswith("+++ b/"):
            targets.add(line[len("+++ b/") :].strip())
    return sorted(targets)


def check_composition(repo_root: pathlib.Path) -> dict[str, Any]:
    """Audit Layer 23 sub-patch disjointness, reproducer/control pairs, and text hygiene."""
    layer_dir = repo_root / "dropin-integration" / "pipeline_compat_v18_patch"
    errors: list[str] = []

    seen_files: dict[str, str] = {}
    subpatch_summary: dict[str, list[str]] = {}
    for sub in SUBPATCHES:
        p = layer_dir / f"{sub}.patch"
        if not p.is_file():
            errors.append(f"missing patch: {p}")
            continue
        targets = parse_patch_targets(p)
        subpatch_summary[sub] = targets
        for target in targets:
            if target in seen_files:
                errors.append(f"overlapping target {target} between {seen_files[target]} and {sub}")
            seen_files[target] = sub

    for pair in BUCKET_2_3_PAIRS:
        for rel in pair["reproducers"]:
            if not (layer_dir / rel).is_file():
                errors.append(f"missing reproducer for #{pair['patch_id']}: {rel}")
        if not (layer_dir / pair["control"]).is_file():
            errors.append(f"missing control for #{pair['patch_id']}: {pair['control']}")

    for p in layer_dir.rglob("*"):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        raw = p.read_bytes()
        if b"\r\n" in raw:
            errors.append(f"CRLF line endings in {p.relative_to(layer_dir)}")
        text = raw.decode("utf-8")
        if EMOJI_RE.search(text):
            errors.append(f"emoji found in {p.relative_to(layer_dir)}")

    return {
        "layer": 23,
        "name": "pipeline_compat_v18_patch",
        "passed": len(errors) == 0,
        "subpatch_count": len(SUBPATCHES),
        "target_file_count": len(seen_files),
        "bucket_2_3_pair_count": len(BUCKET_2_3_PAIRS),
        "subpatches": subpatch_summary,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Layer 23 (pipeline_compat_v18_patch) audit helper")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p_comp = sub.add_parser("check-composition", help="Audit Layer 23 composition, pairs, and hygiene")
    p_comp.add_argument("--repo", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parents[2])
    p_list = sub.add_parser("list-pairs", help="Print the 19 Bucket 2+3 reproducer/control pairs as JSON")
    p_list.add_argument("--repo", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parents[2])
    args = parser.parse_args(argv)

    if args.cmd == "check-composition":
        res = check_composition(args.repo.resolve())
        print(json.dumps(res, indent=2))
        return 0 if res["passed"] else 1
    if args.cmd == "list-pairs":
        print(json.dumps(list(BUCKET_2_3_PAIRS), indent=2))
        return 0
    return 2


if __name__ == "__main__":
    sys.exit(main())
