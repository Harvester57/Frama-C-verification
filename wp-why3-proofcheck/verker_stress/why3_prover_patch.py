"""Idempotent Why3 1.8.2 prover-detection patch helper for Z3 5.x.

Why3 1.8.2 recognizes Z3 only up to 4.13.x in ``provers-detection-data.conf``.
Adapted from ``evdenis/verker`` CI, this helper adds ``^5\\.[0-9]+\\.[0-9]+$``
next to the ``^4\\.13\\.[0-9]+$`` anchor, failing closed if the expected layout
anchor is absent.
"""

from __future__ import annotations

import argparse
from pathlib import Path

Z3_413_ANCHOR = 'version_ok  = "^4\\.13\\.[0-9]+$"'
Z3_5X_LINE = 'version_ok  = "^5\\.[0-9]+\\.[0-9]+$"'


def patch_why3_z3_5x_conf(conf_text: str) -> tuple[str, int]:
    """Insert Why3 Z3 5.x version_ok pattern idempotently.

    Returns ``(updated_text, sections_patched)``.
    Raises ``ValueError`` if the expected Why3 1.8.2 Z3 4.13 anchor is missing.
    """
    if Z3_413_ANCHOR not in conf_text:
        raise ValueError("Why3 Z3 4.13 anchor missing from provers-detection-data.conf")
    if Z3_5X_LINE in conf_text:
        return conf_text, 0
    updated = conf_text.replace(Z3_413_ANCHOR, f"{Z3_5X_LINE}\n{Z3_413_ANCHOR}")
    return updated, updated.count(Z3_5X_LINE)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Patch Why3 1.8.2 provers-detection-data.conf to accept Z3 5.x.")
    parser.add_argument("conf_path", type=Path, help="Path to share/why3/provers-detection-data.conf")
    parser.add_argument("--check", action="store_true", help="Exit non-zero if patch is not yet applied")
    args = parser.parse_args(argv)

    original = args.conf_path.read_text(encoding="utf-8")
    updated, count = patch_why3_z3_5x_conf(original)
    if args.check:
        if count > 0:
            print(f"[why3-patch] NOT APPLIED: would patch {count} section(s) in {args.conf_path}")
            return 1
        print(f"[why3-patch] OK: Z3 5.x already accepted in {args.conf_path}")
        return 0
    if count > 0:
        args.conf_path.write_bytes(updated.encode("utf-8"))
        print(f"[why3-patch] Patched {count} section(s) in {args.conf_path}")
    else:
        print(f"[why3-patch] Already patched: {args.conf_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
