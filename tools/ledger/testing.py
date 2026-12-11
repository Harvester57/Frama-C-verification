"""Shared assertion for tests: the committed ledger and the generated document blocks are current.

A test that used to pin a figure of a public document calls `assert_docs_in_sync()` instead, so
the figure is checked against its source rather than against a literal typed into the test.
"""

from __future__ import annotations

import os
import subprocess

import ledgerlib
import render_docs


def enforced_here() -> bool:
    """Generated blocks live in root files, which change only on `main` (AGENTS.md, Section 5) and on
    `align/*` branches. A feature branch that changes a ledger input cannot refresh them, so the
    freshness check runs only where it can be satisfied; the merge to `main` refreshes and checks."""
    if os.environ.get("LEDGER_ENFORCE") in ("0", "1"):
        return os.environ["LEDGER_ENFORCE"] == "1"
    branch = os.environ.get("GITHUB_HEAD_REF") or os.environ.get("GITHUB_REF_NAME")
    if not branch:
        out = subprocess.run(
            ["git", "-C", str(ledgerlib.REPO_ROOT), "rev-parse", "--abbrev-ref", "HEAD"], capture_output=True, text=True
        )
        branch = out.stdout.strip()
    return branch == "main" or branch.startswith("align/")


def assert_docs_in_sync() -> None:
    stale = ledgerlib.stale_files()
    assert not stale, f"ledger out of date (run tools/ledger/build_ledger.py): {stale}"
    out_of_date = render_docs.out_of_date()
    assert not out_of_date, f"generated blocks out of date (run tools/ledger/render_docs.py): {out_of_date}"
