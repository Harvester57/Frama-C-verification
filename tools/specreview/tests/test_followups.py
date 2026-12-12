"""The follow-ups of the specification review name survivors of the committed reports."""

from __future__ import annotations

import json
import sys
import tomllib
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
import ledgerlib  # noqa: E402

pytestmark = pytest.mark.unit

FOLLOWUPS = "ledger/specreview/followups.toml"


def test_each_followup_names_survivors_of_a_committed_report() -> None:
    root = ledgerlib.REPO_ROOT
    entries = tomllib.loads(ledgerlib.read_text(root / FOLLOWUPS))["followup"]
    names = [entry["id"] for entry in entries]
    assert len(names) == len(set(names))
    for entry in entries:
        assert entry["what"].strip() and entry["closes_when"].strip()
        report = json.loads(ledgerlib.read_text(root / entry["report"]))
        assert report["stage"] == entry["stage"]
        rows = {row["id"]: row for row in report["mutants"]}
        for mutant in entry["survivors"]:
            assert mutant in rows, f"{entry['id']}: {mutant} is not a mutant of {entry['report']}"
            # A mutant that is killed closes the follow-up: remove the entry with the change that kills it.
            assert rows[mutant]["outcome"] == "survived", f"{entry['id']}: {mutant} is {rows[mutant]['outcome']}"
            assert rows[mutant]["definition"] == entry["definition"].rpartition(".")[2]
