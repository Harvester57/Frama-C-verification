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

FOLLOWUPS = "ledger/review/followups.toml"
DECISIONS = "ledger/review/decisions.toml"
SCAN = "ledger/review/scan.json"


def test_each_source_fix_is_named_by_one_pending_decision_on_a_current_finding() -> None:
    root = ledgerlib.REPO_ROOT
    fixes = {entry["id"]: entry for entry in tomllib.loads(ledgerlib.read_text(root / FOLLOWUPS)).get("source_fix", [])}
    decisions = tomllib.loads(ledgerlib.read_text(root / DECISIONS))["decision"]
    pending = [d for d in decisions if d["resolution"] == "fix_pending"]
    # One decision per follow-up and one follow-up per decision: when the source is fixed, both go.
    assert sorted(d["followup"] for d in pending) == sorted(fixes)
    found = json.loads(ledgerlib.read_text(root / SCAN))["stages"]
    for decision in pending:
        fix = fixes[decision["followup"]]
        assert fix["what"].strip() and fix["change"].strip() and fix["closes_when"].strip()
        assert (fix["stage"], fix["file"], fix["statement"], fix["scan_kind"]) == (
            decision["stage"],
            decision["file"],
            decision["name"],
            decision["kind"],
        )
        hits = found[decision["stage"]]["hits"]
        assert any(
            (h["kind"], h["file"], h["name"]) == (decision["kind"], decision["file"], decision["name"]) for h in hits
        ), f"{fix['id']}: the scan no longer reports it; remove the decision and the follow-up"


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
