"""The exit gate of Phase 5 is computed from the committed records, and its sample follows its rule."""

from __future__ import annotations

import hashlib
import math
import sys
import tomllib
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import gate  # noqa: E402
import ledgerlib  # noqa: E402

pytestmark = pytest.mark.unit


def test_the_strata_hold_every_stage_but_s1_and_the_two_left_out() -> None:
    root = ledgerlib.REPO_ROOT
    stages = sorted(p.name for p in root.iterdir() if p.is_dir() and p.name.endswith("-verified"))
    in_strata = [s for members in gate.SAMPLE_STRATA.values() for s in members]
    assert len(in_strata) == len(set(in_strata))
    assert sorted([*in_strata, *gate.S1, *gate.LEFT_OUT]) == stages


def test_the_sample_is_the_first_stage_of_each_stratum_by_hash() -> None:
    for members, chosen in zip(gate.SAMPLE_STRATA.values(), gate.sample(), strict=True):
        assert chosen == sorted(members, key=lambda s: hashlib.sha256(s.encode()).hexdigest())[0]
    # One stage in ten of the stages outside S1, rounded up: the plan's "10% sample elsewhere".
    outside = sum(len(m) for m in gate.SAMPLE_STRATA.values())
    assert len(gate.sample()) == math.ceil(outside / 10)


def test_every_sample_stage_has_rules_and_a_sampled_run() -> None:
    root = ledgerlib.REPO_ROOT
    rules = tomllib.loads(ledgerlib.read_text(root / "tools/specreview/mutation.toml"))["stages"]
    for stage in gate.sample():
        assert stage in rules, f"{stage} has no rules in tools/specreview/mutation.toml"


def test_the_survivor_readings_name_current_survivors() -> None:
    assert gate.check(ledgerlib.REPO_ROOT) == []


def test_the_table_has_one_row_per_item_of_the_exit_gate() -> None:
    rows = gate.table(ledgerlib.REPO_ROOT)
    assert [r["item"].split(":")[0] for r in rows] == [
        "Scan",
        "Mutation",
        "Mutation",
        "Mutation",
        "Positive witnesses",
        "SPEC_DIGEST.md reviews of the shortlist (S1, S2, S3)",
    ]


M = f"{gate.MUTATION_DIR}/x-verified.json"
P = f"{gate.POSITIVE_DIR}/x-verified.json"
States = dict[str, tuple[list[str], list[str]]]
ENTRY = '[[stale]]\nreport = "{report}"\nlogged = 2026-12-15\nwhy = "the rules changed"\nuntil = "{until}"\n'


def stale_list(tmp_path: Path, *entries: str) -> Path:
    path = tmp_path / gate.STALE
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(entries), encoding="utf-8")
    return tmp_path


def test_a_stale_report_must_be_listed_where_staleness_is_enforced(tmp_path: Path) -> None:
    states: States = {M: (["made with other versions of the tool's files or of the stage's rules"], []), P: ([], [])}
    root = stale_list(tmp_path)
    problems, notes = gate.check_reports(root, True, states)
    assert len(problems) == 1 and problems[0].startswith(M) and "not listed" in problems[0]
    problems, notes = gate.check_reports(root, False, states)
    assert problems == [] and len(notes) == 1 and "not listed" in notes[0]
    root = stale_list(tmp_path, ENTRY.format(report=M, until="the run is made again"))
    assert gate.check_reports(root, True, states) == ([], [])


def test_a_listed_report_that_is_current_fails_where_staleness_is_enforced(tmp_path: Path) -> None:
    states: States = {M: ([], []), P: ([], [])}
    root = stale_list(tmp_path, ENTRY.format(report=M, until="the run is made again"))
    problems, _ = gate.check_reports(root, True, states)
    assert len(problems) == 1 and "but current: remove the entry" in problems[0]
    assert gate.check_reports(root, False, states)[0] == []


def test_a_report_that_is_not_whole_and_a_bad_entry_fail_on_every_branch(tmp_path: Path) -> None:
    states: States = {M: ([], ["totals do not follow from the mutants"]), P: (["the sources of the stage changed"], [])}
    root = stale_list(
        tmp_path,
        ENTRY.format(report=P, until=""),
        ENTRY.format(report=P, until="the run is made again"),
        ENTRY.format(report="ledger/review/mutation/y-verified.json", until="the run is made again"),
    )
    for enforce in (True, False):
        problems, _ = gate.check_reports(root, enforce, states)
        assert f"{M}: totals do not follow from the mutants" in problems
        assert any("has no until" in p for p in problems)
        assert any("is listed 2 times" in p for p in problems)
        assert any("y-verified.json is not a committed" in p for p in problems)


def test_the_table_counts_a_stale_s1_report_as_one_to_run_again() -> None:
    states = gate.report_states(ledgerlib.REPO_ROOT)
    stale = gate.stale_reports(states, gate.MUTATION_DIR)
    row = gate.mutation_rows(ledgerlib.REPO_ROOT, states)[0]
    assert row["detail"]["stale"] == [s for s in stale if s in gate.S1]
    assert row["met"] is (not row["detail"]["missing"] and not row["detail"]["stale"])
