"""The positive-witness search reads its runs as it says, and its committed reports are current."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ledger"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import gate  # noqa: E402
import ledgerlib  # noqa: E402
import positive  # noqa: E402
import testing  # noqa: E402

pytestmark = pytest.mark.unit

MARK = "SPECREVIEW-BEGIN positive {name} {n} SPECREVIEW-END"


def test_a_pool_is_one_file_or_a_list_in_order() -> None:
    assert positive.pools_of({"pool": "IvalPool"}) == ["IvalPool"]
    assert positive.pools_of({"pool": ["IvalPool", "FvalPool"]}) == ["IvalPool", "FvalPool"]
    assert positive.pools_of({}) == []


def test_the_top_level_rule_chooses_the_statements() -> None:
    assert positive.is_top_level("M.add_sound", {})
    assert positive.is_top_level("add_Sound", {"top_level": "sound"})
    assert not positive.is_top_level("M.add_wf", {})
    assert not positive.is_top_level("M.unsound_case.add_wf", {})
    assert positive.is_top_level("M.add_wf", {"top_level": "audited"})


def test_a_run_is_read_from_its_marks_and_exit_code() -> None:
    log = MARK.format(name="f_sound", n=2)
    assert positive.read_result("f_sound", log, 0, 3) == {"outcome": "found", "premises": 2, "seconds": 3}
    assert positive.read_result("f_sound", MARK.format(name="f_sound", n=0), 0, 1)["outcome"] == "no premise"
    missing = log + "\nSPECREVIEW-NOVALUES Short.int SPECREVIEW-END\nSPECREVIEW-STATED\nError: no values"
    row = positive.read_result("f_sound", missing, 1, 9)
    assert row["outcome"] == "not found" and row["types_without_values"] == ["Short.int"]
    assert positive.read_result("f_sound", log, 124, 60)["outcome"] == "timeout"
    # A crash after the search began (an allocation failure ends with 134) is not a search that gave up.
    crash = log + "\nSPECREVIEW-STATED\nFatal error: allocation failure during minor GC"
    assert positive.read_result("f_sound", crash, 134, 25)["outcome"] == "error"
    assert positive.read_result("f_sound", log + "\nError: syntax", 1, 2)["outcome"] == "error"
    # A mark of another statement, or none, is not a reading of this one.
    assert positive.read_result("g_sound", log, 0, 1)["outcome"] == "unsupported"
    assert positive.read_result("f_sound", "Error", 1, 1)["outcome"] == "unsupported"


def test_the_totals_count_the_top_level_statements_without_a_witness() -> None:
    rows = [
        {"statement": "a_sound", "top_level": True, "outcome": "found"},
        {"statement": "b_sound", "top_level": True, "outcome": "not found", "types_without_values": ["T"]},
        {"statement": "c_wf", "top_level": False, "outcome": "not found", "types_without_values": ["U"]},
        {"statement": "d_sound", "top_level": True, "outcome": "no premise"},
    ]
    totals = positive.totals_of(rows)
    assert totals["statements"] == 4 and totals["top_level"] == 3
    assert totals["top_level_with_premises_and_no_witness"] == ["b_sound"]
    assert totals["types_without_values"] == {"T": 1}


def test_every_s1_stage_has_rules_and_its_pool_files_exist() -> None:
    root = ledgerlib.REPO_ROOT
    stages = positive.load_config(root)["stages"]
    for stage in gate.S1:
        if stage not in stages:
            continue
        rules = positive.rules_of(root, stage)
        for pool in positive.pools_of(rules):
            assert (root / positive.SAT_DIR / f"{pool}.v").is_file(), f"{stage}: no {pool}.v"
        assert rules.get("values_from"), f"{stage}: say where the pool's values come from"


def test_the_committed_reports_are_whole_and_each_stale_one_is_listed() -> None:
    """As for the mutation reports: `positive.py --check` stays strict, the gate splits whole from current."""
    problems, _ = gate.check_reports(ledgerlib.REPO_ROOT, testing.enforced_here())
    assert [p for p in problems if gate.POSITIVE_DIR in p] == []
