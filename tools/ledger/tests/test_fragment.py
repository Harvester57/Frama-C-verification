"""The defect fragment a stage's script writes into its report, and how the ledger reads it."""

from __future__ import annotations

import json
from typing import Any

import defects
import fragment
import pytest


def _report(rows: list[dict[str, Any]]) -> dict[str, Any]:
    return {"live_defects": [{"id": "from_the_adapter"}], fragment.KEY: rows}


@pytest.mark.unit
def test_a_fragment_is_read_in_place_of_the_lists_of_the_report() -> None:
    rows = [{"id": "bug_a", "issue": 7, "reproduced": True}]
    assert defects.defect_lists(_report(rows), {}, "s") == [(fragment.KEY, rows)]


@pytest.mark.unit
@pytest.mark.parametrize("rule", [{"lists": ["live_defects"]}, {"id": "name"}])
def test_an_adapter_rule_beside_a_fragment_is_refused(rule: dict[str, Any]) -> None:
    with pytest.raises(SystemExit, match="drop the `lists` and `id` rules"):
        defects.defect_lists(_report([{"id": "bug_a"}]), rule, "s")


@pytest.mark.unit
@pytest.mark.parametrize(
    ("rows", "problem"),
    [
        ([{"id": "bug_a", "evidence_state": "met"}], "unexpected `evidence_state`"),
        ([{"id": "bug_a", "issue": True}], "bool is not"),
        ([{"id": "bug_a", "issue": 0}], "below 1"),
        ([{"issue": 7}], "no `id`"),
        ([{"id": "bug_a"}, {"id": "bug_a"}], "`bug_a` is given twice"),
        ([{"id": "bug_a", "reproducers": [{"cwd": "x"}]}], "no `cmd`"),
        ({"bug_a": {}}, "dict is not"),
    ],
)
def test_a_fragment_that_does_not_fit_its_schema_is_refused(rows: Any, problem: str) -> None:
    assert any(problem in found for found in fragment.check(rows, fragment.load_schema()))
    with pytest.raises(SystemExit, match="does not fit"):
        defects.defect_lists({fragment.KEY: rows}, {}, "s")


@pytest.mark.unit
def test_the_fragment_allows_only_names_the_ledger_reads() -> None:
    """A key the schema allowed and `record_of` ignored would be a field a stage writes for nothing."""
    allowed = set(fragment.load_schema()["items"]["properties"])
    read = {
        *defects.ID_FIELDS, *defects.ISSUE_FIELDS, *defects.TITLE_FIELDS, *defects.SITE_FIELDS,
        *defects.LABEL_FIELDS, *defects.REPRODUCER_FIELDS, *defects.CONTROL_FIELDS,
    }  # fmt: skip
    unread = {
        name
        for name in allowed
        if name not in read and not (defects.REPRODUCED.match(name) or defects.CONTROLS.match(name))
    }
    assert unread == set()


@pytest.mark.unit
def test_every_fragment_in_the_tree_fits_its_schema() -> None:
    assert fragment.main([]) == 0


@pytest.mark.unit
def test_every_stage_with_a_fragment_step_wrote_its_fragment() -> None:
    # A report written by a script whose step did not run would be read through the conventional lists,
    # or not at all where a `lists` rule was dropped for the fragment.
    # A replay that does not pass brings no report back, so the committed report of such a stage was not
    # written by the edited script: it is read as before until a replay of the script passes.
    root = defects.ledgerlib.REPO_ROOT
    replayed = json.loads((root / "ledger/replay.json").read_text(encoding="utf-8"))["differential"]
    steps = sorted(root.glob("*-verified/diff/ledger_defects.py"))
    assert steps
    for step in steps:
        stage = step.parent.parent.name
        assert "ledger_defects.py" in (step.parent / "run_diff.sh").read_text(encoding="utf-8"), step
        if replayed.get(stage, {}).get("status") != "passed":
            continue
        report = json.loads((step.parent / "diff_report.json").read_text(encoding="utf-8"))
        assert fragment.KEY in report, stage
