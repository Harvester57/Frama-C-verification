"""The defect fragment a stage's script writes into its report, and how the ledger reads it."""

from __future__ import annotations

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
        name for name in allowed if name not in read and not (defects.REPRODUCED.match(name) or defects.CONTROLS.match(name))
    }
    assert unread == set()


@pytest.mark.unit
def test_every_fragment_in_the_tree_fits_its_schema() -> None:
    assert fragment.main([]) == 0
