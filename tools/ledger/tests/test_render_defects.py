"""The evidence section of the defect catalog and of the README says what the ledger files say."""

from __future__ import annotations

import json
import re
import sys
import tomllib
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import defects
import ledgerlib
import render_defects
import render_docs
from ledgerlib import REPO_ROOT

ROW = re.compile(
    r"^\| `([^`|]+)` \| (none|\[#\d+\]\([^)]*\)(?: \(cited as \[#\d+\]\([^)]*\), closed as a duplicate\))?) \| "
    r"([^|]*) \| (`cli`|`probe`|none) \| ([^|]+) \|$",
    re.M,
)


def _summary() -> dict[str, Any]:
    summary: dict[str, Any] = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger/summary.json"))["defects"]
    return summary


def _rows(stage: str) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = json.loads(ledgerlib.read_text(REPO_ROOT / f"ledger/defects/{stage}.json"))["defects"]
    return rows


@pytest.mark.unit
def test_every_row_of_the_ledger_is_listed_once_with_its_tier_its_state_and_its_issue() -> None:
    section = render_docs.render_blocks()[0]["docs/DEFECT_CATALOG.md"]["catalog-evidence"]
    summary = _summary()
    listed = ROW.findall(section)
    wanted = []
    for stage in ledgerlib.load_registry():
        if stage["dir"] in summary["stages_skipped"]:
            continue
        for row in _rows(stage["dir"]):
            issue = render_defects.issue_link(row["issue"]) if row["issue"] else "none"
            if "issue_closed_as_duplicate" in row:
                cited = render_defects.issue_link(row["issue_closed_as_duplicate"])
                issue += f" (cited as {cited}, closed as a duplicate)"
            tier = f"`{row['evidence_tier']}`" if row["evidence_tier"] else "none"
            wanted.append((row["id"], issue, tier, render_defects.STATE_WORDING[row["evidence_state"]]))
    assert [(name, issue, tier, state) for name, issue, _label, tier, state in listed] == wanted
    assert len(listed) == summary["totals"]["rows"]
    # A state the ledger can give and the section cannot word would be a row printed without what is on record.
    schema = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger/schema/defect.json"))
    assert set(schema["properties"]["evidence_state"]["enum"]) == set(render_defects.STATE_WORDING)


@pytest.mark.unit
def test_the_tier_counts_are_those_of_the_ledger_in_the_catalog_and_in_the_readme() -> None:
    blocks = render_docs.render_blocks()[0]
    tiers = _summary()["totals"]["evidence_tier"]
    cli, probe, none = tiers.get("cli", 0), tiers.get("probe", 0), tiers.get("None", 0)
    assert cli + probe + none == _summary()["totals"]["rows"]
    section = blocks["docs/DEFECT_CATALOG.md"]["catalog-evidence"]
    for tier, count in (("`cli`", cli), ("`probe`", probe), ("none", none)):
        assert re.search(rf"^\| {tier} \| [^|]+ \| `{count:,}` \|$", section, re.M), tier
    readme = blocks["README.md"]["defects"]
    for title, count in (("Tier `cli`", cli), ("Tier `probe`", probe), ("No tier", none)):
        assert f"| {title} | `{count:,}` |" in readme, title
    # The word is kept for the one tier the ledger counts as such, and it is said once.
    assert section.count("confirmed") == 1 and "confirmed" not in readme


@pytest.mark.unit
def test_the_two_records_of_a_row_are_counted_apart_and_the_issues_of_no_row_are_all_listed() -> None:
    section = render_docs.render_blocks()[0]["docs/DEFECT_CATALOG.md"]["catalog-evidence"]
    summary = _summary()
    rows = [row for stage in summary["by_stage"] for row in _rows(stage)]
    by_ledger = sum(1 for row in rows if row["executed_run"])
    by_script = sum(1 for row in rows if row["stage_script_calls"])
    neither = sum(1 for row in rows if not row["executed_run"] and not row["stage_script_calls"])
    kinds = summary["totals"]["rows_by_record_of_a_run"]
    assert (by_ledger, by_script) == (
        kinds["a_command_line_run_by_the_ledger"],
        kinds["a_call_of_the_stage_script_given_to_the_row"],
    )
    for wording, count in (("A command line run by the ledger", by_ledger), ("A call of `frama-c`", by_script)):
        assert re.search(rf"^\| {re.escape(wording)}[^|]*\| `{count:,}` \|$", section, re.M), wording
    assert f"| Neither of the two | `{neither:,}` |" in section
    # A row with both records is one row: the figure for "a row with a record of its own" is not the sum.
    both = sum(1 for row in rows if row["executed_run"] and row["stage_script_calls"])
    assert f"| At least one of the two | `{len(rows) - neither:,}` |" in section
    assert f"| Both | `{both:,}` |" in section
    assert by_ledger + by_script - both == len(rows) - neither
    unreached = summary["issues"]["of_the_snapshot_reached_by_no_row"]
    listed = section[section.index("<summary>Issues of the snapshot") : section.index("### By stage")]
    assert [int(n) for n in re.findall(r"\[#(\d+)\]", listed)] == unreached


@pytest.mark.unit
def test_a_probe_tier_is_printed_with_what_was_read_in_the_file_that_computes_its_mark() -> None:
    """Tier `probe` rests on a reading of the stage's script: the reading is on the page, not in a comment."""
    section = render_docs.render_blocks()[0]["docs/DEFECT_CATALOG.md"]["catalog-evidence"]
    summary = _summary()
    read = summary["stage_scripts"]["how_the_marks_are_computed_as_read"]
    with_probe = {
        stage for stage in summary["by_stage"] if any(row["evidence_tier"] == "probe" for row in _rows(stage))
    }
    assert with_probe <= set(read)
    config = tomllib.loads(ledgerlib.read_text(REPO_ROOT / "ledger/defects.toml"))["stages"]
    for stage, entry in read.items():
        assert entry["reading"] == " ".join(config[stage]["verdicts"]["reading"].split())
        assert entry["reading"] in section and f"(../{entry['computed_in']})" in section
    # No row gets the tier from a command line or a file the ledger could have run itself.
    for stage in with_probe:
        for row in _rows(stage):
            if row["evidence_tier"] == "probe":
                assert not row["reproducer"]["commands"] and not row["executed_run"], row["id"]


@pytest.mark.unit
def test_the_ledger_does_not_read_back_what_is_rendered_into_the_catalog(tmp_path: Path) -> None:
    """The hand-written rows are read from ledger/catalog_rows.md only. The document holds the rendered
    section (a table row per ledger row) and a copy of the hand rows; neither is read back."""
    row = "| `Core` | `bug_x` | Soundness | text | [#7](u) |"
    rendered = "| `bug_x` | [#9](u) | soundness | `cli` | met |"
    table = f"| Domain | Defect | Class | Text | Issue |\n| :--- | :--- | :--- | :--- | :--- |\n{row}"
    data = tmp_path / "ledger" / "catalog_rows.md"
    data.parent.mkdir()
    data.write_bytes(f"<!-- hand-written rows -->\n\n{table}\n".encode())
    catalog = tmp_path / "docs" / "DEFECT_CATALOG.md"
    catalog.parent.mkdir()
    catalog.write_bytes(
        (
            "<!-- BEGIN GENERATED: catalog-header (tool) -->\n| a | b | c |\n<!-- END GENERATED: catalog-header -->\n"
            f"<!-- BEGIN GENERATED: catalog-evidence (tool) -->\n{rendered}\n<!-- END GENERATED: catalog-evidence -->\n"
            f"<!-- BEGIN GENERATED: catalog-rows (tool) -->\n{table}\n<!-- END GENERATED: catalog-rows -->\n"
        ).encode()
    )
    assert ledgerlib.catalog_body(tmp_path) == table
    assert defects.catalog_rows(tmp_path) == [row]
    assert defects.catalog_citation(defects.catalog_rows(tmp_path), "bug_x")[0] == 7
    parsed = ledgerlib.parse_catalog(tmp_path, ["Core"])
    assert (parsed["rows"], parsed["issues_cited"]) == (1, [7])


@pytest.mark.unit
def test_the_catalog_tables_get_two_computed_columns_and_keep_every_hand_cell() -> None:
    body = (
        "A note.\n\n"
        "| Domain | Defect | Failure Class | Witness |\n| :--- | :--- | :--- | :--- |\n"
        "| `Core` | `bug_a` | Soundness | w [#7](u) |\n"
        "| `Core` | `f` | Crash | w [#8](u) |\n"
        "| `Core` | `g` | Soundness | w [#9](u) |\n"
        "| `Core` | `bug_b` (`x | y`) | Soundness | w [#8](u) |\n"
        "| `Core` | `h` | Soundness | w [#10](u) |\n"
        "\nAfter the table."
    )

    def row(identifier: str, issue: int, impacts: list[str] | None, reach: str | None = None) -> dict[str, Any]:
        klass = {"impacts": impacts, "cases": ["c"]} if impacts else None
        return {"id": identifier, "issue": issue, "classification": klass, "reachability": reach}

    files = {
        "f.json": {
            "defects": [
                row("bug_a", 7, ["spec-disagreement"], "default"),
                # Issue 8: one classified row, one the cases leave out (a case's `rows` key).
                row("bug_c", 8, ["soundness"], "non-default"),
                row("bug_b", 8, None),
                # Issue 10: two rows classified differently.
                row("bug_d", 10, ["soundness"], "default"),
                row("bug_e", 10, ["crash"], "default"),
            ]
        }
    }
    fig = render_docs.Figures()
    text, quoting, by_issue, with_class = render_defects.catalog_rows(body, files, fig)
    lines = text.split("\n")
    assert lines[2] == "| Domain | Defect | Class written by hand | Witness | Ledger rows | Computed class |"
    assert lines[3].endswith("| :--- | :--- |")
    assert lines[4] == "| `Core` | `bug_a` | Soundness | w [#7](u) | `bug_a` | spec-disagreement (default) |"
    # Through issue 8: its rows are not all classified alike, so no class.
    assert lines[5].endswith("| `bug_b`, `bug_c` | none |")
    assert lines[6].endswith("| none | none |")
    # A quoted row the ledger leaves unclassified gets no class, whatever its issue has; the pipe of
    # its code span is escaped so that the row keeps its cells.
    assert lines[7] == "| `Core` | `bug_b` (`x \\| y`) | Soundness | w [#8](u) | `bug_b` | none |"
    assert lines[8].endswith("| `bug_d`, `bug_e` | none |")
    assert lines[0] == "A note." and lines[-1] == "After the table."
    assert (quoting, by_issue, with_class) == ("`2`", "`2`", "`1`")


@pytest.mark.unit
@pytest.mark.parametrize(
    ("line", "escaped"),
    [
        ("| `a | b` | c |", "| `a \\| b` | c |"),
        # A double-backtick span holding a backtick closes on the next double run only.
        ("| x (`` `V d ``) | `p|q` |", "| x (`` `V d ``) | `p\\|q` |"),
        ("| `open | y |", "| `open | y |"),
        ("| `a \\| b` |", "| `a \\| b` |"),
    ],
)
def test_pipes_inside_code_spans_are_escaped(line: str, escaped: str) -> None:
    assert render_defects._escape_code_pipes(line) == escaped


@pytest.mark.unit
def test_a_catalog_row_with_more_cells_than_its_table_is_refused() -> None:
    body = "| A | B |\n| :--- | :--- |\n| a | b | c |"
    with pytest.raises(SystemExit, match="3 cells, its table 2"):
        render_defects.catalog_rows(body, {}, render_docs.Figures())
