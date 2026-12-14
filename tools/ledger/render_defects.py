"""The evidence the ledger has on record for the defect rows, as text for the generated blocks.

The rows are those of the stages' differential reports (`<stage>/diff/diff_report.json`), which
`defects.py` turns into `ledger/defects/<stage>.json`. They are not the rows of the hand-written
tables (`ledger/catalog_rows.md`): this module renders the section of `docs/DEFECT_CATALOG.md` that is
computed, the hand tables with their computed columns, and the sentences of the root README that quote
them.

Every count goes through `Figures`, so that it is listed in `ledger/claims_inventory.json` with the
file that reproduces it.
"""

from __future__ import annotations

import re
from typing import Any, Protocol

ISSUES_URL = "https://github.com/Harvester57/Frama-C-verification/issues/"
DEFECTS = "ledger/defects/*.json"

# What each state of a row says, in the order the states are listed.
STATE_WORDING = {
    "met": "reproducer and control run by the ledger; each met an output its stage commits",
    "met-only-by-absence": "run by the ledger; its checks are only on what the output must not contain",
    "stage-replay": "stage script replayed; the mark of the row is computed by that run",
    "run-by-the-stage-script": "its file was given to `frama-c` by the stage script; no committed expected output",
    "check-not-met": "run by the ledger; a committed check was not met",
    "no-control-run": "run by the ledger; no control with a committed output was run",
    "no-committed-expected-output": "run by the ledger; the stage commits no expected output for it",
    "not-run": "can be run as written; not run",
    "not-runnable-as-written": "names a reproducer that cannot be run as written",
    "no-reproducer-entry": "names no reproducer",
}


class Figures(Protocol):
    def add(self, key: str, value: int | str, source: str, formula: str, kind: str = "computed") -> str: ...

    def record(self, key: str, value: dict[str, Any], source: str, formula: str, kind: str = "computed") -> None: ...


def issue_link(number: int) -> str:
    return f"[#{number}]({ISSUES_URL}{number})"


FROM_A_CASE = "rows written from a case of ledger/package_cases.toml, for an issue that no stage report lists"
CLASSIFIED = "rows whose impact and reachability come from the package runs of their issue"


def _tiers(totals: dict[str, Any]) -> tuple[int, int, int]:
    tiers = totals["evidence_tier"]
    return tiers.get("cli", 0), tiers.get("probe", 0), tiers.get("None", 0)


def _registered(totals: dict[str, Any], fig: Figures) -> tuple[str, str, str, str]:
    """The row count and the three tier counts, registered once under the same keys wherever they are printed."""
    cli, probe, none = _tiers(totals)
    rows = fig.add(
        "defects.rows",
        totals["rows"],
        DEFECTS,
        "rows of the defect ledger: the rows of the stages' differential reports and the rows written from a package case",
    )
    confirmed = fig.add(
        "defects.tier.cli",
        cli,
        DEFECTS,
        "rows whose reproducer and control the ledger ran on stock Frama-C, each meeting an output its stage commits",
    )
    weaker = fig.add(
        "defects.tier.probe", probe, DEFECTS, "rows under a replay of their stage's script that computes their mark"
    )
    without = fig.add("defects.tier.none", none, DEFECTS, "rows with no tier")
    return rows, confirmed, weaker, without


def readme_clause(defects: dict[str, Any], fig: Figures) -> str:
    """One clause for the headline table of the root README."""
    rows, confirmed, weaker, without = _registered(defects["totals"], fig)
    return (
        f"Of the {rows} rows of the defect ledger, the ledger ran the reproducer and the control of {confirmed} "
        f"on stock Frama-C with each meeting an output its stage commits; {weaker} rest on a replay of their stage's "
        f"script and {without} have no tier ([evidence](./docs/DEFECT_CATALOG.md#evidence-on-record))"
    )


def readme_table(defects: dict[str, Any], fig: Figures) -> list[str]:
    """Lines for the defect section of the root README."""
    totals = defects["totals"]
    _rows, confirmed, weaker, without = _registered(totals, fig)
    kinds = totals["rows_by_record_of_a_run"]
    from_cases = fig.add("defects.rows_from_a_case", totals["rows_written_from_a_package_case"], DEFECTS, FROM_A_CASE)
    classified = fig.add("defects.rows_classified", totals["rows_classified_by_the_package_runs"], DEFECTS, CLASSIFIED)
    by_ledger = fig.add(
        "defects.record.ledger",
        kinds["a_command_line_run_by_the_ledger"],
        DEFECTS,
        "rows with a command line the ledger ran on the stock image",
    )
    by_script = fig.add(
        "defects.record.stage_script",
        kinds["a_call_of_the_stage_script_given_to_the_row"],
        DEFECTS,
        "rows with a recorded call of their stage's script that names a source file only they name",
    )
    return [
        "The ledger grades the rows of the stages' differential reports, which are not the catalog rows, and the rows written from a case of "
        f"the package runs for an issue that no report lists ({from_cases}). A row is `cli` when the ledger itself "
        "ran its reproducer and its control on stock Frama-C and each met an output that the stage commits, one of them being something the output "
        "must show. A row is `probe` when its stage's script was replayed, gave no source file to `frama-c`, and computes the mark of the row in a "
        f"file that was read. An impact (soundness, crash, precision) and a reachability are computed for {classified} rows, from the runs of "
        "[`ledger/package_runs.json`](./ledger/package_runs.json) for their issue; no other row has one.",
        "",
        "| Evidence on record | Rows of the ledger |",
        "| :--- | ---: |",
        f"| Tier `cli` | {confirmed} |",
        f"| Tier `probe` | {weaker} |",
        f"| No tier | {without} |",
        "",
        f"{by_ledger} rows have a command line the ledger ran, and {by_script} have a call that their stage's own script made on a file "
        "only they name; the two are counted apart in the [evidence section](./docs/DEFECT_CATALOG.md#evidence-on-record) of the catalog.",
    ]


def section(
    defects: dict[str, Any], files: dict[str, dict[str, Any]], registry: list[dict[str, Any]], fig: Figures
) -> str:
    """The `catalog-evidence` block of `docs/DEFECT_CATALOG.md`."""
    totals = defects["totals"]
    n_rows, confirmed, weaker, without = _registered(totals, fig)
    kinds = totals["rows_by_record_of_a_run"]
    issues = defects["issues"]
    scripts = defects["stage_scripts"]
    runs = defects["reproducer_runs"]
    summary = "ledger/summary.json"

    def count(key: str, value: int, formula: str, source: str = DEFECTS) -> str:
        return fig.add(f"defects.{key}", value, source, formula)

    n_stages = count("stages_with_rows", defects["stages_with_rows"], "stages whose report lists at least one row")
    from_cases = count("rows_from_a_case", totals["rows_written_from_a_package_case"], FROM_A_CASE)
    classified = count("rows_classified", totals["rows_classified_by_the_package_runs"], CLASSIFIED)
    with_issue = count(
        "rows_with_an_issue",
        totals["rows_with_an_issue"],
        "rows whose issue comes from their report, a reviewed adapter entry, the single catalog row or the single issue body "
        "that names them, or the case they were written from",
    )
    no_issue = count("rows_without_an_issue", len(issues["rows_without_an_issue"]), "rows with no issue")
    reached = count("issues_reached", issues["reached_by_a_row"], "issues of the snapshot named by a row", summary)
    unreached = count(
        "issues_reached_by_no_row",
        len(issues["of_the_snapshot_reached_by_no_row"]),
        "issues of the snapshot named by no row",
        summary,
    )
    in_snapshot = count("issues_in_the_snapshot", issues["in_the_snapshot"], "issues of the snapshot", summary)
    lines_run = count(
        "command_lines_run", totals["command_lines_with_a_current_run"], "command lines with a current run"
    )
    by_commit = totals["command_lines_run_by_what_the_stage_commits"]
    with_output = count(
        "command_lines_with_expected_output",
        by_commit.get("expected_output", 0),
        "run command lines with a committed output check",
    )
    exit_only = count(
        "command_lines_exit_only", by_commit.get("exit_code_only", 0), "run command lines with exit checks only"
    )
    no_check = count(
        "command_lines_no_check", by_commit.get("no_committed_check", 0), "run command lines with no committed check"
    )
    stages_run = count(
        "stages_run", runs["stages_run"], "stages with command lines run by the ledger", "ledger/reproducer_runs.json"
    )
    calls = count(
        "calls_recorded",
        scripts["calls_recorded"],
        "recorded calls of frama-c by stage scripts",
        "ledger/frama_c_calls.json",
    )
    calls_given = count(
        "calls_given_to_a_row",
        scripts["calls_given_to_a_row"],
        "recorded calls naming a source file only one row names",
        summary,
    )
    calls_left = count(
        "calls_given_to_no_row",
        sum(scripts["calls_given_to_no_row"].values()),
        "recorded calls given to no row",
        summary,
    )
    stages_recorded = count(
        "stages_with_recorded_calls",
        scripts["stages_with_recorded_calls"],
        "stages with current recorded calls",
        summary,
    )
    no_frama_c = count(
        "stages_running_no_frama_c_on_a_source_file",
        len(scripts["stages_seen_to_run_no_frama_c_on_a_source_file"]),
        "stages whose recorded replay made calls of frama-c, none of them on a source file",
        summary,
    )
    marks_read = count(
        "stages_whose_marks_were_read",
        len(scripts["stages_whose_marks_are_computed_by_the_run_as_read"]),
        "stages with a `verdicts` entry whose file is unchanged",
        "ledger/defects.toml",
    )
    no_end = count(
        "calls_without_an_end", scripts["calls_without_an_end"], "recorded calls with no line for their end", summary
    )
    ran_on = count(
        "calls_whose_program_may_have_run_on",
        scripts["calls_whose_program_may_have_run_on"],
        "calls with no end whose program was not set to be killed with its recorder",
        summary,
    )
    every = [row for file in files.values() for row in file["defects"]]
    cores = {stage["dir"]: stage["core"] for stage in registry}
    marks = []
    if scripts["how_the_marks_are_computed_as_read"]:
        marks = [
            "The mark of a `probe` row is a comparison made by its stage's own script, which the ledger did not check against an oracle of "
            "its own. What the script computes, as read in the file named:",
            "",
            *(
                f"- `{cores[stage]}` ([`../{read['computed_in']}`](../{read['computed_in']})): {read['reading']}"
                for stage, read in scripts["how_the_marks_are_computed_as_read"].items()
            ),
            "",
        ]
    record_rows = [
        (
            "A command line run by the ledger on the stock image, its output read against what the stage commits",
            "ledger",
            kinds["a_command_line_run_by_the_ledger"],
        ),
        (
            "A call of `frama-c` made by the stage's own script on a file that only the row names; the ledger saw it run and read nothing",
            "stage_script",
            kinds["a_call_of_the_stage_script_given_to_the_row"],
        ),
        ("At least one of the two", "either", sum(1 for r in every if r["executed_run"] or r["stage_script_calls"])),
        ("Both", "both", sum(1 for r in every if r["executed_run"] and r["stage_script_calls"])),
        ("Neither of the two", "neither", sum(1 for r in every if not (r["executed_run"] or r["stage_script_calls"]))),
    ]
    under_replay = count(
        "rows_under_a_replay_record",
        kinds["the_replay_of_the_stage_script_that_wrote_the_report"],
        "rows of stages whose script passed a recorded replay of its current inputs and wrote the report in the tree",
    )
    version = fig.add(
        "defects.frama_c",
        ", ".join(runs["frama_c"]) or "none",
        "ledger/reproducer_runs.json",
        "version printed by frama-c in the image",
        kind="relayed",
    )
    dates = fig.add(
        "defects.run_dates",
        ", ".join(runs["dates"]) or "none",
        "ledger/reproducer_runs.json",
        "days of the runs",
        kind="relayed",
    )

    fig.record(
        "defects.issues_reached_by_no_row.numbers",
        {"numbers": " ".join(str(n) for n in issues["of_the_snapshot_reached_by_no_row"])},
        summary,
        "numbers of the issues of the snapshot that no row names",
    )
    out = [
        "## Evidence on record",
        "",
        "The tables further down are descriptions written by hand; their column headers name the Frama-C version each was written against, and nothing "
        "in them is recomputed. This section is generated from [`../ledger/defects/`](../ledger/defects) by "
        "[`../tools/ledger/render_docs.py`](../tools/ledger/render_docs.py). It grades the rows that the stages' differential reports list "
        f"(`<stage>/diff/diff_report.json`) and, for an issue that no report lists, the rows written from a case of the package runs: {n_rows} "
        f"rows in {n_stages} stages, {from_cases} of them from a case. A report row and a catalog row are the same defect only where the catalog "
        "row quotes the row's identifier.",
        "",
        f"The runs behind this section used stock Frama-C {version} in an offline container, on {dates}. "
        "The image keeps a source tree; that its `frama-c` was built from that tree is not something a run shows.",
        "",
        "| Tier | What is on record | Rows |",
        "| :--- | :--- | ---: |",
        f"| `cli` | The ledger ran the row's reproducer and its control as the stage commits them. Each ran to an answer and met every committed check, "
        f"at least one of them being an output the reproducer must show. This is the only tier counted as confirmed | {confirmed} |",
        f"| `probe` | The stage's differential script was replayed and passed, the report in the tree is the one that run wrote, the script gave no "
        f"source file to `frama-c`, and it computes the mark of the row in a file that was read. The ledger read no output of the run | {weaker} |",
        f"| none | Everything else, by state in the table of each stage below | {without} |",
        "",
        f"{classified} rows have an impact (soundness, crash, precision) and a reachability, computed from the runs of "
        "[`../ledger/package_runs.json`](../ledger/package_runs.json) for their issue by the rules of the alignment plan. For every other row "
        "the class shown is the label its stage gave it.",
        "",
        *marks,
        "### Records of a run",
        "",
        "Two kinds of record are per row, and they are counted apart. A call of the stage's script is given to a row by the file it names: by the "
        "name alone where the script ran that name in one directory, and from a folder the row names where it ran it in several.",
        "",
        "| Record | Rows |",
        "| :--- | ---: |",
    ]
    for wording, key, value in record_rows:
        out.append(f"| {wording} | {count('record.' + key, value, 'rows with that record')} |")
    out += [
        "",
        f"The ledger ran {lines_run} command lines of {stages_run} stages: {with_output} have an output check committed by their stage, {exit_only} "
        f"have exit checks only and {no_check} have no committed check. The recorder saw {calls} calls of `frama-c` in the replays of "
        f"{stages_recorded} stages; {calls_given} name a source file that exactly one row names and {calls_left} do not. "
        f"{no_frama_c} stages made calls and none on a source file; the file in which the script computes the marks was read for {marks_read} "
        "of them. "
        f"{no_end} calls have no end on record: the limit of time of their caller killed the recorder, and the program with it "
        f"({ran_on} of them could have run on behind their caller).",
        "",
        f"A third record is per stage: {under_replay} rows belong to a stage whose script passed a recorded replay of its current inputs and wrote the "
        "report in the tree. That says the script ran; for a row it says only what the script computes about that row.",
        "",
        "### Issues",
        "",
        f"{with_issue} rows have a GitHub issue: the one their report names, else the one a reviewed entry of "
        "[`../ledger/defects.toml`](../ledger/defects.toml) gives, else the one cited by the single catalog row that names them, else the "
        "single issue whose body names their identifier or one of their source files, or, for a row written from a case, the case's issue. "
        "An issue the owner closed as a duplicate ([`../ledger/issue_dedup_rulings.toml`](../ledger/issue_dedup_rulings.toml)) gives way "
        f"to its canonical issue. {no_issue} rows have no issue. "
        f"Of the {in_snapshot} issues of the committed snapshot, {reached} are reached by a row and {unreached} by none.",
        "",
        "<details>",
        "<summary>Issues of the snapshot that no row of the ledger names</summary>",
        "",
        ", ".join(issue_link(n) for n in issues["of_the_snapshot_reached_by_no_row"]) or "None.",
        "",
        "</details>",
        "",
        "### By stage",
        "",
        "| # | Core | Rows | With an issue | `cli` | `probe` | No tier | Run by the ledger | Call of the stage script |",
        "| :-: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    skipped = defects["stages_skipped"]
    for stage in registry:
        name = stage["dir"]
        if name in skipped:
            out.append(f"| {stage['number']} | `{stage['core']}` | not read: {skipped[name]} | | | | | | |")
            continue
        per = defects["by_stage"][name]
        s_cli, s_probe, s_none = _tiers(per)
        s_kinds = per["rows_by_record_of_a_run"]
        cells = {
            "rows": per["rows"],
            "with_an_issue": per["rows_with_an_issue"],
            "cli": s_cli,
            "probe": s_probe,
            "none": s_none,
            "run_by_the_ledger": s_kinds["a_command_line_run_by_the_ledger"],
            "call_of_the_stage_script": s_kinds["a_call_of_the_stage_script_given_to_the_row"],
        }
        fig.record(f"defects.stage.{name}", cells, f"ledger/defects/{name}.json", "counts over the rows of the stage")
        out.append(f"| {stage['number']} | `{stage['core']}` | " + " | ".join(f"{v:,}" for v in cells.values()) + " |")
    out += ["", "### Rows", ""]
    for stage in registry:
        name = stage["dir"]
        if name in skipped:
            continue
        rows = files[f"ledger/defects/{name}.json"]["defects"]
        if not rows:
            # Read, with an empty defect list: the stage reports no defect.
            out += [f"`{stage['core']}`: its report's defect list is empty.", ""]
            continue
        fig.record(
            f"defects.rows.{name}",
            {
                "identifiers": " ".join(r["id"] for r in rows),
                "labels": " ".join(_label(r) for r in rows),
                "issues": " ".join(str(r["issue"]) for r in rows if r["issue"]),
            },
            f"ledger/defects/{name}.json",
            "identifier, label and issue of each row of the stage, as the ledger read them from its report",
        )
        out += [
            "<details>",
            f"<summary><code>{stage['core']}</code></summary>",
            "",
            "| Row | Issue | Label given by the stage | Tier | State |",
            "| :--- | :--- | :--- | :--- | :--- |",
        ]
        for row in rows:
            issue = issue_link(row["issue"]) if row["issue"] else "none"
            if row.get("issue_closed_as_duplicate"):
                issue += f" (cited as {issue_link(row['issue_closed_as_duplicate'])}, closed as a duplicate)"
            tier = f"`{row['evidence_tier']}`" if row["evidence_tier"] else "none"
            out.append(
                f"| `{row['id']}` | {issue} | {_label(row) or 'none'} | {tier} | {STATE_WORDING[row['evidence_state']]} |"
            )
        out += ["", "</details>", ""]
    return "\n".join(out).rstrip("\n")


_SEPARATOR = re.compile(r"^\| :?-")
_CELL = re.compile(r"(?<!\\)\|")


_TICKS = re.compile(r"`+")


def _escape_code_pipes(line: str) -> str:
    """A `|` inside a code span splits a table cell on GitHub unless escaped: escape it. A span opens
    with a run of backticks and closes at the next run of the same length; an unclosed run is text."""
    out: list[str] = []
    at = 0
    while (opening := _TICKS.search(line, at)) is not None:
        closing = next(
            (m for m in _TICKS.finditer(line, opening.end()) if len(m.group()) == len(opening.group())), None
        )
        if closing is None:
            out.append(line[at : opening.end()])
            at = opening.end()
            continue
        out.append(
            line[at : opening.end()] + _CELL.sub(r"\\|", line[opening.end() : closing.start()]) + closing.group()
        )
        at = closing.end()
    return "".join(out) + line[at:]


def _cells(line: str) -> int:
    return len(_CELL.split(line.strip())) - 2


def catalog_rows(body: str, files: dict[str, dict[str, Any]], fig: Figures) -> tuple[str, str, str, str]:
    """The hand-written tables of `ledger/catalog_rows.md`, each row with two computed columns.

    "Ledger rows": the rows of the defect ledger whose identifier the hand row quotes or, when it quotes
    none, the rows whose issue is the one issue it cites. "Computed class": the classification those
    rows carry, when every one of them carries the same; otherwise none. The class is read from the
    ledger rows only, so a row the ledger leaves unclassified (a case's `rows` key) is never given its
    issue's class. Every hand cell is kept as written, with the pipes of its code spans escaped; the
    header of the hand class says it is the project's own label. Also the three counts, registered."""
    by_id: dict[str, list[dict[str, Any]]] = {}
    by_issue: dict[int, list[dict[str, Any]]] = {}
    for file in files.values():
        for row in file["defects"]:
            by_id.setdefault(row["id"], []).append(row)
            if row["issue"]:
                by_issue.setdefault(row["issue"], []).append(row)
    lines = body.split("\n")
    out: list[str] = []
    quoting = through_issue = computed = 0
    width = 0
    for index, raw in enumerate(lines):
        line = _escape_code_pipes(raw) if raw.startswith("|") else raw
        following = lines[index + 1] if index + 1 < len(lines) else ""
        if line.startswith("|") and _SEPARATOR.match(following):
            width = _cells(line)
            out.append(
                line.replace("| Failure Class |", "| Class written by hand |", 1) + " Ledger rows | Computed class |"
            )
        elif width and _SEPARATOR.match(line):
            out.append(line + " :--- | :--- |")
        elif width and line.startswith("| "):
            if _cells(line) != width:
                raise SystemExit(
                    f"ledger/catalog_rows.md: a row has {_cells(line)} cells, its table {width}: {raw[:80]}"
                )
            quoted = sorted({name for name in re.findall(r"`([A-Za-z_][\w'.-]*)`", line) if name in by_id})
            cited = sorted({int(n) for n in re.findall(r"#(\d+)", line)})
            if quoted:
                matched = [row for name in quoted for row in by_id[name]]
            else:
                matched = by_issue.get(cited[0], []) if len(cited) == 1 else []
            classes = {
                (tuple(sorted(row["classification"]["impacts"])), row["reachability"])
                if row["classification"] and row["classification"]["impacts"]
                else None
                for row in matched
            }
            only = next(iter(classes)) if len(classes) == 1 else None
            klass = "none"
            if only is not None:
                impacts, reach = only
                klass = ", ".join(impacts) + (f" ({reach})" if reach else "")
                computed += 1
            quoting += bool(quoted)
            through_issue += bool(matched) and not quoted
            names = ", ".join(f"`{name}`" for name in sorted({row["id"] for row in matched})) or "none"
            out.append(f"{line} {names} | {klass} |")
        else:
            width = 0
            out.append(line)
    return (
        "\n".join(out),
        fig.add(
            "catalog.rows_quoting_a_ledger_row",
            quoting,
            "ledger/catalog_rows.md",
            "hand-written catalog rows that quote the identifier of a row of the defect ledger",
        ),
        fig.add(
            "catalog.rows_matched_through_their_issue",
            through_issue,
            "ledger/catalog_rows.md",
            "hand-written catalog rows that quote no ledger row and cite one issue that ledger rows carry",
        ),
        fig.add(
            "catalog.rows_with_a_computed_class",
            computed,
            "ledger/catalog_rows.md",
            "hand-written catalog rows whose matched ledger rows all carry the same computed classification",
        ),
    )


def _label(row: dict[str, Any]) -> str:
    labels = row["claimed"]["labels"]
    for field in ("failure_class", "category", "class"):
        if labels.get(field):
            return str(labels[field]).replace("|", "/").replace("\n", " ")
    return ""
