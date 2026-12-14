"""The defect records: their shape, what moves an evidence tier, and what does not."""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any, cast

import defects
import ledgerlib
import pytest
import replays

ROOT = ledgerlib.REPO_ROOT


@pytest.fixture(scope="module")
def built() -> dict[str, Any]:
    stages = [s["dir"] for s in ledgerlib.load_registry()]
    return defects.build(ROOT, stages, replays.build(ROOT, stages))


def violations(value: Any, schema: dict[str, Any], where: str = "$") -> list[str]:
    """The part of JSON Schema that `ledger/schema/defect.json` uses, with no dependency."""
    found: list[str] = []
    if "enum" in schema and value not in schema["enum"]:
        return [f"{where}: {value!r} is not one of {schema['enum']}"]
    kinds = schema.get("type")
    if kinds is not None:
        names: dict[str, Any] = {
            "object": dict, "array": list, "string": str, "integer": int, "number": (int, float), "boolean": bool,
            "null": type(None),
        }  # fmt: skip
        allowed = [kinds] if isinstance(kinds, str) else kinds
        fits = any(
            isinstance(value, names[k]) and not (k in ("integer", "number") and isinstance(value, bool))
            for k in allowed
        )
        if not fits:
            return [f"{where}: {type(value).__name__} is not {allowed}"]
    if isinstance(value, str):
        if "pattern" in schema and not re.search(schema["pattern"], value):
            found.append(f"{where}: {value!r} does not match {schema['pattern']}")
        if len(value) < schema.get("minLength", 0):
            found.append(f"{where}: shorter than {schema['minLength']}")
    if isinstance(value, int) and not isinstance(value, bool) and value < schema.get("minimum", value):
        found.append(f"{where}: below {schema['minimum']}")
    if isinstance(value, dict):
        properties = schema.get("properties", {})
        found += [f"{where}: no `{key}`" for key in schema.get("required", []) if key not in value]
        extra = schema.get("additionalProperties", True)
        for key, item in value.items():
            if key in properties:
                found += violations(item, properties[key], f"{where}.{key}")
            elif extra is False:
                found.append(f"{where}: unexpected `{key}`")
            elif isinstance(extra, dict):
                found += violations(item, extra, f"{where}.{key}")
    if isinstance(value, list) and isinstance(schema.get("items"), dict):
        for index, item in enumerate(value):
            found += violations(item, schema["items"], f"{where}[{index}]")
    return found


def test_every_record_fits_the_schema(built: dict[str, Any]) -> None:
    schema = json.loads(ledgerlib.read_text(ROOT / defects.SCHEMA))
    bad = [
        f"{record['stage']}:{record['id']} {problem}"
        for file in built["files"].values()
        for record in file["defects"]
        for problem in violations(record, schema)
    ]
    assert bad[:10] == []


def test_the_schema_checker_rejects_what_the_schema_forbids(built: dict[str, Any]) -> None:
    schema = json.loads(ledgerlib.read_text(ROOT / defects.SCHEMA))
    record = next(iter(built["files"].values()))["defects"][0]
    assert violations(record, schema) == []
    assert violations({**record, "impact": "severe"}, schema)
    assert violations({**record, "confirmed": False}, schema)
    assert violations({**record, "extra": 1}, schema)
    assert violations({k: v for k, v in record.items() if k != "issue"}, schema)


def test_every_stage_is_read_or_skipped_with_a_reason(built: dict[str, Any]) -> None:
    stages = {s["dir"] for s in ledgerlib.load_registry()}
    summary = built["summary"]
    assert set(built["by_stage"]) | set(summary["stages_skipped"]) == stages
    assert all(reason for reason in summary["stages_skipped"].values())
    # A stage read with no row is one whose report has its defect list, empty.
    for stage, totals in built["by_stage"].items():
        if stage in summary["stages_read_with_no_row"]:
            assert totals["rows"] == 0 and built["files"][f"{defects.OUTPUT_DIR}/{stage}.json"]["defects"] == []
            report = json.loads(ledgerlib.read_text(ROOT / stage / "diff" / "diff_report.json"))
            assert any(report.get(name) == [] for name in defects.CONVENTIONAL_LISTS), stage
        else:
            assert totals["rows"] > 0, stage
    assert summary["stages_read"] == len(built["by_stage"])


def test_a_tier_exists_only_where_a_run_is_on_record(built: dict[str, Any]) -> None:
    for file in built["files"].values():
        for record in file["defects"]:
            if record["evidence_tier"] == "cli":
                run = record["executed_run"]
                assert run and run["image"].startswith("sha256:"), record["id"]
                roles = {r["role"] for r in run["commands"]}
                assert roles == {"reproducer", "control"}, record["id"]
                assert all(c["met"] is True for r in run["commands"] for c in r["checks"]), record["id"]
            elif record["evidence_tier"] == "probe":
                # The run on record is the replay of the stage's script, by image id; the ledger ran nothing.
                assert record["evidence_state"] == "stage-replay", record["id"]
                assert defects.under_a_replay_record(record), record["id"]
                assert all(i.startswith("sha256:") for i in record["stage_run"]["images"].values()), record["id"]
                assert record["stage_run"]["images"] and record["executed_run"] is None, record["id"]
                assert file["stage_script"]["runs_no_frama_c_on_a_source_file"] is True, record["id"]
                assert any(record["claimed"]["reproduced"].values()), record["id"]
            else:
                assert record["evidence_tier"] is None, record["id"]
            assert (record["confirmed"] is True) == (record["evidence_tier"] == "cli")
            # Impact and reachability come only from the package runs, through the row's issue.
            got = record["classification"]
            if got is None:
                assert record["impact"] is None and record["reachability"] is None, record["id"]
            else:
                assert got["record"] == defects.PACKAGE_RUNS, record["id"]
                # One impact is the row's; several, or none (a case that ran and met no rule), leave it unset.
                assert record["impact"] in got["impacts"] or (record["impact"] is None and len(got["impacts"]) != 1)
                assert record["reachability"] is not None, record["id"]


def test_classification_follows_the_package_record(built: dict[str, Any]) -> None:
    path = defects.ledgerlib.REPO_ROOT / defects.PACKAGE_RUNS
    package = json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
    issues = package.get("issues", {})
    cases = dict(package.get("cases", {})) | dict(package.get("row_cases", {}))
    for file in built["files"].values():
        for record in file["defects"]:
            got = issues.get(str(record["issue"])) if record["issue"] else None
            named = {r for c in got["cases"] for r in cases[c].get("rows", [])} if got else set()
            # A case that names its rows classifies only those rows of its issue.
            expected = got is not None and (not named or f"{record['stage']}:{record['id']}" in named)
            assert (record["classification"] is not None) == expected, record["id"]
            if got is not None and expected:
                assert record["classification"]["cases"] == got["cases"], record["id"]
                assert record["reachability"] == got["reach"], record["id"]


def test_issues_are_reconciled_with_the_snapshot(built: dict[str, Any]) -> None:
    issues = built["summary"]["issues"]
    assert issues["reached_by_a_row"] + len(issues["of_the_snapshot_reached_by_no_row"]) == issues["in_the_snapshot"]
    assert len(issues["rows_without_an_issue"]) == sum(
        totals["rows"] - totals["rows_with_an_issue"] for totals in built["by_stage"].values()
    )


# ----------------------------------------------------------------------------- a row in isolation

ROW = {
    "id": "bug_x",
    "github_issue": 7,
    "failure_class": "soundness",
    "reproduced_live": True,
    "controls_ok": True,
    "passed": True,
    "reproducers": [".: frama-c -eva bug_x.c"],
    "controls": [".: frama-c -eva ctl_x.c"],
}


class FakeFolders:
    present = {"diff/live/bug_x.c", "diff/live/ctl_x.c"}

    def inputs_of(self, folder: str, what: Any) -> str:
        return "0" * 64


def record(row: dict[str, Any], runs: dict[str, Any] | None = None, committed: dict[str, Any] | None = None) -> Any:
    folders = cast(defects.Folders, FakeFolders())
    return defects.record_of("s-verified", "live_defects", row, {}, folders, committed, [], set(), {}, None, runs or {})


def run_of(role: str, text: str, checks: list[dict[str, Any]], code: int = 0) -> dict[str, Any]:
    return {
        "role": role, "text": text, "inputs_sha256": "0" * 64, "exit_code": code, "seconds": 1.0,
        "output_sha256": "1" * 64, "checks": checks, "tail": [],
    }  # fmt: skip


def manifest(checks: list[dict[str, Any]], control: list[dict[str, Any]]) -> dict[str, Any]:
    rules = {"manifest": "diff/live/manifest.json"}
    entry = {
        "id": "bug_x",
        "reproducers": [{"cmd": ["frama-c", "-eva", "bug_x.c"], "checks": checks}],
        "controls": [{"cmd": ["frama-c", "-eva", "ctl_x.c"], "checks": control}],
    }
    return defects.manifest_entries(rules, {"defects": [entry]})["bug_x"]


def runs_for(reproducer: list[dict[str, Any]], control: list[dict[str, Any]] | None, code: int = 0) -> dict[str, Any]:
    commands = [run_of("reproducer", "frama-c -eva bug_x.c", reproducer, code)]
    if control is not None:
        commands.append(run_of("control", "frama-c -eva ctl_x.c", control))
    return {
        "stages": {
            "s-verified": {
                "image": {"name": "i", "id": "sha256:" + "a" * 64},
                "frama_c": "35.0",
                "date": "2026-12-12",
                "defects": {"bug_x": {"commands": commands, "exec": []}},
            }
        }
    }


def test_labels_are_copied_as_claims_and_move_nothing() -> None:
    first = record(ROW)
    second = record({**ROW, "failure_class": "cosmetic", "reproduced_live": False, "status": "confirmed_live"})
    assert first["claimed"]["labels"] == {"failure_class": "soundness"}
    assert first["claimed"]["reproduced"] == {"reproduced_live": True}
    assert "passed" not in first["claimed"]["reproduced"]
    for field in ("impact", "evidence_tier", "evidence_state", "confirmed", "reachability"):
        assert first[field] == second[field]
    assert first["impact"] is None and first["evidence_tier"] is None and first["confirmed"] is None


def test_a_run_without_a_committed_expected_output_gives_no_tier() -> None:
    plain = record(ROW, runs_for([], []))
    assert plain["executed_run"] is not None and len(plain["executed_run"]["commands"]) == 2
    assert (plain["evidence_tier"], plain["evidence_state"]) == (None, "no-committed-expected-output")
    exit_only = [{"kind": "exit", "expect": 0}]
    committed = manifest(exit_only, exit_only)
    met = [{"kind": "exit", "expect": 0, "met": True}]
    assert record(ROW, runs_for(met, met), committed)["evidence_state"] == "no-committed-expected-output"


def test_the_tier_needs_every_check_met_and_a_control() -> None:
    reads: list[dict[str, Any]] = [{"kind": "exit", "expect": 0}, {"kind": "contains", "text": "0 alarms"}]
    committed = manifest(reads, [{"kind": "absent", "text": "0 alarms"}])
    met = [{**c, "met": True} for c in reads]
    control = [{"kind": "absent", "text": "0 alarms", "met": True}]
    good = record(ROW, runs_for(met, control), committed)
    assert (good["evidence_tier"], good["evidence_state"], good["confirmed"]) == ("cli", "met", True)
    missed = [met[0], {**reads[1], "met": False}]
    assert record(ROW, runs_for(missed, control), committed)["evidence_state"] == "check-not-met"
    unread = [met[0], {**reads[1], "met": None}]
    assert record(ROW, runs_for(unread, control), committed)["evidence_state"] == "check-not-met"
    assert record(ROW, runs_for(met, None), committed)["evidence_state"] == "no-control-run"
    failed_control = [{"kind": "absent", "text": "0 alarms", "met": False}]
    assert record(ROW, runs_for(met, failed_control), committed)["evidence_tier"] is None
    assert record(ROW, runs_for(met, control, code=127), committed)["evidence_tier"] is None
    assert record(ROW, None, committed)["evidence_state"] == "not-run"


def test_a_check_that_an_empty_output_meets_gives_no_tier() -> None:
    """`absent` is met by a command that printed nothing: the row needs something its output must show."""
    control = [{"kind": "contains", "text": "loop invariant"}]
    met_control = [{**control[0], "met": True}]
    absent: list[dict[str, Any]] = [{"kind": "exit", "expect": 0}, {"kind": "absent", "text": "loop invariant"}]
    only_absent = record(ROW, runs_for([{**c, "met": True} for c in absent], met_control), manifest(absent, control))
    assert (only_absent["evidence_tier"], only_absent["evidence_state"]) == (None, "met-only-by-absence")
    assert only_absent["confirmed"] is None
    for kind in ("stdout_not_contains", "status_not"):
        other = [{"kind": kind, "text": "x", "prop": "x"}]
        seen = record(ROW, runs_for([{**other[0], "met": True}], met_control), manifest(other, control))
        assert seen["evidence_state"] == "met-only-by-absence"
    shown: list[dict[str, Any]] = [*absent, {"kind": "contains", "text": "int main"}]
    with_one_shown = record(ROW, runs_for([{**c, "met": True} for c in shown], met_control), manifest(shown, control))
    assert (with_one_shown["evidence_tier"], with_one_shown["evidence_state"]) == ("cli", "met")


def test_a_control_counts_only_with_an_output_its_stage_commits() -> None:
    reads = [{"kind": "contains", "text": "0 alarms"}]
    met = [{**reads[0], "met": True}]
    exit_only = [{"kind": "exit", "expect": 0}]
    weak = record(ROW, runs_for(met, [{**exit_only[0], "met": True}]), manifest(reads, exit_only))
    assert (weak["evidence_tier"], weak["evidence_state"]) == (None, "no-control-run")
    bare = record(ROW, runs_for(met, []), manifest(reads, []))
    assert (bare["evidence_tier"], bare["evidence_state"]) == (None, "no-control-run")
    # A control that failed for a reason of its own meets `absent` too: its exit code must be one its stage commits.
    absent = [{"kind": "absent", "text": "0 alarms"}]
    runs = runs_for(met, [{**absent[0], "met": True}])
    runs["stages"]["s-verified"]["defects"]["bug_x"]["commands"][1]["exit_code"] = 1
    failed = record(ROW, runs, manifest(reads, absent))
    assert (failed["evidence_tier"], failed["evidence_state"]) == (None, "check-not-met")
    assert "commits no exit code" in failed["evidence_note"]
    committed_exit = [*absent, {"kind": "exit_nonzero"}]
    runs = runs_for(met, [{**c, "met": True} for c in committed_exit])
    runs["stages"]["s-verified"]["defects"]["bug_x"]["commands"][1]["exit_code"] = 1
    assert record(ROW, runs, manifest(reads, committed_exit))["evidence_tier"] == "cli"


def test_a_run_cut_by_a_limit_its_stage_did_not_commit_is_not_an_answer() -> None:
    reads = [{"kind": "contains", "text": "0 alarms"}]
    met = [{**reads[0], "met": True}]
    cut = record(ROW, runs_for(met, met, code=124), manifest(reads, reads))
    assert (cut["evidence_tier"], cut["evidence_state"]) == (None, "check-not-met")
    assert "did not run to an answer" in cut["evidence_note"]
    committed = manifest(reads, reads)
    committed["commands"][0]["limit_seconds"] = 3
    assert record(ROW, runs_for(met, met, code=124), committed)["evidence_tier"] == "cli"


def test_a_tier_says_when_the_stage_script_has_no_passed_replay() -> None:
    reads = [{"kind": "contains", "text": "0 alarms"}]
    met = [{**reads[0], "met": True}]
    folders = cast(defects.Folders, FakeFolders())

    def with_replay(stage_run: dict[str, Any] | None) -> dict[str, Any]:
        committed = manifest(reads, reads)
        return defects.record_of(
            "s-verified", "live_defects", ROW, {}, folders, committed, [], set(), {}, stage_run, runs_for(met, met)
        )

    passed = with_replay({"status": "passed", "inputs_unchanged_since": True})
    assert passed["evidence_tier"] == "cli" and "no passed replay" not in passed["evidence_note"]
    for other in (None, {"status": "failed", "inputs_unchanged_since": True}, {"status": "passed"}):
        seen = with_replay(other)
        assert seen["evidence_tier"] == "cli" and "no passed replay" in seen["evidence_note"]


def call(*arguments: str, code: int | None = 0, ended: bool = True) -> dict[str, Any]:
    return {
        "argv": ["frama-c", *arguments], "cwd": "/tmp/tmp.x", "exit_code": code, "signal": None, "ended": ended,
        "seconds": 0.4, "streams": "stdout and stderr together", "output_bytes": 12, "output_sha256": "2" * 64,
    }  # fmt: skip


def test_a_call_of_the_stage_script_goes_to_the_one_row_that_names_its_files() -> None:
    first = record(ROW)
    second = record({**ROW, "id": "bug_y", "reproducers": [".: frama-c -eva bug_y.c"], "controls": []})
    assert defects.named_sources(first) == {"bug_x.c": {"live"}, "ctl_x.c": {"live"}}
    calls = [
        call("-version"),
        call("-eva", "/tmp/tmp.x/bug_x.c"),
        call("-wp", "ctl_x.c", code=1),
        call("-wp", "-wp-rte", "/tmp/tmp.x/ctl_x.c"),
        call("ctl_x.c", code=None),
        call("ctl_x.c", code=None, ended=False),
        call("-eva", "bug_y.c"),
        call("-eva", "other.c"),
        call("-eva", "bug_x.c", "bug_y.c"),
    ]
    left = defects.attribute([first, second], calls)
    assert left == {
        "names a source file that no row names": 1,
        "names no source file": 1,
        "names source files of more than one row": 1,
    }
    assert first["stage_script_calls"] == [
        {"files": ["bug_x.c"], "calls": 1, "exit_codes": [0], "ended_by_a_signal": 0, "without_an_end": 0},
        {"files": ["ctl_x.c"], "calls": 4, "exit_codes": [0, 1], "ended_by_a_signal": 1, "without_an_end": 1},
    ]
    assert [seen["files"] for seen in second["stage_script_calls"]] == [["bug_y.c"]]
    assert "/tmp" not in json.dumps(first["stage_script_calls"]), "what varies from run to run stays in the record"
    schema = json.loads(ledgerlib.read_text(ROOT / "ledger/schema/defect.json"))
    assert violations(first, schema) == []
    # A file two rows name gives its calls to neither.
    third = record({**ROW, "id": "bug_z"})
    fourth = record(ROW)
    assert defects.attribute([third, fourth], [call("-eva", "bug_x.c")]) == {
        "names source files of more than one row": 1
    }
    assert third["stage_script_calls"] == fourth["stage_script_calls"] == []


def test_a_file_name_run_in_two_directories_is_given_to_a_row_only_from_the_folder_it_names() -> None:
    """The file of a row and a file of the same name in another case are two files: the name does not tell them apart."""
    reason = "names a file run in several directories, from a folder its row does not name"
    row = record({**ROW, "controls": []})
    assert defects.named_sources(row) == {"bug_x.c": {"live"}}
    own = call("-eva", "/tmp/b.AbCdEf/live/bug_x.c")
    other = call("-eva", "/tmp/b.AbCdEf/ctrl_case/bug_x.c")
    assert defects.attribute([row], [own, other, call("-eva", "bug_x.c")]) == {reason: 2}
    assert [(seen["files"], seen["calls"]) for seen in row["stage_script_calls"]] == [(["bug_x.c"], 1)]
    # Two folders that `mktemp` drew from one template are two directories, as any other two.
    again = record({**ROW, "controls": []})
    drawn = [call("-eva", "/tmp/b.AbCdEf/build/bug_x.c"), call("-eva", "/tmp/b.Zz9Yy8/build/bug_x.c")]
    assert defects.attribute([again], drawn) == {reason: 2}
    assert again["stage_script_calls"] == []
    # A copy of the folder the row names counts, wherever the script put it.
    copied = record({**ROW, "controls": []})
    both = [call("-eva", "/tmp/b.AbCdEf/live/bug_x.c"), call("-eva", "s-verified/diff/live/bug_x.c")]
    assert defects.attribute([copied], both) == {}
    assert [seen["calls"] for seen in copied["stage_script_calls"]] == [2]


REPLAYED = {
    "status": "passed",
    "taken_on": "2026-12-12",
    "inputs_unchanged_since": True,
    "report_written_by_the_replay": True,
    "images": {"i:local": "sha256:" + "a" * 64},
}
NO_FRAMA_C = {
    "runs_no_frama_c_on_a_source_file": True,
    "verdicts_computed_by_the_run": True,
    "taken_on": "2026-12-12",
}
ONE_CALL = {"files": ["bug_x.c"], "calls": 1, "exit_codes": [0], "ended_by_a_signal": 0, "without_an_end": 0}
PROBE_ROW = {"id": "bug_p", "reproduced": True, "failure_class": "soundness"}


def staged(row: dict[str, Any], stage_run: dict[str, Any] | None, script: dict[str, Any], **more: Any) -> Any:
    folders = cast(defects.Folders, FakeFolders())
    made = defects.record_of(
        "s-verified", "live_defects", row, {}, folders, None, [], set(), {}, stage_run, more.get("runs", {})
    )
    made["stage_script_calls"] = list(more.get("calls", []))
    defects.stage_evidence(made, script)
    return made


def test_the_replay_of_a_stage_gives_tier_probe_and_never_more() -> None:
    seen = staged(PROBE_ROW, REPLAYED, NO_FRAMA_C)
    assert (seen["evidence_tier"], seen["evidence_state"], seen["confirmed"]) == ("probe", "stage-replay", None)
    assert "the ledger read no output of it" in seen["evidence_note"]
    schema = json.loads(ledgerlib.read_text(ROOT / "ledger/schema/defect.json"))
    assert violations(seen, schema) == []
    # Each of these takes the tier away.
    weaker: list[tuple[dict[str, Any], dict[str, Any] | None, dict[str, Any]]] = [
        (PROBE_ROW, None, NO_FRAMA_C),
        (PROBE_ROW, {**REPLAYED, "status": "failed"}, NO_FRAMA_C),
        (PROBE_ROW, {**REPLAYED, "inputs_unchanged_since": False}, NO_FRAMA_C),
        (PROBE_ROW, {**REPLAYED, "report_written_by_the_replay": False}, NO_FRAMA_C),
        (PROBE_ROW, {**REPLAYED, "report_written_by_the_replay": None}, NO_FRAMA_C),
        (PROBE_ROW, REPLAYED, {**NO_FRAMA_C, "runs_no_frama_c_on_a_source_file": None}),
        (PROBE_ROW, REPLAYED, {**NO_FRAMA_C, "runs_no_frama_c_on_a_source_file": False}),
        # Nobody read where the script takes the mark from, or the file changed since it was read.
        (PROBE_ROW, REPLAYED, {**NO_FRAMA_C, "verdicts_computed_by_the_run": None}),
        (PROBE_ROW, REPLAYED, {**NO_FRAMA_C, "verdicts_computed_by_the_run": False}),
        ({**PROBE_ROW, "reproduced": False}, REPLAYED, NO_FRAMA_C),
        ({"id": "bug_p"}, REPLAYED, NO_FRAMA_C),
        ({**PROBE_ROW, "controls_ok": False}, REPLAYED, NO_FRAMA_C),
    ]
    for row, stage_run, script in weaker:
        other = staged(row, stage_run, script)
        assert (other["evidence_tier"], other["evidence_state"]) == (None, "no-reproducer-entry"), (row, stage_run)
        assert other["confirmed"] is None


def test_a_row_whose_file_the_script_ran_has_a_run_and_no_tier() -> None:
    script = {**NO_FRAMA_C, "runs_no_frama_c_on_a_source_file": False}
    seen = staged({**ROW, "reproducers": ["bug_x.c"], "controls": []}, REPLAYED, script, calls=[ONE_CALL])
    assert (seen["evidence_tier"], seen["evidence_state"], seen["confirmed"]) == (None, "run-by-the-stage-script", None)
    assert seen["evidence_note"].startswith("1 call of frama-c by the stage's script")
    # What the ledger ran and read itself is not replaced by what it only saw pass by.
    reads = [{"kind": "contains", "text": "0 alarms"}]
    met = [{**reads[0], "met": True}]
    folders = cast(defects.Folders, FakeFolders())
    ran = defects.record_of(
        "s-verified",
        "live_defects",
        ROW,
        {},
        folders,
        manifest(reads, reads),
        [],
        set(),
        {},
        REPLAYED,
        runs_for(met, met),
    )
    ran["stage_script_calls"] = [ONE_CALL]
    before = (ran["evidence_tier"], ran["evidence_state"], ran["evidence_note"])
    defects.stage_evidence(ran, NO_FRAMA_C)
    assert (ran["evidence_tier"], ran["evidence_state"], ran["evidence_note"]) == before == ("cli", "met", before[2])


def test_the_file_of_marks_counts_only_as_it_was_read(tmp_path: Any) -> None:
    import subprocess

    probe = tmp_path / "s-verified" / "diff" / "diff_probe.ml"
    probe.parent.mkdir(parents=True)
    probe.write_bytes(b"let reproduced = upstream x <> verified x\n")
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    blob = replays.blob_of(tmp_path, "s-verified/diff/diff_probe.ml")
    rules = {"verdicts": {"computed_in": "diff/diff_probe.ml", "blob": blob, "reading": "what was read"}}
    assert defects.verdicts_computed(tmp_path, "s-verified", {}) is None
    with pytest.raises(SystemExit, match="does not say what was read"):
        defects.verdicts_computed(tmp_path, "s-verified", {"verdicts": {**rules["verdicts"], "reading": " "}})
    assert defects.verdicts_computed(tmp_path, "s-verified", rules) is True
    probe.write_bytes(b"let reproduced = true\n")
    assert defects.verdicts_computed(tmp_path, "s-verified", rules) is False
    probe.unlink()
    assert defects.verdicts_computed(tmp_path, "s-verified", rules) is False


def test_the_three_kinds_of_record_of_a_run_are_counted_apart(built: dict[str, Any]) -> None:
    totals = built["summary"]["totals"]
    kinds = totals["rows_by_record_of_a_run"]
    assert kinds["a_command_line_run_by_the_ledger"] == sum(
        1 for file in built["files"].values() for r in file["defects"] if r["executed_run"]
    )
    assert 0 <= kinds["none_of_the_three"] <= totals["rows"]
    assert totals["evidence_tier"].get("probe", 0) <= kinds["the_replay_of_the_stage_script_that_wrote_the_report"]
    scripts = built["summary"]["stage_scripts"]
    assert scripts["calls_given_to_a_row"] + sum(scripts["calls_given_to_no_row"].values()) == scripts["calls_recorded"]
    for stage, file in built["files"].items():
        script = file["stage_script"]
        assert "calls" not in script, stage
        if script["runs_no_frama_c_on_a_source_file"] is True:
            assert script["current"] and not script["scripts_that_can_go_round_the_recorder"], stage
            assert script["calls_recorded"] > 0, stage
            assert not any(r["stage_script_calls"] for r in file["defects"]), stage


def test_a_run_of_changed_inputs_is_dropped() -> None:
    reads = [{"kind": "contains", "text": "0 alarms"}]
    committed = manifest(reads, reads)
    met = [{**reads[0], "met": True}]
    runs = runs_for(met, met)
    for entry in runs["stages"]["s-verified"]["defects"]["bug_x"]["commands"]:
        entry["inputs_sha256"] = "f" * 64
    stale = record(ROW, runs, committed)
    assert stale["executed_run"] is None and stale["runs_dropped_as_stale"] == 2
    assert stale["evidence_state"] == "not-run"


def test_commands_are_taken_as_written_or_not_at_all() -> None:
    def kinds(row: dict[str, Any]) -> list[tuple[str, str, bool]]:
        return [(c["role"], c["kind"], defects.is_runnable(c)) for c in record(row)["reproducer"]["commands"]]

    assert kinds(ROW) == [("reproducer", "cli", True), ("control", "cli", True)]
    assert kinds({"id": "a", "file": "bug_x.c", "framac_options": "-eva"}) == [("reproducer", "file-only", False)]
    assert kinds({"id": "a", "command": "frama-c @WP60 bug_x.c"}) == [("reproducer", "macro", False)]
    assert kinds({"id": "a", "command": "X=1 frama-c -load-module p.cmxs bug_x.c"}) == [("reproducer", "probe", False)]
    assert kinds({"id": "a", "command": "frama-c bug_x.c; rm -rf /"}) == [("reproducer", "other", False)]
    assert kinds({"id": "a", "command": "frama-c -eva absent.c"}) == [("reproducer", "cli", False)]
    mapping = {"id": "a", "controls": ["live/ctl_x.c"], "commands": {
        "live/bug_x.c": ["frama-c -eva bug_x.c"], "live/ctl_x.c": ["frama-c -eva ctl_x.c"]}}  # fmt: skip
    assert kinds(mapping) == [("reproducer", "cli", True), ("control", "cli", True)]


def test_manifest_commands_follow_the_rules_of_the_stage_scripts() -> None:
    data = {
        "wp_common": ["-wp-cache", "none"],
        "macros": {"@WP5": ["-wp", "-wp-timeout", "5"]},
        "common_eva_flags": ["-no-unicode", "-eva"],
        "defects": [
            {
                "id": "d",
                "reproducers": [
                    {"cwd": "sub", "cmd": ["frama-c", "-wp", "a.c"], "checks": [{"kind": "all_proved"}]},
                    {"cmd": ["frama-c", "@WP5", "a.c"], "checks": []},
                    {"cmd": ["env", "K=v", "frama-c", "-load-module", "./p.cmxs"], "checks": []},
                    {"cmd": ["bash", "-c", "frama-c a.c; true"], "checks": []},
                ],
                "controls": [],
                "exec": [{"file": "exec_a.c", "checks": [{"kind": "exit_nonzero"}]}],
            }
        ],
    }

    def argv(rules: dict[str, Any]) -> list[Any]:
        entry = defects.manifest_entries({"manifest": "diff/live/manifest.json", **rules}, data)["d"]
        return [(c["argv"], c["kind"], c["cwd"]) for c in entry["commands"]]

    appended = argv({"wp_common": "append"})
    assert appended[0] == (["frama-c", "-wp", "a.c", "-wp-cache", "none"], "cli", "diff/live/sub")
    assert appended[1][0] == ["frama-c", "-wp", "-wp-timeout", "5", "a.c", "-wp-cache", "none"]
    assert appended[2][1] == "probe" and appended[3][1] == "other"
    assert argv({"wp_common": "after-wp"})[0][0] == ["frama-c", "-wp", "-wp-cache", "none", "a.c"]
    assert argv({"common_flags": "eva"})[0][0] == ["frama-c", "-no-unicode", "-eva", "-wp", "a.c"]
    entry = defects.manifest_entries({"manifest": "diff/live/manifest.json"}, data)["d"]
    assert entry["commands"][2]["env"] == {"K": "v"}
    assert entry["exec"][0]["dir"] == "diff/live"


@pytest.mark.parametrize(
    ("check", "code", "output", "expected"),
    [
        ({"kind": "exit", "expect": 0}, 0, "", True),
        ({"kind": "exit_eq", "expect": 3}, 0, "", False),
        ({"kind": "exit_code", "code": 2}, 2, "", True),
        ({"kind": "exit_zero"}, 1, "", False),
        ({"kind": "exit_nonzero"}, 1, "", True),
        ({"kind": "exit_nonzero"}, 124, "", False),
        ({"kind": "exit_nonzero"}, 127, "", False),
        ({"kind": "timeout"}, 124, "", True),
        ({"kind": "contains", "text": "a  b"}, 0, "x a\n b y", True),
        ({"kind": "stdout_contains", "text": "zz"}, 0, "x", False),
        ({"kind": "absent", "text": "a b"}, 0, "a\nb", False),
        ({"kind": "stdout_not_contains", "text": "q"}, 0, "a", True),
        ({"kind": "regex", "pattern": "^b$"}, 0, "a\nb\n", True),
        ({"kind": "all_proved"}, 0, "[wp] Proved goals:    3 / 3", True),
        ({"kind": "all_proved"}, 0, "Proved goals: 2 / 3\nProved goals: 3 / 3", False),
        ({"kind": "all_proved"}, 0, "Proved goals: 0 / 0", False),
        ({"kind": "all_proved"}, 0, "no line", False),
        ({"kind": "not_all_proved"}, 0, "Proved goals: 2 / 3", True),
        ({"kind": "not_all_proved"}, 0, "Proved goals: 2 / 3\nProved goals: 3 / 3", False),
        ({"kind": "not_all_proved"}, 0, "no line", False),
        ({"kind": "status", "prop": "Assertion 'A'", "expect": "Valid"}, 0, "[  Valid  ] Assertion 'A'", True),
        ({"kind": "status", "prop": "Assertion 'A'", "expect": "Valid"}, 0, "[ Unknown ] Assertion 'A'", False),
        ({"kind": "status_not", "prop": "Assertion 'A'", "expect": "Valid"}, 0, "[ Unknown ] Assertion 'A'", True),
        ({"kind": "status_not", "prop": "Assertion 'A'", "expect": "Valid"}, 0, "nothing", False),
        ({"kind": "something_new"}, 0, "", None),
    ],
)
def test_checks_are_read_the_strict_way(check: dict[str, Any], code: int, output: str, expected: bool | None) -> None:
    assert defects.evaluate_check(check, code, output) is expected


def test_alias_sets_and_exact_output_are_read() -> None:
    output = "x\nMay-aliases at the end of function main: {a; b} {c}\n[alias] done"
    together = {"kind": "alias_together", "a": "a", "b": "b", "expect": True}
    assert defects.evaluate_check(together, 0, output) is True
    assert defects.evaluate_check({**together, "b": "c"}, 0, output) is False
    assert defects.evaluate_check({**together, "b": "c", "expect": False}, 0, output) is True
    assert defects.evaluate_check(together, 0, "no alias section") is False
    exact = {"kind": "stdout_eq", "text": "g=1\n"}
    assert defects.evaluate_check(exact, 0, "g=1\n\nwarning", "g=1\n") is True
    assert defects.evaluate_check(exact, 0, "g=2\n\n", "g=2\n") is False
    assert defects.sanitizer_clean("ok\n") and not defects.sanitizer_clean("x.c:3: runtime error: signed overflow")


def test_the_reproducer_runner_plans_only_what_can_be_run() -> None:
    import run_reproducers

    reads = [{"kind": "contains", "text": "0 alarms"}]
    committed = manifest(reads, reads)
    committed["commands"].append({**committed["commands"][0], "kind": "probe", "not_runnable": "x", "text": "p"})
    committed["exec"] = [{"file": "exec_x.c", "dir": "diff/live", "defines": [], "compile_flags": [], "checks": []}]
    planned = run_reproducers.jobs_of([record(ROW, None, committed)], 30)
    assert [job["argv"] for job in planned["jobs"]["commands"]] == [
        ["frama-c", "-eva", "bug_x.c"],
        ["frama-c", "-eva", "ctl_x.c"],
    ]
    assert planned["jobs"]["commands"][0]["copy_root"] == "diff/live"
    assert planned["jobs"]["commands"][0]["cwd_in_copy"] == ""
    assert [job["file"] for job in planned["jobs"]["exec"]] == ["exec_x.c"]


class HashingFolders(FakeFolders):
    def inputs_of(self, folder: str, what: Any) -> str:
        return hashlib.sha256(json.dumps([folder, what], sort_keys=True).encode()).hexdigest()


def test_the_time_a_stage_allows_a_command_is_part_of_what_it_commits() -> None:
    """A check on a timeout means nothing without the limit: the limit is run, recorded and hashed."""
    import run_reproducers

    def committed_with(limit: int | None) -> dict[str, Any]:
        reproducer: dict[str, Any] = {"cmd": ["frama-c", "bug_x.c"], "checks": [{"kind": "exit_code", "code": 124}]}
        if limit is not None:
            reproducer["timeout_sec"] = limit
        entry = {"id": "bug_x", "reproducers": [reproducer], "controls": [{"cmd": ["frama-c", "ctl_x.c"]}]}
        return defects.manifest_entries({"manifest": "diff/live/manifest.json"}, {"defects": [entry]})["bug_x"]

    def built_with(limit: int | None) -> dict[str, Any]:
        folders = cast(defects.Folders, HashingFolders())
        return defects.record_of(
            "s-verified", "live_defects", ROW, {}, folders, committed_with(limit), [], set(), {}, None, {}
        )

    three, five, none = built_with(3), built_with(5), built_with(None)
    limits = [[c["limit_seconds"] for c in r["reproducer"]["commands"]] for r in (three, five, none)]
    assert limits == [[3, None], [5, None], [None, None]]
    hashes = [r["reproducer"]["commands"][0]["inputs_sha256"] for r in (three, five, none)]
    assert len(set(hashes)) == 3
    # A command with no committed limit keeps the hash it had before limits were read.
    assert len({r["reproducer"]["commands"][1]["inputs_sha256"] for r in (three, five, none)}) == 1
    planned = run_reproducers.jobs_of([three], 300)["jobs"]
    assert [job["limit"] for job in planned["commands"]] == [3, 300]
    # A timeout that was the committed expectation still gives no tier: an exit code is not an output.
    timed_out = run_of("reproducer", "frama-c bug_x.c", [{"kind": "exit_code", "code": 124, "met": True}], 124)
    timed_out["inputs_sha256"] = hashes[0]
    runs = runs_for([], None)
    runs["stages"]["s-verified"]["defects"]["bug_x"]["commands"] = [timed_out]
    folders = cast(defects.Folders, HashingFolders())
    seen = defects.record_of(
        "s-verified", "live_defects", ROW, {}, folders, committed_with(3), [], set(), {}, None, runs
    )
    assert (seen["evidence_tier"], seen["evidence_state"]) == (None, "no-committed-expected-output")


def test_runs_are_counted_by_what_their_stage_commits_about_the_output() -> None:
    reads = [{"kind": "contains", "text": "0 alarms"}]
    with_output = record(
        ROW, runs_for([{**reads[0], "met": True}], [{**reads[0], "met": True}]), manifest(reads, reads)
    )
    exit_only = [{"kind": "exit", "expect": 0}]
    met = [{**exit_only[0], "met": True}]
    with_exit = record(ROW, runs_for(met, met), manifest(exit_only, exit_only))
    with_none = record(ROW, runs_for([], []))
    totals = defects.totals_of([with_output, with_exit, with_none])
    assert totals["command_lines_run_by_what_the_stage_commits"] == {
        "exit_code_only": 2,
        "expected_output": 2,
        "no_committed_check": 2,
    }
    assert totals["command_lines_run_that_met_a_committed_expected_output"] == 2
    assert totals["rows_by_tier_and_reproducer_kinds"] == {"None: cli": 2, "cli: cli": 1}
    assert totals["evidence_tier"] == {"None": 2, "cli": 1}


def test_the_driver_that_runs_in_the_image_needs_only_the_standard_library() -> None:
    source = ledgerlib.read_text(ROOT / "tools" / "ledger" / "reproducer_driver.py")
    imported = set(re.findall(r"(?m)^(?:import|from)\s+([\w.]+)", source))
    assert imported == {"json", "os", "shutil", "subprocess", "time", "pathlib"}


# ----------------------------------------------------------------------------- where the issue comes from

UNTRACKED = {k: v for k, v in ROW.items() if k != "github_issue"}


def linked(row: dict[str, Any], rules: dict[str, Any], names: dict[int, set[str]], catalog: list[str]) -> Any:
    folders = cast(defects.Folders, FakeFolders())
    return defects.record_of(
        "s-verified", "live_defects", row, rules, folders, None, catalog, set(), {}, None, {}, names
    )


def test_a_row_takes_the_issue_of_the_single_body_that_names_its_file() -> None:
    assert defects.row_names("bug_x", [{"files": ["live/repro_long_name.c"]}], []) == {
        "repro_long_name.c",
        "long_name.c",
    }
    seen = linked(UNTRACKED, {}, {12: {"bug_x.c"}, 13: {"other_name.c"}}, [])
    assert (seen["issue"], seen["issue_source"]) == (12, "issue-body")
    # Two bodies name it: no issue is taken.
    seen = linked(UNTRACKED, {}, {12: {"bug_x.c"}, 13: {"bug_x.c"}}, [])
    assert (seen["issue"], seen["issue_source"]) == (None, None)


def test_the_report_then_the_adapter_then_the_catalog_then_a_body() -> None:
    adapter = {"issues": {"bug_x": {"issue": 9, "reading": "why"}}}
    catalog = ["| `bug_x` | [#11](https://example.invalid/11) |"]
    bodies = {12: {"bug_x.c"}}
    assert linked(ROW, adapter, bodies, catalog)["issue_source"] == "report"
    seen = linked(UNTRACKED, adapter, bodies, catalog)
    assert (seen["issue"], seen["issue_source"]) == (9, "adapter")
    seen = linked(UNTRACKED, {}, bodies, catalog)
    assert (seen["issue"], seen["issue_source"]) == (11, "catalog")


def test_a_row_citing_an_issue_closed_as_a_duplicate_takes_the_canonical_one() -> None:
    folders = cast(defects.Folders, FakeFolders())
    catalog = ["| `bug_x` | [#11](https://example.invalid/11) |"]

    def seen(duplicates: dict[int, int]) -> Any:
        return defects.record_of(
            "s-verified", "live_defects", UNTRACKED, {}, folders, None, catalog, set(), {}, None, {}, {}, duplicates
        )

    moved = seen({11: 5})
    assert (moved["issue"], moved["issue_source"], moved["issue_closed_as_duplicate"]) == (5, "catalog", 11)
    assert "issue_closed_as_duplicate" not in seen({12: 5})


def test_a_case_that_names_its_rows_classifies_only_those() -> None:
    issues = {
        "7": {"impact": "soundness", "reach": "default", "cases": ["c1"], "evidence": "cli", "control_passed": True}
    }
    row = record(ROW)
    defects.classify(row, issues, {"c1": {"rows": ["s-verified:other"]}})
    assert row["classification"] is None and row["impact"] is None
    defects.classify(row, issues, {"c1": {"rows": ["s-verified:bug_x"]}})
    classification: Any = row.get("classification")
    assert row["impact"] == "soundness" and classification["cases"] == ["c1"]


def test_a_row_written_from_a_case_is_not_confirmed_and_is_not_run_by_the_runner(built: dict[str, Any]) -> None:
    summary = built["summary"]["package_runs"]
    assert summary["issues_classified_with_no_row"] == []
    rows = [r for f in built["files"].values() for r in f["defects"] if r["issue_source"] == "package-case"]
    assert sorted(f"{r['stage']}:{r['id']}" for r in rows) == summary["rows_written_from_a_case"]
    for row in rows:
        assert row["source"]["path"] == defects.PACKAGE_RUNS and row["classification"] is not None
        assert row["confirmed"] is None and row["evidence_tier"] is None and row["executed_run"] is None
        assert "image sha256:" in row["evidence_note"]
        assert row["reproducer"]["commands"] and not any(defects.is_runnable(c) for c in row["reproducer"]["commands"])
