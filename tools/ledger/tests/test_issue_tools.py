"""Tests of the Phase 3 step 8 tools: generated row cases, their judgement, issue classes, dedup, the
evidence block and the GitHub batch plan (which is computed and never posted here)."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import dedup_sites
import issue_batch
import issue_classes
import ledgerlib
import package_runs
import pytest
import render_issue_evidence
import row_cases


def _write(folder: Path, files: dict[str, str]) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    for name, text in files.items():
        (folder / name).write_text(text, encoding="utf-8")


def test_the_generated_row_cases_are_current() -> None:
    root = ledgerlib.REPO_ROOT
    text = ledgerlib.read_text(root / row_cases.CASES)
    assert row_cases.splice(text, row_cases.render(row_cases.generate(root))) == text


@pytest.mark.parametrize(
    ("argv", "has_exec", "rule"),
    [
        (["frama-c", "-wp", "a.c"], True, "run-violates"),
        (["frama-c", "-wp", "a.c"], False, "closed-false"),
        (["frama-c", "-e-acsl", "a.c"], False, "monitor-accepts"),
        (["frama-c", "-eva", "-from", "a.c"], True, "two-runs"),
        (["frama-c", "-eva", "a.c"], True, "run-violates"),
        (["frama-c", "-print", "a.c"], True, "printer-diff"),
    ],
)
def test_the_rule_of_a_generated_case_follows_the_family(argv: list[str], has_exec: bool, rule: str) -> None:
    assert row_cases.rule_of([{"argv": argv}], has_exec) == rule


def _row_case(**extra: Any) -> dict[str, Any]:
    return {
        "id": "row-1-s-bug",
        "rule": "run-violates",
        "runs": [
            {
                "role": "reproducer",
                "argv": ["-eva", "bug.c"],
                "files": ["bug.c"],
                "checks": [{"kind": "contains", "text": "[  Valid  ] Assertion 'a'"}],
            },
            {"role": "control", "argv": ["-eva", "ctl.c"], "files": ["ctl.c"], "checks": [{"kind": "exit_zero"}]},
        ],
        "execs": [{"file": "bug.c", "defines": [], "flags": [], "checks": [{"kind": "contains", "text": "EXEC_OK"}]}],
    } | extra


def _clean_programs(stdout: str = "EXEC_OK\n") -> dict[str, str]:
    out: dict[str, str] = {}
    for cfg in package_runs.CONFIGS:
        out |= {f"p0.v0.{cfg}.build_rc": "0", f"p0.v0.{cfg}.run_rc": "0"}
        out |= {f"p0.v0.{cfg}.stdout": stdout, f"p0.v0.{cfg}.stderr": ""}
    return out


def _runs(reproducer: str, rc: int = 0) -> dict[str, str]:
    return {
        "run0.out": reproducer,
        "run0.stdout": reproducer,
        "run0.rc": str(rc),
        "run1.out": "",
        "run1.stdout": "",
        "run1.rc": "0",
    }


def test_a_generated_case_needs_a_refutable_claim_and_a_clean_witness(tmp_path: Path) -> None:
    claim = "[  Valid  ] Assertion 'a'\n"
    _write(tmp_path / "met", _runs(claim) | _clean_programs())
    seen = package_runs.judge_row(_row_case(), tmp_path / "met")
    assert (seen["met"], seen["impact"], seen["control_passed"]) == (True, "soundness", True)
    # The execution the stage commits does not show its line: no class.
    _write(tmp_path / "no-witness", _runs(claim) | _clean_programs("other\n"))
    assert package_runs.judge_row(_row_case(), tmp_path / "no-witness")["met"] is False
    # A sanitizer report in one configuration: no class.
    dirty = _clean_programs() | {"p0.v0.clang-msan.stderr": "==1==WARNING: MemorySanitizer: use-of-uninitialized\n"}
    _write(tmp_path / "dirty", _runs(claim) | dirty)
    assert package_runs.judge_row(_row_case(), tmp_path / "dirty")["met"] is False
    # Only a control is executed: no witness.
    control_only = _row_case(execs=[{"file": "ctl_bug.c", "defines": [], "flags": [], "checks": []}])
    _write(tmp_path / "control", _runs(claim) | _clean_programs())
    assert package_runs.judge_row(control_only, tmp_path / "control")["met"] is False
    # A check that states no claim (an exit code) does not make one.
    no_claim = _row_case()
    no_claim["runs"][0]["checks"] = [{"kind": "exit_zero"}]
    _write(tmp_path / "no-claim", _runs(claim) | _clean_programs())
    assert package_runs.judge_row(no_claim, tmp_path / "no-claim")["met"] is False


def test_a_generated_case_outside_iso_c_or_crashing_gets_its_own_class(tmp_path: Path) -> None:
    claim = "[  Valid  ] Assertion 'a'\n"
    iso = json.dumps([{"file": "bug.c", "gnu_rc": 0, "iso_rc": 1}])
    _write(tmp_path / "gnu", _runs(claim) | _clean_programs() | {"iso.json": iso})
    seen = package_runs.judge_row(_row_case(), tmp_path / "gnu")
    assert (seen["met"], seen["impact"]) == (False, "soundness_outside_iso_c")
    crash = _row_case()
    crash["runs"][0]["checks"] = [{"kind": "exit_nonzero"}]
    _write(tmp_path / "crash", _runs("[kernel] Frama-C aborted: internal error\n", rc=4) | _clean_programs())
    assert package_runs.judge_row(crash, tmp_path / "crash")["impact"] == "crash"


def test_a_printer_case_is_never_met_by_a_generated_case(tmp_path: Path) -> None:
    _write(tmp_path / "p", _runs("[  Valid  ] Assertion 'a'\n") | _clean_programs())
    assert package_runs.judge_row(_row_case(rule="printer-diff"), tmp_path / "p")["met"] is False


def _snapshot(number: int, labels: list[str], named: list[str] | None = None) -> dict[str, Any]:
    return {"number": number, "state": "OPEN", "labels": labels, "named": named or []}


def _row(stage: str, issue: int, tier: str | None = None, runnable: bool = False) -> dict[str, Any]:
    commands = [{"kind": "cli", "argv": ["frama-c", "-eva", "a.c"]}] if runnable else []
    return {
        "stage": stage,
        "id": f"bug_{issue}",
        "issue": issue,
        "evidence_tier": tier,
        "reproducer": {"commands": commands},
    }


def test_issue_classes_take_cases_first_then_probes_then_proofs() -> None:
    snapshot = [
        _snapshot(1, ["bug", "soundness"]),
        _snapshot(2, ["bug", "soundness"]),
        _snapshot(3, ["bug", "soundness"], ["refute_x"]),
        _snapshot(4, ["bug", "soundness"], ["refute_x"]),
        _snapshot(5, ["bug"]),
    ]
    rows = [_row("a-verified", 1), _row("b-verified", 2, "probe"), _row("c-verified", 3), _row("d-verified", 4)]
    package = {
        "issues": {
            "1": {"impact": "soundness", "reach": "default", "evidence": "cli", "cases": ["c1"], "control_kind": []},
        },
        "cases": {"c1": {"met": True, "control_passed": True}},
    }
    statements = {"c-verified": {"refute_x"}, "d-verified": {"refute_x"}}
    record = issue_classes.build(snapshot, rows, package, statements, {"c-verified": True, "d-verified": False})
    issues = record["issues"]
    assert (issues["1"]["source"], issues["1"]["soundness"], issues["1"]["confirmed"]) == ("case", True, True)
    assert issues["1"]["labels"] == ["evidence:cli", "reach:default", "impact:soundness"]
    assert issues["2"]["labels"] == ["evidence:probe", "reach:api-only", "impact:api-invariant"]
    assert (issues["3"]["source"], issues["3"]["labels"], issues["3"]["theorems"]) == (
        "proof",
        ["evidence:proof"],
        ["refute_x"],
    )
    # A statement whose stage's proof replay did not pass gives no class.
    assert (issues["4"]["source"], issues["4"]["labels"]) == (None, [])
    totals = issue_classes.totals(record)
    assert (totals["impact_soundness"], totals["carrying_the_soundness_label"]) == (1, 4)
    assert totals["computed_soundness_not_carrying_it"] == []


def test_a_probe_row_does_not_downgrade_an_issue_with_a_runnable_command() -> None:
    record = issue_classes.build([_snapshot(2, ["bug"])], [_row("b-verified", 2, "probe", runnable=True)], {}, {}, {})
    assert record["issues"]["2"]["source"] is None


OCAML = """let a x =
  x + 1

module M = struct
  let rec outer y =
    let inner z =
      z * 2
    in
    inner y
end
"""


def test_the_enclosing_function_is_the_outermost_definition_below_the_module() -> None:
    lines = OCAML.splitlines()
    assert dedup_sites.enclosing_function(lines, 2) == "a"
    assert dedup_sites.enclosing_function(lines, 7) == "outer"
    assert dedup_sites.enclosing_function(lines, 99) is None


def test_the_dedup_plan_closes_only_overlapping_sites_of_one_function() -> None:
    def issue(number: int, *labels: str, state: str = "OPEN") -> dict[str, Any]:
        return {"number": number, "labels": [{"name": lb} for lb in labels], "state": state}

    def site(lo: int, hi: int, function: str = "f") -> dict[str, Any]:
        return {"ref": None, "file": "src/a.ml", "function": function, "lines": [lo, hi]}

    issues = [issue(1), issue(2, "upstream-filed"), issue(3), issue(4), issue(5, state="CLOSED")]
    resolved = {1: site(10, 20), 2: site(15, 18), 3: site(90, 95), 4: site(40, 41, "g"), 5: site(10, 20)}
    result = dedup_sites.plan(issues, resolved)
    # The canonical issue of an overlapping group is the one filed upstream; a closed issue is not grouped.
    assert [(c["close"], c["duplicate_of"]) for c in result["closures"]] == [(1, 2)]
    assert result["same_function_other_lines"][0]["issues"] == [1, 2, 3]
    held = dedup_sites.plan(
        [issue(1, "upstream-filed"), issue(2, "upstream-filed")], {1: site(10, 20), 2: site(15, 18)}
    )
    assert held["closures"] == [] and held["held"][0]["issues"] == [1, 2]


def test_a_pair_the_owner_declined_is_listed_and_not_closed() -> None:
    def site(lo: int, hi: int) -> dict[str, Any]:
        return {"ref": None, "file": "src/a.ml", "function": "f", "lines": [lo, hi]}

    issues: list[dict[str, Any]] = [{"number": n, "labels": [], "state": "OPEN"} for n in (1, 2, 3, 4)]
    resolved = {1: site(10, 20), 2: site(15, 18), 3: site(90, 95), 4: site(92, 93)}
    ruling = {"date": "2026-12-14", "ruling": "left open"}
    rulings = {
        "closed": [{"issue": 7, "duplicate_of": 8, "file": "src/b.ml", "function": "g"} | ruling],
        # The second pair is named with another function: it is not that pair, and stays planned.
        "declined": [
            {"issue": 2, "duplicate_of": 1, "file": "src/a.ml", "function": "f"} | ruling,
            {"issue": 4, "duplicate_of": 3, "file": "src/a.ml", "function": "h"} | ruling,
        ],
    }
    result = dedup_sites.plan(issues, resolved, rulings)
    assert [(c["close"], c["duplicate_of"]) for c in result["closures"]] == [(4, 3)]
    assert [(d["close"], d["duplicate_of"], d["ruling"]) for d in result["declined"]] == [(2, 1, "left open")]
    assert result["closed"] == rulings["closed"]


def test_the_committed_rulings_and_dedup_plan_agree() -> None:
    rulings = dedup_sites.load_rulings()
    dedup = json.loads(ledgerlib.read_text(ledgerlib.REPO_ROOT / "ledger" / "issue_dedup.json"))
    declined = {r["issue"] for r in rulings["declined"]}
    assert {d["close"] for d in dedup["declined"]} == declined
    assert not declined & {c["close"] for c in dedup["closures"]}
    assert dedup["closed"] == rulings["closed"]
    assert dedup_sites.closed_duplicates() == {r["issue"]: r["duplicate_of"] for r in rulings["closed"]}


def test_the_batch_refuses_to_close_an_issue_the_plan_does_not_close() -> None:
    dedup = {
        "closures": [{"close": 4, "duplicate_of": 2}],
        "declined": [{"close": 5, "duplicate_of": 2}],
        "closed": [{"issue": 6, "duplicate_of": 2}],
    }
    assert issue_batch.unplanned_closures(dedup, [4]) == []
    assert issue_batch.unplanned_closures(dedup, [4, 5, 6, 7]) == [
        "#5 (declined)",
        "#6 (already closed)",
        "#7 (not planned)",
    ]


def test_the_evidence_block_is_replaced_not_appended_again() -> None:
    block = f"{render_issue_evidence.BEGIN}\nnew\n{render_issue_evidence.END}"
    once = render_issue_evidence.apply_block("Body.\n", block)
    assert once == f"Body.\n\n{block}\n"
    assert render_issue_evidence.apply_block(once, block) == once
    old = f"Body.\n\n{render_issue_evidence.BEGIN}\nold\n{render_issue_evidence.END}\n\nAfter.\n"
    assert render_issue_evidence.apply_block(old, block) == f"Body.\n\n{block}\n\nAfter.\n"


def test_the_committed_ledger_renders_one_block_per_covered_issue() -> None:
    data = render_issue_evidence.load()
    covered = render_issue_evidence.covered(data)
    assert covered
    for number in covered[:25]:
        text = render_issue_evidence.render(number, data)
        assert text.startswith(render_issue_evidence.BEGIN) and text.endswith(render_issue_evidence.END)
        assert text == render_issue_evidence.render(number, data)
        entry = data["issues"][str(number)]
        assert ("Confirmed: yes" in text) == entry["confirmed"]


def _data() -> dict[str, Any]:
    def entry(labels: list[str], soundness: bool, confirmed: bool, rows: list[str]) -> dict[str, Any]:
        return {
            "labels": labels,
            "soundness": soundness,
            "confirmed": confirmed,
            "rows": rows,
            "cases": [],
            "source": "case" if labels else None,
            "evidence": "cli" if labels else None,
            "reach": "default" if labels else None,
            "impacts": ["soundness"] if soundness else [],
            "theorems": [],
        }

    return {
        "issues": {
            "1": entry(["evidence:cli", "reach:default", "impact:soundness"], True, True, ["s:a"]),
            "2": entry([], False, False, ["s:b"]),
            "3": entry([], False, False, []),
            "4": entry([], False, False, ["s:d"]),
        },
        "runs": {"parts": {}, "cases": {}, "row_cases": {}},
        "rows": {
            name: {"evidence_tier": None, "evidence_state": "no-reproducer-entry", "run_records": []}
            for name in ("s:a", "s:b", "s:d")
        },
        "dedup": {
            "commit": "0123456789abcdef",
            "closures": [{"close": 4, "duplicate_of": 2, "file": "src/a.ml", "function": "f", "lines": {}}],
        },
    }


def test_the_batch_plan_removes_soundness_only_where_the_ledger_does_not_compute_it() -> None:
    live: dict[str, Any] = {
        "issues": [
            {"number": 1, "state": "OPEN", "labels": ["bug", "soundness"], "body": "One."},
            {"number": 2, "state": "OPEN", "labels": ["bug", "soundness", "reach:default"], "body": "Two."},
            {"number": 3, "state": "OPEN", "labels": ["bug", "soundness"], "body": "Three."},
            {"number": 4, "state": "OPEN", "labels": ["bug"], "body": "Four."},
            {"number": 9, "state": "OPEN", "labels": ["bug"], "body": "Not in the ledger."},
        ],
        "labels": ["bug", "soundness", "unconfirmed", "evidence:cli", "reach:default", "impact:soundness"],
    }
    result = issue_batch.plan(_data(), live)
    actions = result["actions"]
    assert actions["1"]["add"] == ["evidence:cli", "impact:soundness", "reach:default"]
    assert "remove" not in actions["1"] and actions["1"]["body"] == "append"
    assert actions["2"]["remove"] == ["reach:default", "soundness"] and actions["2"]["add"] == ["unconfirmed"]
    # An issue with no row of the ledger gets no block, but its label follows the ledger.
    assert actions["3"] == {"add": ["unconfirmed"], "remove": ["soundness"]}
    assert actions["4"]["close"]["duplicate_of"] == 2 and "src/a.ml" in actions["4"]["close"]["comment"]
    assert result["not_in_ledger"] == [9]
    assert "soundness" not in result["create_labels"]
    assert "evidence:proof" in result["create_labels"] and "unconfirmed" not in result["create_labels"]
    totals = result["totals"]
    assert (totals["carrying_soundness_after"], totals["ledger_impact_soundness"], totals["counts_equal_after"]) == (
        1,
        1,
        True,
    )
    # Once applied, the plan is empty.
    after: dict[str, Any] = {"labels": live["labels"] + result["create_labels"], "issues": []}
    for issue in live["issues"]:
        action = actions.get(str(issue["number"]), {})
        labels = (set(issue["labels"]) - set(action.get("remove", []))) | set(action.get("add", []))
        state = "CLOSED" if "close" in action else issue["state"]
        body = action.get("body_text", issue["body"])
        after["issues"].append({"number": issue["number"], "state": state, "labels": sorted(labels), "body": body})
    assert issue_batch.plan(_data(), after)["actions"] == {}


def test_the_batch_plan_restores_soundness_when_ledger_computes_it() -> None:
    live: dict[str, Any] = {
        "issues": [
            {"number": 1, "state": "OPEN", "labels": ["bug", "unconfirmed"], "body": "One."},
            {"number": 2, "state": "OPEN", "labels": ["bug", "soundness"], "body": "Two."},
        ],
        "labels": ["bug", "soundness", "unconfirmed", "evidence:cli", "reach:default", "impact:soundness"],
    }
    result = issue_batch.plan(_data(), live, ("bodies", "closures"))
    assert result["actions"]["1"]["add"] == ["evidence:cli", "impact:soundness", "reach:default", "soundness"]
    assert result["actions"]["1"]["remove"] == ["unconfirmed"]
    assert result["actions"]["2"]["remove"] == ["soundness"]
    assert result["totals"]["soundness_added"] == 1
    assert result["totals"]["soundness_removed"] == 1
    assert result["totals"]["counts_equal_after"] is True


def test_the_batch_plan_leaves_out_the_kinds_it_is_told_to_skip() -> None:
    live: dict[str, Any] = {
        "issues": [
            {"number": 2, "state": "OPEN", "labels": ["bug", "soundness"], "body": "Two."},
            {"number": 4, "state": "OPEN", "labels": ["bug"], "body": "Four."},
        ],
        "labels": ["bug", "soundness", "unconfirmed"],
    }
    result = issue_batch.plan(_data(), live, ("bodies", "closures", "unconfirmed"))
    assert result["actions"] == {"2": {"remove": ["soundness"]}}
    assert result["skipped"] == ["bodies", "closures", "unconfirmed"]


def test_an_apply_resumes_only_within_the_approved_plan() -> None:
    approved = {
        "skipped": [],
        "create_labels": ["evidence:proof"],
        "actions": {"2": {"add": ["unconfirmed"], "remove": ["soundness"], "body_sha256": "x"}},
    }
    assert issue_batch.within({"skipped": [], "create_labels": [], "actions": {}}, approved)
    half = {"skipped": [], "create_labels": [], "actions": {"2": {"remove": ["soundness"]}}}
    assert issue_batch.within(half, approved)
    more = {"skipped": [], "create_labels": [], "actions": {"2": {"remove": ["soundness", "reach:default"]}}}
    assert not issue_batch.within(more, approved)
    other_body = {"skipped": [], "create_labels": [], "actions": {"2": {"body_sha256": "y"}}}
    assert not issue_batch.within(other_body, approved)
    other_issue = {"skipped": [], "create_labels": [], "actions": {"3": {"remove": ["soundness"]}}}
    assert not issue_batch.within(other_issue, approved)


def test_the_generated_cases_were_run_on_the_committed_files() -> None:
    path = ledgerlib.REPO_ROOT / package_runs.RECORD
    if not path.exists():
        pytest.skip("no package record")
    record = json.loads(path.read_text(encoding="utf-8"))
    spec = {c["id"]: c for c in package_runs.load_cases()["case"] if c.get("generated")}
    digests: dict[str, str] = {}
    for case_id, case in record.get("row_cases", {}).items():
        folder = spec[case_id]["dir"]
        if folder not in digests:
            staged = {
                f"rows/{rel}": package_runs.sha256((ledgerlib.REPO_ROOT / rel).read_bytes())
                for rel in ledgerlib.tracked_files(ledgerlib.REPO_ROOT, f"{folder}/*")
            }
            digests[folder] = package_runs.sha256(json.dumps(staged, sort_keys=True).encode())
        assert case["inputs_sha256"] == digests[folder], case_id


def test_the_batch_plan_keeps_only_the_closures_it_is_told_to() -> None:
    live: dict[str, Any] = {
        "issues": [{"number": 4, "state": "OPEN", "labels": ["bug", "unconfirmed"], "body": "Four."}],
        "labels": ["bug", "unconfirmed"],
    }
    assert "close" in issue_batch.plan(_data(), live, ("bodies",), None)["actions"]["4"]
    kept = issue_batch.plan(_data(), live, ("bodies",), [93])
    assert kept["actions"] == {} and kept["close_only"] == [93]


def test_the_snapshot_reads_no_name_from_the_generated_block() -> None:
    import snapshot_issues

    block = f"{render_issue_evidence.BEGIN}\nx\n{render_issue_evidence.END}"
    assert snapshot_issues.GENERATED.sub("", block) == "" and render_issue_evidence.BLOCK.sub("", block) == ""
    body = "See `bug_example_name`.\n\n" + render_issue_evidence.BEGIN + "\n`ledger/package_runs.json`\n"
    body += render_issue_evidence.END + "\n"
    assert snapshot_issues.named(body) == ["bug_example_name"]
