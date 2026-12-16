#!/usr/bin/env python3
"""The exit gate of Phase 5 of docs/ALIGNMENT_PLAN.md, read from the committed records of the review.

    python tools/specreview/gate.py            print the table
    python tools/specreview/gate.py --json     the same, as JSON
    python tools/specreview/gate.py --check    the survivor reviews name survivors of the committed reports,
                                               the mutation and positive reports and the digests are whole,
                                               and each one that is stale is listed in
                                               ledger/review/stale.toml

Each row of the table is computed from files under ledger/review/; nothing in it is typed by hand:

  scan         ledger/review/scan.json (tools/specreview/scan.py)
  mutation     ledger/review/mutation/<stage>.json (tools/specreview/mutate.py), and the reading of each
               survivor that the run left without an explanation, in ledger/review/survivors.toml
  witnesses    ledger/review/positive/<stage>.json (tools/specreview/positive.py)
  digests      <stage>/SPEC_DIGEST.md and ledger/review/<stage>.json (tools/specreview/digest.py)

A survivor that the run left without an explanation counts as explained only when its reading in
survivors.toml says the mutant changes nothing the statements admit (`equivalent`,
`equivalent_on_the_domain`), loses precision only (`precision_only`), or is in a model of upstream code
kept for negative witnesses (`upstream_model`). A survivor read as `spec_gap` has a follow-up in
ledger/review/followups.toml and stays on the open side of the gate, as does one read as `undecided` and
one not read at all.

A mutation or positive report is stale when the stage's sources, the tool's files or the stage's rules
differ from those it records (`mutate.py --check` and `positive.py --check` say which), and a SPEC_DIGEST.md
when a citation of this tree falls outside its file. A run takes hours, so a change to a stage does not wait
for it: the change lists the reports and digests it makes stale in ledger/review/stale.toml. On `main` and
`align/*` branches (tools/ledger/testing.py, `enforced_here`) `--check` fails on a stale record that is not
listed and on a listed one that is current; on a feature branch it prints them. Whatever the branch, it
fails on a record that is not whole: a partial run, totals that do not follow from its rows, a control that
failed, a survivor that refutes a proved statement, a digest out of its format or apart from its review.
The table counts a stale record as one to make again, never as met.
"""

from __future__ import annotations

import argparse
import json
import sys
import tomllib
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ledger"))
sys.path.insert(0, str(HERE))
import digest  # noqa: E402
import ledgerlib  # noqa: E402
import mutate  # noqa: E402
import positive  # noqa: E402
import testing  # noqa: E402

S1 = digest.SHORTLIST["S1"]
# The sample of the other stages (alignment plan, Phase 5, step 2: "a 10% sample elsewhere"): the 50
# stages less the 6 of S1 and the two kernel stages left out of the review are put in five strata, and
# the first stage of each by SHA-256 of its name is taken. tools/specreview/tests/test_gate.py redoes it.
SAMPLE_STRATA: dict[str, tuple[str, ...]] = {
    "S2 domains": (
        "octagons-verified", "gauges-verified", "gauges-term-verified", "equality-verified", "multidim-glue-verified",
        "bitwise-offsm-verified", "taint-verified", "symbolic-locs-verified", "inout-sign-verified",
    ),
    "WP": (
        "wp-backend-verified", "wp-gap-verified", "wp-qed-verified", "wp-region-why3-verified",
        "wp-vc-verified",
    ),
    "kernel, CIL and ACSL": (
        "cil-verified", "cil-transform-verified", "parser-verified", "init-scoping-verified",
        "acsl-typing-verified", "logic-eval-verified", "logic-eval-ext-verified",
    ),
    "E-ACSL and RTE": ("eacsl-verified", "eacsl-ext-verified", "rte-verified"),
    "other Eva stages and plugins": (
        "apron-glue-verified", "builtins-float-verified", "builtins-mem-verified", "domain-product-verified",
        "engine-verified", "eva-gap-verified", "eva-glue-verified", "eva-infra-verified",
        "eval-transfer-verified", "from-pdg-slicing-verified", "memexec-verified", "mthread-verified",
        "multidim-verified", "numerors-verified", "partitioning-verified", "rich-engine-verified",
        "specialized-plugins-verified", "subdivided-eval-verified", "traces-verified",
    ),
}  # fmt: skip
LEFT_OUT = ("kernel-spec-verified", "kernel-stdlib-aux-verified")
SCAN = "ledger/review/scan.json"
MUTATION_DIR = "ledger/review/mutation"
POSITIVE_DIR = "ledger/review/positive"
SURVIVORS = "ledger/review/survivors.toml"
FOLLOWUPS = "ledger/review/followups.toml"
STALE = "ledger/review/stale.toml"
STALE_FIELDS = ("report", "logged", "why", "until")
EXPLAINED = ("equivalent", "equivalent_on_the_domain", "precision_only", "upstream_model")
OPEN = ("spec_gap", "undecided")


def sample() -> list[str]:
    """The first stage of each stratum by SHA-256 of its name."""
    import hashlib

    return [min(members, key=lambda s: hashlib.sha256(s.encode()).hexdigest()) for members in SAMPLE_STRATA.values()]


def load_json(root: Path, rel: str) -> Any:
    path = root / rel
    return json.loads(ledgerlib.read_text(path)) if path.exists() else None


def survivors_to_read(report: dict[str, Any]) -> list[str]:
    """The survivors a run left without an explanation: the set `mutate.py --check --strict` fails on."""
    totals = mutate.totals_of(report["mutants"])
    return sorted(
        set(totals["survivors_unexplained"])
        | set(totals["soundness_breaking_survivors_without_an_explanation"])
        | set(totals["other_survivors_without_an_explanation"])
        | set(totals["argument_survivors_not_compared"])
    )


def readings(root: Path) -> list[dict[str, Any]]:
    path = root / SURVIVORS
    return list(tomllib.loads(ledgerlib.read_text(path)).get("survivor", [])) if path.exists() else []


def mutation_report_state(root: Path, rel: str, config: dict[str, Any]) -> tuple[list[str], list[str]]:
    """Why a committed mutation report is stale, and what is wrong with it whatever the sources: the
    checks of `mutate.py --check`, split in two. Its coverage follows from the sources, and is compared
    only when the report is current."""
    report = json.loads(ledgerlib.read_text(root / rel))
    stage = mutate.Stage(root, report["stage"], config)
    plan = stage.plan()
    stale = [
        f"{key} differs from the tracked sources"
        for key in ("source_digest", "plan_digest", "selection_digest")
        if report.get(key) != plan[key]
    ]
    if report.get("tool") != mutate.tool_digests(root, stage):
        stale.append("made with other versions of the tool's files or of the stage's rules")
    broken = []
    if report.get("partial"):
        broken.append("a partial run")
    totals = mutate.totals_of(report["mutants"])
    if report.get("totals") != totals:
        broken.append("totals do not follow from the mutants")
    if not stale and report.get("coverage") != stage.coverage(
        {r["id"] for r in report["mutants"]}, mutate.counted_ids(report["mutants"])
    ):
        broken.append("the coverage it states does not follow from its mutants and the sources")
    if (report["controls"].get("classification", "grid") == "grid") != ("grid_module" in stage.rules):
        broken.append("the stage's rules and the report disagree on whether it has a grid")
    broken += [f"control: {p}" for p in mutate.control_problems(report, False)]
    if totals["survivors_refuting_an_audited_statement_on_the_grid"]:
        broken.append("survivors refute a statement that was proved: the search is wrong")
    return stale, broken


def positive_report_state(root: Path, rel: str, config: dict[str, Any]) -> tuple[list[str], list[str]]:
    """The same split of the checks of `positive.py --check`. Which statements are top-level follows from
    the sources, and is compared only when the report is current."""
    report = json.loads(ledgerlib.read_text(root / rel))
    stage = report["stage"]
    rules = config.get("stages", {}).get(stage)
    if rules is None:
        return [], [f"the stage has no rules in {positive.CONFIG}"]
    stale = []
    if report.get("source_digest") != positive.source_digest(root, stage):
        stale.append("the sources of the stage changed")
    if report.get("tool") != positive.tool_digests(root, stage, dict(rules)):
        stale.append("made with other versions of the tool's files or of the stage's rules")
    broken = []
    if report.get("partial"):
        broken.append("a partial run")
    if report.get("totals") != positive.totals_of(report["statements"]):
        broken.append("totals do not follow from the statements")
    if not stale:
        _, audited = positive.extract_header_and_names(root, stage)
        top_level = [n for n in audited if positive.is_top_level(n, dict(rules))]
        if [r["statement"] for r in report["statements"]] != top_level:
            broken.append("its statements are not the top-level statements of the stage")
    return stale, broken


def digest_state(root: Path, stage: str) -> tuple[list[str], list[str]]:
    """The same split for a SPEC_DIGEST.md and its review: its format and the pairing with the review are
    whole or not whatever the sources; a citation of this tree that a later change has moved out of its file
    makes it stale. Upstream citations stay with `digest.py --check`, which reads them where the fork is."""
    broken, claims, upstream = digest.check_digest(root, stage, fork_present=False, tree_citations=False)
    if claims:
        broken += digest.check_review(root, stage, claims)
    stale = digest.citation_problems(root, stage, claims, upstream, fork_present=False)
    return stale, broken


def report_states(root: Path) -> dict[str, tuple[list[str], list[str]]]:
    """Every committed mutation and positive report, and every SPEC_DIGEST.md, by path: (why it is stale,
    what is wrong with it)."""
    states: dict[str, tuple[list[str], list[str]]] = {}
    mutation_config = mutate.load_config(root)
    for path in sorted((root / MUTATION_DIR).glob("*.json")):
        rel = f"{MUTATION_DIR}/{path.name}"
        states[rel] = mutation_report_state(root, rel, mutation_config)
    positive_config = positive.load_config(root)
    for path in sorted((root / POSITIVE_DIR).glob("*.json")):
        rel = f"{POSITIVE_DIR}/{path.name}"
        states[rel] = positive_report_state(root, rel, positive_config)
    for stage in digest.stages():
        states[f"{stage}/{digest.DIGEST}"] = digest_state(root, stage)
    return states


def stale_entries(root: Path) -> list[dict[str, Any]]:
    path = root / STALE
    return list(tomllib.loads(ledgerlib.read_text(path)).get("stale", [])) if path.exists() else []


def check_reports(
    root: Path, enforce: bool, states: dict[str, tuple[list[str], list[str]]] | None = None
) -> tuple[list[str], list[str]]:
    """(problems, notes). A report that is not whole is a problem on every branch, as is a malformed
    entry of stale.toml. Where `enforce` holds, a stale report that stale.toml does not list, and a listed
    report that is current, are problems too; elsewhere they are notes."""
    states = report_states(root) if states is None else states
    problems: list[str] = []
    notes: list[str] = []
    for rel, (_, broken) in states.items():
        problems += [f"{rel}: {b}" for b in broken]
    listed: dict[str, int] = {}
    for entry in stale_entries(root):
        rel = entry.get("report", "")
        missing = [f for f in STALE_FIELDS if not str(entry.get(f, "")).strip()]
        if missing:
            problems.append(f"{STALE}: the entry for {rel or '?'} has no {', '.join(missing)}")
        if rel not in states:
            problems.append(f"{STALE}: {rel or '?'} is not a committed report or digest of the review")
        listed[rel] = listed.get(rel, 0) + 1
    problems += [f"{STALE}: {rel} is listed {n} times" for rel, n in listed.items() if n > 1]
    drift = []
    for rel, (stale, _) in states.items():
        if stale and rel not in listed:
            drift.append(f"{rel}: stale ({'; '.join(stale)}) and not listed in {STALE}: make it again, or list it")
        if not stale and rel in listed:
            drift.append(f"{rel}: listed in {STALE} but current: remove the entry")
    if enforce:
        problems += drift
    else:
        notes += drift
    return problems, notes


def stale_reports(states: dict[str, tuple[list[str], list[str]]], directory: str) -> list[str]:
    """The stages whose committed report in `directory` is stale."""
    return sorted(Path(rel).stem for rel, (stale, _) in states.items() if stale and rel.startswith(directory + "/"))


def stale_digests(states: dict[str, tuple[list[str], list[str]]]) -> list[str]:
    """The stages whose SPEC_DIGEST.md is stale."""
    return sorted(
        rel.split("/")[0] for rel, (stale, _) in states.items() if stale and rel.endswith("/" + digest.DIGEST)
    )


def scan_row(root: Path) -> dict[str, Any]:
    totals = load_json(root, SCAN)["totals"]
    unclassified = sum(totals["undecided"].values())
    return {
        "item": "Scan: hits that no decision classifies",
        "value": unclassified,
        "met": unclassified == 0,
        "detail": {
            "stages": totals["stages"],
            "hits": totals["hits"],
            "decisions_by_resolution": totals["decisions_by_resolution"],
        },
    }


def mutation_rows(root: Path, states: dict[str, tuple[list[str], list[str]]]) -> list[dict[str, Any]]:
    stale = [s for s in stale_reports(states, MUTATION_DIR) if s in S1]
    read = {(r["stage"], r["id"]): r for r in readings(root)}
    per_stage: dict[str, Any] = {}
    missing = []
    open_total = 0
    for stage in S1:
        report = load_json(root, f"{MUTATION_DIR}/{stage}.json")
        if report is None or report.get("partial"):
            missing.append(stage)
            continue
        totals = report["totals"]
        to_read = survivors_to_read(report)
        verdicts: dict[str, int] = {}
        for mutant in to_read:
            verdict = read.get((stage, mutant), {}).get("verdict", "not read")
            verdicts[verdict] = verdicts.get(verdict, 0) + 1
        still_open = sum(n for v, n in verdicts.items() if v not in EXPLAINED)
        open_total += still_open
        per_stage[stage] = {
            "mutants": totals["mutants"],
            "outcomes": totals["outcomes"],
            "operations": report["coverage"]["operations"],
            "operations_with_a_mutant_of_their_own_definition_killed_or_survived": report["coverage"][
                "operations_with_a_mutant_of_their_own_definition_killed_or_survived"
            ],
            "survivors_the_run_left_without_an_explanation": len(to_read),
            "their_readings": dict(sorted(verdicts.items())),
            "soundness_only_operations": sorted(
                op for op, row in report["by_operation"].items() if row["least_precise_value_survives"]
            ),
        }
    samples = {}
    for stage in sample():
        report = load_json(root, f"{MUTATION_DIR}/{stage}.json")
        samples[stage] = None if report is None else {
            "mutants": report["totals"]["mutants"],
            "outcomes": report["totals"]["outcomes"],
            "survivors_the_run_left_without_an_explanation": len(survivors_to_read(report)),
            "partial": bool(report.get("partial")),
        }  # fmt: skip
    to_run = f", {len(stale)} to run again ({', '.join(stale)})" if stale else ""
    return [
        {
            "item": "Mutation: a report for every S1 stage, coverage stated",
            "value": f"{len(S1) - len(missing)} of {len(S1)}{to_run}",
            "met": not missing and not stale,
            "detail": {"missing": missing, "stale": stale, "stages": per_stage},
        },
        {
            "item": "Mutation: S1 survivors without an explanation (not read, spec_gap or undecided)",
            "value": f"{open_total} open"
            + (f", {len(missing)} stages without a report" if missing else "")
            + (f", {len(stale)} of the reports to run again" if stale else ""),
            "met": not missing and not stale and open_total == 0,
            "detail": {s: per_stage[s]["their_readings"] for s in per_stage},
        },
        {
            "item": "Mutation: sample of the other stages (informational)",
            "value": f"{sum(v is not None for v in samples.values())} of {len(samples)} reports",
            "met": None,
            "detail": samples,
        },
    ]


def positive_row(root: Path, states: dict[str, tuple[list[str], list[str]]]) -> dict[str, Any]:
    stale = [s for s in stale_reports(states, POSITIVE_DIR) if s in S1]
    per_stage = {}
    missing = []
    open_total = 0
    for stage in S1:
        report = load_json(root, f"{POSITIVE_DIR}/{stage}.json")
        if report is None or report.get("partial"):
            missing.append(stage)
            continue
        totals = report["totals"]
        without = totals["top_level_with_premises_and_no_witness"]
        open_total += len(without)
        per_stage[stage] = {
            "rule": report["top_level_rule"],
            "top_level": totals["top_level"],
            "by_outcome": totals["top_level_by_outcome"],
            "with_premises_and_no_witness": len(without),
        }
    return {
        "item": "Positive witnesses: S1 top-level statements with premises and no witness",
        "value": f"{open_total} without a witness"
        + (f", {len(missing)} stages without a report" if missing else "")
        + (f", {len(stale)} reports to run again ({', '.join(stale)})" if stale else ""),
        "met": not missing and not stale and open_total == 0,
        "detail": {"missing": missing, "stale": stale, "stages": per_stage},
    }


def digest_row(root: Path, states: dict[str, tuple[list[str], list[str]]]) -> dict[str, Any]:
    stale = stale_digests(states)
    per_stage = {}
    incomplete = []
    for stage in digest.stages():
        _, claims, _ = digest.check_digest(root, stage, fork_present=False, tree_citations=False)
        stale_reasons, problems = states.get(f"{stage}/{digest.DIGEST}", ([], ["not checked"]))
        problems = problems + stale_reasons
        review = load_json(root, f"{digest.REVIEW_DIR}/{stage}.json")
        if problems or review is None:
            incomplete.append(stage)
        per_stage[stage] = {
            "group": digest.group_of(stage),
            "claims": len(claims),
            "problems": len(problems),
            "by_verdict": None if review is None else review["totals"]["by_verdict"],
            "findings_by_kind": None if review is None else review["totals"]["findings_by_kind"],
        }
    return {
        "item": "SPEC_DIGEST.md reviews of the shortlist (S1, S2, S3)",
        "value": f"{len(per_stage) - len(incomplete)} of {len(per_stage)}"
        + (f", {len(stale)} to review again ({', '.join(stale)})" if stale else ""),
        "met": not incomplete,
        "detail": {"incomplete": incomplete, "stale": stale, "stages": per_stage},
    }


def table(root: Path) -> list[dict[str, Any]]:
    states = report_states(root)
    return [scan_row(root), *mutation_rows(root, states), positive_row(root, states), digest_row(root, states)]


def check(root: Path) -> list[str]:
    """Each reading names a survivor of the committed report of its stage that the run left without an
    explanation, once; an open reading names a follow-up that lists it."""
    problems = []
    followups = {
        f["id"]: f for f in tomllib.loads(ledgerlib.read_text(root / FOLLOWUPS)).get("followup", [])
    }  # fmt: skip
    seen = set()
    for entry in readings(root):
        key = (entry["stage"], entry["id"])
        if key in seen:
            problems.append(f"{key}: read twice")
        seen.add(key)
        report = load_json(root, f"{MUTATION_DIR}/{entry['stage']}.json")
        if report is None:
            problems.append(f"{key}: no committed report of {entry['stage']}")
            continue
        rows = {r["id"]: r for r in report["mutants"]}
        if entry["id"] not in survivors_to_read(report):
            problems.append(f"{key}: not a survivor the run left without an explanation")
            continue
        if rows[entry["id"]]["definition"] != entry["definition"].rpartition(".")[2]:
            problems.append(f"{key}: the report names another definition")
        if entry["verdict"] not in EXPLAINED + OPEN:
            problems.append(f"{key}: verdict {entry['verdict']!r} is not one of {EXPLAINED + OPEN}")
        if not entry.get("reason", "").strip():
            problems.append(f"{key}: no reason")
        if entry["verdict"] == "spec_gap":
            followup = followups.get(entry.get("followup", ""))
            if followup is None or entry["id"] not in followup["survivors"]:
                problems.append(f"{key}: a spec_gap needs a follow-up that lists it")
    return problems


def render(rows: list[dict[str, Any]]) -> str:
    lines = ["| Exit-gate item | Value | Status |", "| :--- | :--- | :--- |"]
    for row in rows:
        status = "informational" if row["met"] is None else ("MET" if row["met"] else "NOT MET")
        lines.append(f"| {row['item']} | {row['value']} | {status} |")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    root = ledgerlib.REPO_ROOT
    if args.check:
        states = report_states(root)
        enforce = testing.enforced_here()
        report_problems, notes = check_reports(root, enforce, states)
        problems = check(root) + report_problems
        for line in notes:
            print(f"not enforced on this branch: {line}")
        for problem in problems:
            print(problem)
        if problems:
            return 1
        listed = len(stale_entries(root))
        print(
            f"survivor readings name current survivors: {len(readings(root))}; reports whole: {len(states)}, "
            f"stale and listed in {STALE}: {listed}" + ("" if enforce else " (staleness not enforced on this branch)")
        )
        return 0
    rows = table(root)
    print(ledgerlib.dump_json(rows) if args.json else render(rows))
    return 0


if __name__ == "__main__":
    sys.exit(main())
