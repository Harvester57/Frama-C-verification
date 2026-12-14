#!/usr/bin/env python3
"""The generated evidence block of a GitHub issue body (Phase 3 step 8 of docs/ALIGNMENT_PLAN.md).

    python tools/ledger/render_issue_evidence.py --issue 387     # print one block
    python tools/ledger/render_issue_evidence.py --list          # the issues that get a block

The block sits between `<!-- BEGIN GENERATED: evidence -->` and `<!-- END GENERATED: evidence -->` at the
end of the body. It is computed from committed files only, so the same ledger gives the same text:

- `ledger/issues.json`: the class of the issue (`tools/ledger/issue_classes.py`);
- `ledger/package_runs.json`: the runs of its cases of `ledger/package_cases.toml`;
- `ledger/defects/*.json`: its rows of the defect ledger and their run records.

The block says nothing of duplicates: a closure is posted as a comment (`issue_batch.py`), so the block
stays true whether or not the owner approves it.

An issue gets a block when the ledger covers it: one of its rows is in the defect ledger or one of its
cases is in `ledger/package_cases.toml`. `issue_batch.py` writes the blocks; this tool posts nothing.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from pathlib import Path
from typing import Any

import ledgerlib

BEGIN = "<!-- BEGIN GENERATED: evidence -->"
END = "<!-- END GENERATED: evidence -->"
VERSION = re.compile(r"\b(\d+\.\d+\.\d+)\b")
BLOCK = re.compile(re.escape(BEGIN) + r".*?" + re.escape(END), re.DOTALL)
CONFIRMED = (
    "Confirmed: yes. A case ran the reproducer on stock Frama-C, the run meets the rule of Phase 3 step 6 "
    "for the impact, and its control passed."
)


def load(root: Path = ledgerlib.REPO_ROOT) -> dict[str, Any]:
    def read(rel: str) -> Any:
        return json.loads((root / rel).read_text(encoding="utf-8"))

    rows: dict[str, dict[str, Any]] = {}
    for path in sorted((root / "ledger" / "defects").glob("*.json")):
        for row in read(f"ledger/defects/{path.name}").get("defects", []):
            rows[f"{row['stage']}:{row['id']}"] = row
    dedup_path = root / "ledger" / "issue_dedup.json"
    with (root / "ledger" / "package_cases.toml").open("rb") as handle:
        generated = {c["id"]: c for c in tomllib.load(handle).get("case", []) if c.get("generated")}
    return {
        "generated": generated,
        "issues": read("ledger/issues.json")["issues"],
        "runs": read("ledger/package_runs.json"),
        "rows": rows,
        "dedup": read("ledger/issue_dedup.json") if dedup_path.exists() else {},
    }


def covered(data: dict[str, Any]) -> list[int]:
    return sorted(int(n) for n, entry in data["issues"].items() if entry["rows"] or entry["cases"])


DECISIONS = {
    "met": "met",
    "outside-iso-c": "met by a program outside ISO C",
    "not-answered": "Frama-C gave no answer",
    "reproducer-differs": "stock Frama-C no longer prints what the stage commits",
    "unsound-model": "not decidable: the WP model is one the WP manual calls unsound",
    "no-generated-rule": "not decidable by a generated case: the rule needs a printed program or a monitor build",
    "no-claim": "not decidable by a generated case: the stage's checks state no claim a run can refute",
    "no-witness": "not decidable by a generated case: the stage commits no execution that could refute the claim",
    "witness-fails": "not met: the stage's execution does not refute the claim",
}
UNDECIDED = ("unsound-model", "no-generated-rule", "no-claim", "no-witness")


def _class_line(entry: dict[str, Any], cases: list[dict[str, Any]]) -> str:
    parts = []
    if entry["evidence"]:
        parts.append(f"evidence `{entry['evidence']}`")
    if entry["reach"]:
        parts.append(f"reach `{entry['reach']}`")
    if entry["impacts"]:
        parts.append("impact " + ", ".join(f"`{i}`" for i in entry["impacts"]))
    if entry["source"] == "case":
        tail = ""
        if not entry["impacts"]:
            undecided = cases and all(c.get("decision") in UNDECIDED for c in cases)
            tail = (
                "; no impact: no case of the issue can decide its rule of Phase 3 step 6"
                if undecided
                else "; no impact: no case of the issue meets its rule of Phase 3 step 6"
            )
        return "Class computed by the ledger: " + ", ".join(parts) + tail + "."
    if entry["source"] == "probe":
        return "Class computed by the ledger: " + ", ".join(parts) + " (an OCaml probe calls the function directly)."
    if entry["source"] == "proof":
        return (
            "Class computed by the ledger: evidence `proof` (a Rocq statement only); no reach and no impact are "
            "computed."
        )
    return (
        "No class is computed: no case covers the issue, none of its rows has the tier `probe`, and the issue "
        "names no Rocq statement of its rows' stages whose proof replay passed."
    )


def _run_of(runs: dict[str, Any], case: dict[str, Any]) -> str:
    part = runs["parts"].get("row_cases" if case.get("generated") else "cases", {})
    image = part.get("image") or runs.get("image") or {}
    versions = ", ".join(
        f"{name} {part[key] if key == 'frama-c' else (VERSION.findall(part[key]) or [part[key]])[-1]}"
        for key, name in (("frama-c", "Frama-C"), ("gcc", "gcc"), ("clang", "clang"))
        if part.get(key)
    )
    return f"run {part.get('date')} on `{image.get('name')}` `{image.get('id')}`" + (
        f" ({versions})" if versions else ""
    )


CONTROLS = {
    "package-patch": "the package's own patch",
    "stage-control": "the stage's control command",
}


def _witnesses(case: dict[str, Any], spec: dict[str, Any] | None) -> str:
    """The executions of a generated case, and whether they are the files Frama-C analysed."""
    if not spec or not case.get("execs"):
        return ""
    analysed = {Path(f).name for r in spec.get("runs", []) if r["role"] == "reproducer" for f in r.get("files", [])}
    witnesses = sorted(f for f, e in case["execs"].items() if not e.get("control"))
    if not witnesses:
        return ""
    names = ", ".join(f"`{Path(f).name}`" for f in witnesses)
    if all(Path(f).name in analysed for f in witnesses):
        return f"; executions: {names}, the analysed file"
    return (
        f"; executions: {names}, a file other than the analysed one, committed by the stage as its concrete "
        "witness (the ledger does not check that it transcribes the analysed program)"
    )


def _case_line(case_id: str, case: dict[str, Any], runs: dict[str, Any], spec: dict[str, Any] | None = None) -> str:
    origin = "generated from the stage's committed reproducer" if case.get("generated") else "hand-written driver"
    met = DECISIONS.get(case.get("decision") or "", "met" if case.get("met") else "not met")
    impact = f"impact `{case['impact']}`" if case.get("impact") else "no impact"
    kind = CONTROLS.get(case.get("control_kind") or "package-patch", "the control")
    control = f"control ({kind}) passed" if case.get("control_passed") else f"control ({kind}) not passed"
    return (
        f"- `{case_id}` ({origin}), rule `{case['rule']}`: {met}; {impact}; {control}"
        f"{_witnesses(case, spec)}; {_run_of(runs, case)}."
    )


def _row_line(name: str, row: dict[str, Any]) -> str:
    records = "; ".join(
        f"{r['kind']} {r['status']} {r['date']}" + (f" `{r['images'][0]}`" if r["images"] else "")
        for r in row.get("run_records", [])
    )
    tier = f"tier `{row['evidence_tier']}`" if row["evidence_tier"] else "no tier"
    return (
        f"- `{name}`: {tier}, state `{row['evidence_state']}`" + (f"; run records: {records}" if records else "") + "."
    )


def render(number: int, data: dict[str, Any]) -> str:
    entry = data["issues"][str(number)]
    runs = data["runs"]
    every = dict(runs.get("cases", {})) | dict(runs.get("row_cases", {}))
    lines = [
        BEGIN,
        "**Ledger evidence** (generated by `tools/ledger/render_issue_evidence.py` from the committed ledger; "
        "replaced, not edited, at each batch)",
        "",
        "- " + _class_line(entry, [every[c] for c in entry["cases"] if c in every]),
    ]
    if entry["confirmed"]:
        lines.append("- " + CONFIRMED)
    else:
        lines.append("- Confirmed: no.")
    if entry["cases"]:
        lines += ["", "Cases of `ledger/package_cases.toml`, runs recorded in `ledger/package_runs.json`:"]
        lines += [_case_line(c, every[c], runs, data["generated"].get(c)) for c in entry["cases"] if c in every]
    calibrating = sorted(
        c for c, case in runs.get("row_cases", {}).items() if case.get("calibrates") and case["issue"] == number
    )
    if calibrating:
        lines += ["", "Generated cases run to calibrate the hand-written ones (they give no class):"]
        lines += [_case_line(c, runs["row_cases"][c], runs, data["generated"].get(c)) for c in calibrating]
    if entry["rows"]:
        lines += ["", "Rows of the defect ledger (`ledger/defects/`):"]
        lines += [_row_line(name, data["rows"][name]) for name in entry["rows"] if name in data["rows"]]
    if entry["theorems"]:
        lines += [
            "",
            "Rocq statements named by this issue whose stage's proof replay passed: "
            + ", ".join(f"`{t}`" for t in entry["theorems"])
            + ".",
        ]
    lines.append(END)
    return "\n".join(lines)


def apply_block(body: str, block: str) -> str:
    """The body with its evidence block replaced, or appended after a blank line when it has none."""
    if BLOCK.search(body):
        return BLOCK.sub(lambda _match: block, body, count=1)
    return body.rstrip("\n") + "\n\n" + block + "\n"


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--issue", type=int)
    group.add_argument("--list", action="store_true")
    args = parser.parse_args(argv)
    data = load()
    if args.list:
        print(" ".join(str(n) for n in covered(data)))
        return 0
    if str(args.issue) not in data["issues"]:
        print(f"issue {args.issue} is not in ledger/issues.json", file=sys.stderr)
        return 1
    sys.stdout.write(render(args.issue, data) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
