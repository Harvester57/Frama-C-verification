"""The class of every GitHub issue of the snapshot, as the ledger computes it (`ledger/issues.json`).

Written by `build_ledger.py` through `defects.build`. For each issue of `ledger/snapshots/github_issues.json`:

- `case`: the issue's cases of `ledger/package_cases.toml` (hand-written, or generated from a ledger row
  by `row_cases.py`), as `package_runs.py` judged their run (`ledger/package_runs.json`). The impact is
  `soundness` when one case meets its rule of Phase 3 step 6, else the classes its cases read from what
  the run shows, which may be none. Evidence `cli`.
- `probe`: no case, and every row of the issue that has a tier has tier `probe` (the stage's replay of an
  OCaml probe that calls the function directly) while no row commits a runnable `frama-c` command line.
  Phase 3 step 5: `evidence:probe`, `reach:api-only`, `impact:api-invariant`, never soundness.
- `proof`: no case and no probe, and the issue's body names a Rocq statement of the stage of one of its
  rows, whose proof replay passed. Evidence `proof`; no reach and no impact are computed.
- none of these: nothing the ledger can read classifies the issue.

`confirmed` is true when a case ran the issue's reproducer on stock Frama-C (`cli`), computed an impact,
and every case that gives the impact had its control pass (AGENTS.md, Section 1). `labels` are the
`evidence:`, `reach:` and `impact:` labels the class gives; `soundness` is computed to stay only where the
impact is `soundness`.
"""

from __future__ import annotations

from collections import Counter
from typing import Any

OUTPUT = "ledger/issues.json"
TAXONOMY = {
    "evidence": ("cli", "probe", "proof"),
    "reach": ("default", "non-default", "api-only", "dead-code"),
    "impact": (
        "soundness",
        "soundness_outside_iso_c",
        "crash",
        "hang",
        "precision",
        "rejects-valid-code",
        "api-invariant",
        "spec-disagreement",
        "cosmetic",
    ),
}


def _labels(evidence: str | None, reach: str | None, impacts: list[str]) -> list[str]:
    return (
        ([f"evidence:{evidence}"] if evidence else [])
        + ([f"reach:{reach}"] if reach else [])
        + [f"impact:{i}" for i in impacts]
    )


def build(
    snapshot: list[dict[str, Any]],
    rows: list[dict[str, Any]],
    package: dict[str, Any],
    statements: dict[str, set[str]],
    proof_replays: dict[str, bool],
) -> dict[str, Any]:
    by_issue: dict[int, list[dict[str, Any]]] = {}
    for row in rows:
        if row["issue"]:
            by_issue.setdefault(int(row["issue"]), []).append(row)
    cases = dict(package.get("cases", {})) | dict(package.get("row_cases", {}))
    classified = package.get("issues", {})
    out: dict[str, Any] = {}
    for issue in sorted(snapshot, key=lambda i: int(i["number"])):
        number = int(issue["number"])
        mine = by_issue.get(number, [])
        entry: dict[str, Any] = {
            "state": issue.get("state"),
            "github_labels": sorted(issue.get("labels", [])),
            "rows": sorted(f"{r['stage']}:{r['id']}" for r in mine),
            "source": None,
            "evidence": None,
            "reach": None,
            "impacts": [],
            "confirmed": False,
            "cases": [],
            "theorems": [],
        }
        got = classified.get(str(number))
        if got:
            impact = got["impact"]
            impacts = [impact] if isinstance(impact, str) else list(impact)
            mine_cases = [cases[c] for c in got["cases"] if c in cases]
            giving = [c for c in mine_cases if c.get("met")] or [c for c in mine_cases if c.get("impact")]
            entry.update(
                source="case",
                evidence=got["evidence"],
                reach=got["reach"],
                impacts=impacts,
                cases=list(got["cases"]),
                confirmed=bool(
                    got["evidence"] == "cli" and impacts and giving and all(c.get("control_passed") for c in giving)
                ),
                control_kind=got.get("control_kind") or ["package-patch"],
                shown_by=got.get("shown_by") or [],
            )
        else:
            tiers = {r["evidence_tier"] for r in mine if r["evidence_tier"]}
            cli = any(c["kind"] == "cli" and "not_runnable" not in c for r in mine for c in r["reproducer"]["commands"])
            named = set(issue.get("named", []))
            theorems = sorted(
                name
                for stage in sorted({r["stage"] for r in mine})
                if proof_replays.get(stage)
                for name in named & statements.get(stage, set())
            )
            entry["theorems"] = theorems
            if tiers == {"probe"} and not cli:
                entry.update(source="probe", evidence="probe", reach="api-only", impacts=["api-invariant"])
            elif theorems:
                entry.update(source="proof", evidence="proof")
        entry["labels"] = _labels(entry["evidence"], entry["reach"], entry["impacts"])
        entry["soundness"] = entry["impacts"] == ["soundness"]
        out[str(number)] = entry
    return {
        "note": "Generated by tools/ledger/build_ledger.py (tools/ledger/issue_classes.py). The class of each issue "
        "of ledger/snapshots/github_issues.json as the ledger computes it; see the module for the rules.",
        "issues": out,
    }


def totals(record: dict[str, Any]) -> dict[str, Any]:
    issues = record["issues"].values()
    carrying = [i for i in issues if "soundness" in i["github_labels"]]
    return {
        "path": OUTPUT,
        "issues": len(record["issues"]),
        "by_source": dict(sorted(Counter(str(i["source"]) for i in issues).items())),
        "impact_soundness": sum(1 for i in issues if i["soundness"]),
        "carrying_the_soundness_label": len(carrying),
        "carrying_it_and_computed_soundness": sum(1 for i in carrying if i["soundness"]),
        "carrying_it_by_class": dict(
            sorted(
                Counter(
                    "soundness"
                    if i["soundness"]
                    else ("+".join(i["impacts"]) if i["impacts"] else f"no impact ({i['source'] or 'no evidence'})")
                    for i in carrying
                ).items()
            )
        ),
        "computed_soundness_not_carrying_it": sorted(
            int(n) for n, i in record["issues"].items() if i["soundness"] and "soundness" not in i["github_labels"]
        ),
        "confirmed": sum(1 for i in issues if i["confirmed"]),
        "labels": dict(sorted(Counter(label for i in issues for label in i["labels"]).items())),
    }
