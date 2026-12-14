"""Test-oracle attribution: the per-layer classification files, computed from the ablation records.

Step 7 of docs/ALIGNMENT_PLAN.md replaces the hand-written allowlists of
`dropin-integration/<layer>/ptests_classification.json` by what two records measure:

- `ledger/ablation.json` (Tier 1): the fork's layers applied one at a time on its upstream base, every step built
  and the upstream test suites run; which outputs change at which step.
- `ledger/ablation_tier2.json` (Tier 2): for each issue credited with five or more changed cases, its hunks
  reverted on the last step when no other issue's hook row claims them, and the credited cases run again.

The issue numbers come from the former lists, kept by the Tier 1 record as they were at its source commit
(`file_issues`, `credited_issues`). They stay claims, except for the cases of an issue that a Tier 2 run reverted.
A category is the ledger's computed impact of the issues named (`ledger/defects/`), or "not computed".

The files are written by `python tools/ledger/render_docs.py`, which also renders the summary and the
unattributed outputs into docs/TEST_ORACLE_ATTRIBUTION.md; `render_docs.py --check` fails when they are stale.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from ledgerlib import dump_json, read_text

TIER1 = "ledger/ablation.json"
TIER2 = "ledger/ablation_tier2.json"
DEFECTS = "ledger/defects"
DOCUMENT = "docs/TEST_ORACLE_ATTRIBUTION.md"
# A layer with a former list and no Tier 1 step of its own -> the layer whose step ends its stack (its patch is
# the union of the patches of the layers up to that one).
NO_STEP = {"unified_patch": "v4_patch"}

RULES = """\
Written by tools/ledger/attribution.py from ledger/ablation.json (Tier 1) and ledger/ablation_tier2.json
(Tier 2); run python tools/ledger/render_docs.py, do not edit.
- classifications: one entry per case (or cram test) with an output that changes at this layer's Tier 1 step
  (none for a layer with no step of its own, whose stack ends at tier1.stack_ends_at):
  its result logs ("log"), a generated output whose case it is (by name), or the cram test's output ("cram").
  differs_at_last_step: whether one of those outputs still differs from the upstream base with every layer
  applied.
- attribution: "this layer" when this layer's former list (the file at the Tier 1 record's source commit)
  names the case; "another layer" when only the former lists of credited_in name it; "issue revert" when no
  former list names it and every output of the entry goes back to the upstream base's when the hunks of one
  issue are reverted in Tier 2 (collateral_back of that issue); "none" otherwise. issues: the issue numbers
  (#N) of those entries, or the reverted issue.
- tier2: for each of those issues that Tier 2 selected, its status; for an issue it ran, the case's result:
  back (every output of the case equals the upstream base's), kept (every output equals the last step's) or
  other, or "not a credited case" when the case is not among the cases Tier 2 ran for the issue.
- category: "unattributed" when attribution is "none"; otherwise the ledger's computed impact
  (ledger/defects/, from ledger/package_cases.toml) when every issue named has exactly the same one, else
  "not computed". impacts lists each named issue's computed impacts.
- former_entries_without_a_change_here: the keys of this layer's former list with no output that changes at
  this step, and the steps where one does (changed_at).
- outputs_with_no_case: generated outputs changed at this step whose name gives no case of the run."""


def load(root: Path) -> tuple[dict[str, Any], dict[str, Any]]:
    t1: dict[str, Any] = json.loads(read_text(root / TIER1))
    t2: dict[str, Any] = json.loads(read_text(root / TIER2))
    return t1, t2


def impacts_by_issue(root: Path) -> dict[int, list[str]]:
    """issue -> the impacts the ledger computes for its rows (`classification.impacts`)."""
    out: dict[int, set[str]] = {}
    for path in sorted((root / DEFECTS).glob("*.json")):
        for row in json.loads(read_text(path)).get("defects", []):
            found = row.get("classification")
            if not found or row.get("issue") is None:
                continue
            issues = row["issue"] if isinstance(row["issue"], list) else [row["issue"]]
            for n in issues:
                out.setdefault(int(n), set()).update(found["impacts"])
    return {n: sorted(v) for n, v in out.items()}


def category(attribution: str, issues: list[int], impacts: dict[int, list[str]]) -> str:
    if attribution == "none":
        return "unattributed"
    got = [impacts.get(n) for n in issues]
    if issues and all(got) and len({tuple(g or ()) for g in got}) == 1 and len(got[0] or ()) == 1:
        return (got[0] or ["not computed"])[0]
    return "not computed"


def _tier2_cell(entry: dict[str, Any], case: str) -> str:
    if entry["status"] != "run":
        return str(entry["status"])
    result = entry.get("cases", {}).get(case)
    return str(result) if result is not None else "not a credited case"


def compute(t1: dict[str, Any], t2: dict[str, Any], impacts: dict[int, list[str]]) -> dict[str, Any]:
    """Per layer (every Tier 1 step, and the layers of NO_STEP): the entries of its classification file, and
    the indexes the document needs."""
    order = [layer["layer"] for layer in t1["layers"]]
    file_issues: dict[str, dict[str, list[int]]] = dict(t1["file_issues"])
    file_issues.update({name: t1["unified_patch_issues"] for name in NO_STEP})
    credited_in: dict[str, list[str]] = {}
    for name in order:
        for key in file_issues.get(name, {}):
            credited_in.setdefault(key, []).append(name)
    final_logs = t1["final"]["by_key"]
    generated = t1["final"]["generated"]["by_key"]
    cram = t1["final"]["cram"]["by_key"]
    tier2 = {e["issue"]: e for e in t2["issues"]}
    revert_back: dict[str, set[int]] = {}
    for e in t2["issues"]:
        for out in e.get("collateral_back", []):
            revert_back.setdefault(out, set()).add(e["issue"])

    changes: dict[str, dict[str, list[str]]] = {}  # layer -> key -> outputs changed at its step
    no_case: dict[str, list[str]] = {}
    changed_at: dict[str, list[str]] = {}
    for layer in t1["layers"]:
        name = layer["layer"]
        if "delta" not in layer:
            continue
        here = changes.setdefault(name, {})
        no_case[name] = []
        for key in layer["delta"]:
            here.setdefault(key, []).append("log")
        for out in layer["generated_delta"]:
            case = (generated.get(out) or {}).get("case")
            if case:
                here.setdefault(case, []).append(out)
            else:
                no_case[name].append(out)
        for key in layer["cram_delta"]:
            here.setdefault(key, []).append("cram")
        for key in here:
            changed_at.setdefault(key, []).append(name)

    def still_differs(key: str, outputs: list[str]) -> bool:
        return any(
            (o == "log" and key in final_logs) or (o == "cram" and key in cram) or (o in generated) for o in outputs
        )

    def entry(name: str, key: str, outputs: list[str]) -> dict[str, Any]:
        where = credited_in.get(key, [])
        if name in where:
            attribution, issues = "this layer", list(file_issues[name][key])
        elif where:
            attribution = "another layer"
            issues = sorted({n for other in where for n in file_issues[other][key]})
        else:
            outs = [key if o == "log" else o for o in outputs]
            common = set.intersection(*(revert_back.get(o, set()) for o in outs)) if "cram" not in outputs else set()
            attribution, issues = ("issue revert", sorted(common)) if common else ("none", [])
        t2_cells = {f"#{n}": _tier2_cell(tier2[n], key) for n in issues if n in tier2}
        cat = category(attribution, issues, impacts)
        if attribution == "none":
            reason = f"Tier 1: changes at {name}; no former list credits it."
        elif attribution == "issue revert":
            named = ", ".join(f"#{n}" for n in issues)
            reason = (
                f"Tier 1: changes at {name}; no former list credits it. Tier 2: back to the upstream output when "
                f"the hunks of {named} are reverted."
            )
        else:
            named = ", ".join(f"#{n}" for n in issues) or "no issue number"
            where_text = "this layer's former list" if attribution == "this layer" else ", ".join(where)
            reason = f"Tier 1: changes at {name}; credited by {where_text} ({named})."
            if t2_cells:
                reason += " Tier 2: " + ", ".join(f"{n} {v}" for n, v in t2_cells.items()) + "."
        return {
            "outputs": sorted(outputs),
            "differs_at_last_step": still_differs(key, outputs),
            "attribution": attribution,
            "credited_in": where,
            "issues": issues,
            "tier2": t2_cells,
            "impacts": {f"#{n}": impacts.get(n, []) for n in issues},
            "category": cat,
            "reason": reason,
        }

    layers: dict[str, dict[str, Any]] = {}
    steps = {layer["layer"]: layer for layer in t1["layers"]}
    for name in order + list(NO_STEP):
        if name not in file_issues and name not in changes:
            continue
        here = changes.get(name, {})
        not_cases = set(steps.get(name, {}).get("not_cases_of_this_run", []))
        layers[name] = {
            "step": steps[name]["step"] if name in steps else None,
            "stack_ends_at": NO_STEP.get(name, name),
            "former_list": name in file_issues,
            "classifications": {key: entry(name, key, outputs) for key, outputs in sorted(here.items())},
            "former_entries_without_a_change_here": {
                key: {
                    "issues": issues,
                    "changed_at": changed_at.get(key, []),
                    **({"case_of_the_run": False} if key in not_cases else {}),
                }
                for key, issues in sorted(file_issues.get(name, {}).items())
                if key not in here
            },
            "outputs_with_no_case": sorted(no_case.get(name, [])),
        }
    return {
        "order": order,
        "layers": layers,
        "revert_back": {k: sorted(v) for k, v in revert_back.items()},
        "no_case": no_case,
        "credited_in": credited_in,
        "changed_at": changed_at,
    }


def classification_file(t1: dict[str, Any], name: str, layer: dict[str, Any]) -> str:
    return dump_json(
        {
            "generated_by": "tools/ledger/attribution.py (python tools/ledger/render_docs.py)",
            "rules": RULES,
            "layer": name,
            "tier1": {
                "record": TIER1,
                "step": layer["step"],
                "stack_ends_at": layer["stack_ends_at"],
                "former_list": layer["former_list"],
                "upstream_base": t1["upstream_base"],
                "target_commit": t1["target_commit"],
                "source_commit": t1["source_commit"],
                "image": t1["image"],
            },
            "tier2": {"record": TIER2},
            "classifications": layer["classifications"],
            "former_entries_without_a_change_here": layer["former_entries_without_a_change_here"],
            "outputs_with_no_case": layer["outputs_with_no_case"],
        }
    )


def classification_files(root: Path) -> dict[str, str]:
    """dropin-integration/<layer>/ptests_classification.json -> its content, for every layer with a directory."""
    t1, t2 = load(root)
    data = compute(t1, t2, impacts_by_issue(root))
    return {
        f"dropin-integration/{name}/ptests_classification.json": classification_file(t1, name, layer)
        for name, layer in data["layers"].items()
        if (root / "dropin-integration" / name).is_dir()
    }


def allowlist(root: Path, layer: str) -> dict[str, dict[str, str]]:
    """What the layer reports of dropin-integration used as their allowlist, rebuilt from the classification files:
    every case with an attributed change at a Tier 1 step up to the end of the layer's stack, in the two buckets the
    reports count. soundness_fix holds a change whose computed impact is soundness; precision holds every other
    attributed change, most of them "not computed". A change that no former list credits is left out, so a report
    counts it as unexpected."""
    files = {
        p.parent.name: json.loads(read_text(p))
        for p in sorted((root / "dropin-integration").glob("*/ptests_classification.json"))
    }
    upto = files[files[layer]["tier1"]["stack_ends_at"]]["tier1"]["step"]
    out: dict[str, dict[str, str]] = {}
    for name, data in sorted(files.items(), key=lambda kv: kv[1]["tier1"]["step"] or 0):
        step = data["tier1"]["step"]
        if step is None or step > upto:
            continue
        for key, e in data["classifications"].items():
            if e["attribution"] != "none":
                bucket = "soundness_fix" if e["category"] == "soundness" else "precision"
                out[key] = {"category": bucket, "reason": e["reason"], "layer": name}
    return out
