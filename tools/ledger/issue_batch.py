#!/usr/bin/env python3
"""The GitHub batch of Phase 3 step 8: labels, root-cause dedup and evidence blocks. Dry run by default.

    python tools/ledger/issue_batch.py --out PLAN.json            # read GitHub, write the plan, post nothing
    python tools/ledger/issue_batch.py --apply --plan PLAN.json   # owner-approved batch only: post, then read back

The plan is computed from the committed ledger and the issues as GitHub has them now (read with `gh`):

- labels: every issue of `ledger/issues.json` gets exactly the `evidence:*`, `reach:*` and `impact:*`
  labels the ledger computes for it (`labels`), and loses any other label of those three families;
- `soundness`: removed from every issue whose computed impact is not `soundness`. It is never added;
- `unconfirmed`: added where `soundness` is removed and the ledger does not confirm the issue;
- taxonomy: every label of the enums of `ledger/schema/defect.json` that the repository lacks is created,
  with `unconfirmed` when the plan uses it;
- dedup: the closures of `ledger/issue_dedup.json` (`tools/ledger/dedup_sites.py`), each closed as a
  duplicate of its canonical issue with a comment that names the shared upstream site;
- bodies: the evidence block of `render_issue_evidence.py` is appended to, or replaces the block of, every
  issue the ledger covers.

`--apply` computes the plan again from GitHub, refuses to run when it differs from PLAN.json, posts it,
and then reads every issue back: the batch has succeeded when a new plan has no action left and the
number of issues carrying `soundness` equals the ledger's count of issues whose impact is `soundness`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

import issue_classes
import render_issue_evidence

REPOSITORY = "Harvester57/Frama-C-verification"
FAMILIES = ("evidence:", "reach:", "impact:")
DESCRIPTIONS = {
    "evidence:cli": "A C file and command line run on stock Frama-C (computed by the ledger)",
    "evidence:probe": "An OCaml probe calls the function directly (computed by the ledger)",
    "evidence:proof": "A Rocq statement only (computed by the ledger)",
    "reach:default": "Reached with default options (computed by the ledger)",
    "reach:non-default": "Reached with an opt-in option (computed by the ledger)",
    "reach:api-only": "Reached only through the OCaml API (computed by the ledger)",
    "reach:dead-code": "In code no entry point reaches (computed by the ledger)",
    "impact:soundness": "Phase 3 step 6 evidence of a soundness defect (computed by the ledger)",
    "impact:soundness_outside_iso_c": "Soundness evidence that needs a program outside ISO C (computed by the ledger)",
    "impact:crash": "Frama-C aborts with an internal error (computed by the ledger)",
    "impact:hang": "Frama-C does not terminate (computed by the ledger)",
    "impact:precision": "A result less precise than it can be (computed by the ledger)",
    "impact:rejects-valid-code": "Valid code is rejected (computed by the ledger)",
    "impact:api-invariant": "An internal invariant with no command-line trigger (computed by the ledger)",
    "impact:spec-disagreement": "Behaviour that disagrees with the documentation (computed by the ledger)",
    "impact:cosmetic": "Output or message text only (computed by the ledger)",
    "unconfirmed": "No case of the ledger has run its reproducer on stock Frama-C with a passing control",
}
COLORS = {"evidence:": "0E8A16", "reach:": "1D76DB", "impact:": "B60205", "unconfirmed": "D4C5F9"}
PAUSE_SECONDS = 1.0


def gh(args: list[str]) -> str:
    return subprocess.run(["gh", *args], capture_output=True, text=True, encoding="utf-8", check=True).stdout


def read_github() -> dict[str, Any]:
    issues = json.loads(
        gh(
            [
                "issue",
                "list",
                "--repo",
                REPOSITORY,
                "--state",
                "all",
                "--limit",
                "2000",
                "--json",
                "number,state,labels,body",
            ]
        )
    )
    labels = json.loads(gh(["label", "list", "--repo", REPOSITORY, "--limit", "500", "--json", "name"]))
    return {
        "issues": [
            {
                "number": i["number"],
                "state": i["state"],
                "labels": sorted(lb["name"] for lb in i["labels"]),
                "body": i.get("body") or "",
            }
            for i in issues
        ],
        "labels": sorted(lb["name"] for lb in labels),
    }


def taxonomy() -> list[str]:
    return [f"{family}:{value}" for family, values in issue_classes.TAXONOMY.items() for value in values]


def plan(data: dict[str, Any], live: dict[str, Any]) -> dict[str, Any]:
    """The actions that bring GitHub to the ledger. A pure function of the ledger and GitHub's state."""
    computed = data["issues"]
    dedup = data["dedup"]
    covered = set(render_issue_evidence.covered(data))
    closures = {c["close"]: c for c in dedup.get("closures", [])}
    actions: dict[str, Any] = {}
    not_in_ledger = []
    for issue in sorted(live["issues"], key=lambda i: i["number"]):
        number = issue["number"]
        entry = computed.get(str(number))
        if entry is None:
            not_in_ledger.append(number)
            continue
        have = set(issue["labels"])
        want_family = set(entry["labels"])
        have_family = {lb for lb in have if lb.startswith(FAMILIES)}
        add = sorted(want_family - have_family)
        remove = sorted(have_family - want_family)
        if "soundness" in have and not entry["soundness"]:
            remove.append("soundness")
            if not entry["confirmed"] and "unconfirmed" not in have:
                add.append("unconfirmed")
        assert "soundness" not in add
        action: dict[str, Any] = {}
        if add:
            action["add"] = sorted(add)
        if remove:
            action["remove"] = sorted(remove)
        if number in covered:
            block = render_issue_evidence.render(number, data)
            body = render_issue_evidence.apply_block(issue["body"], block)
            if body != issue["body"]:
                action["body"] = "replace" if render_issue_evidence.BLOCK.search(issue["body"]) else "append"
                action["body_text"] = body
        closure = closures.get(number)
        if closure and issue["state"] == "OPEN":
            action["close"] = {
                "duplicate_of": closure["duplicate_of"],
                "comment": (
                    f"Duplicate of #{closure['duplicate_of']}: both name the upstream site "
                    f"`{closure['file']}`, `{closure['function']}` (upstream commit "
                    f"{str(dedup.get('commit'))[:10]}), and AGENTS.md Section 1 keeps one issue per root cause. "
                    "The rows of this issue stay in the ledger as symptoms of that site."
                ),
            }
        if action:
            actions[str(number)] = action
    used = {lb for a in actions.values() for lb in a.get("add", [])}
    create = sorted(lb for lb in set(taxonomy()) | (used & {"unconfirmed"}) if lb not in live["labels"])
    after = {}
    for issue in live["issues"]:
        labels = set(issue["labels"])
        action = actions.get(str(issue["number"]), {})
        labels = (labels - set(action.get("remove", []))) | set(action.get("add", []))
        after[issue["number"]] = labels
    ledger_count = sum(1 for e in computed.values() if e["soundness"])
    carrying_after = sorted(n for n, labels in after.items() if "soundness" in labels)
    return {
        "repository": REPOSITORY,
        "create_labels": create,
        "actions": actions,
        "not_in_ledger": not_in_ledger,
        "totals": {
            "issues_read": len(live["issues"]),
            "issues_with_an_action": len(actions),
            "label_additions": sum(len(a.get("add", [])) for a in actions.values()),
            "label_removals": sum(len(a.get("remove", [])) for a in actions.values()),
            "soundness_removed": sum("soundness" in a.get("remove", []) for a in actions.values()),
            "unconfirmed_added": sum("unconfirmed" in a.get("add", []) for a in actions.values()),
            "bodies_appended": sum(a.get("body") == "append" for a in actions.values()),
            "bodies_replaced": sum(a.get("body") == "replace" for a in actions.values()),
            "closures": sum("close" in a for a in actions.values()),
            "carrying_soundness_before": sum(1 for i in live["issues"] if "soundness" in i["labels"]),
            "carrying_soundness_after": len(carrying_after),
            "ledger_impact_soundness": ledger_count,
            "counts_equal_after": len(carrying_after) == ledger_count,
        },
    }


def summary(result: dict[str, Any]) -> str:
    lines = [f"{k}: {v}" for k, v in result["totals"].items()]
    lines.append(f"create_labels: {', '.join(result['create_labels']) or 'none'}")
    if result["not_in_ledger"]:
        lines.append(f"issues not in the ledger snapshot (left as they are): {result['not_in_ledger']}")
    return "\n".join(lines)


def without_text(result: dict[str, Any]) -> dict[str, Any]:
    """The plan as compared between the dry run and the apply run (bodies by their digest)."""
    out = json.loads(json.dumps(result))
    for action in out["actions"].values():
        if "body_text" in action:
            action["body_sha256"] = hashlib.sha256(action.pop("body_text").encode("utf-8")).hexdigest()
    return out


def apply(result: dict[str, Any]) -> None:
    for name in result["create_labels"]:
        family = next((f for f in COLORS if name.startswith(f)), "unconfirmed")
        gh(
            [
                "label",
                "create",
                name,
                "--repo",
                REPOSITORY,
                "--color",
                COLORS[family],
                "--description",
                DESCRIPTIONS.get(name, "Computed by the ledger"),
            ]
        )
        time.sleep(PAUSE_SECONDS)
    for number, action in sorted(result["actions"].items(), key=lambda kv: int(kv[0])):
        args = ["issue", "edit", number, "--repo", REPOSITORY]
        if action.get("add"):
            args += ["--add-label", ",".join(action["add"])]
        if action.get("remove"):
            args += ["--remove-label", ",".join(action["remove"])]
        body_file = None
        if "body_text" in action:
            with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False, encoding="utf-8", newline="\n") as handle:
                handle.write(action["body_text"])
                body_file = handle.name
            args += ["--body-file", body_file]
        if len(args) > 5:
            gh(args)
            time.sleep(PAUSE_SECONDS)
        if body_file:
            Path(body_file).unlink()
        if "close" in action:
            gh(["issue", "comment", number, "--repo", REPOSITORY, "--body", action["close"]["comment"]])
            gh(
                [
                    "issue",
                    "close",
                    number,
                    "--repo",
                    REPOSITORY,
                    "--duplicate-of",
                    str(action["close"]["duplicate_of"]),
                ]
            )
            time.sleep(PAUSE_SECONDS)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("--out", type=Path, help="write the plan (with the new bodies) here")
    parser.add_argument("--apply", action="store_true", help="post the plan: owner-approved batch only")
    parser.add_argument("--plan", type=Path, help="with --apply: the dry run's plan, which must still hold")
    args = parser.parse_args(argv)
    data = render_issue_evidence.load()
    result = plan(data, read_github())
    if not args.apply:
        if args.out:
            args.out.write_text(json.dumps(result, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        print(summary(result))
        print("dry run: nothing was posted")
        return 0
    if not args.plan:
        parser.error("--apply needs --plan, the output of a dry run")
    approved = json.loads(args.plan.read_text(encoding="utf-8"))
    if without_text(approved) != without_text(result):
        print("GitHub or the ledger changed since the dry run: run it again and have the new plan approved.")
        return 1
    apply(result)
    after = plan(data, read_github())
    print(summary(after))
    left = after["totals"]["issues_with_an_action"] or after["create_labels"]
    if left or not after["totals"]["counts_equal_after"]:
        print("read-back: the plan is not complete; see above")
        return 1
    print("read-back: no action left; the soundness label count equals the ledger's count")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
