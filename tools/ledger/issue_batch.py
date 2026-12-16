#!/usr/bin/env python3
"""The GitHub batch of Phase 3 step 8: labels, root-cause dedup and evidence blocks. Dry run by default.

    python tools/ledger/issue_batch.py --out PLAN.json [--skip closures,unconfirmed,bodies] [--close 93,...]
    python tools/ledger/issue_batch.py --apply --plan PLAN.json [--canary N]   # owner-approved batch only

The plan is computed from the committed ledger and the issues as GitHub has them now (read with `gh`):

- labels: every issue of `ledger/issues.json` gets exactly the `evidence:*`, `reach:*` and `impact:*`
  labels the ledger computes for it (`labels`), and loses any other label of those three families;
- `soundness`: carried on an issue exactly when the ledger computes the impact `soundness` for it
  (removed when another impact or none is computed; restored when a case later computes `soundness`,
  never added by hand);
- `unconfirmed`: an open issue carries it exactly when the ledger does not confirm the issue;
- taxonomy: every label of the enums of `ledger/schema/defect.json` that the repository lacks is created,
  with `unconfirmed` when the plan uses it;
- dedup: the closures of `ledger/issue_dedup.json` (`tools/ledger/dedup_sites.py`), each closed as a
  duplicate of its canonical issue with a comment that names the shared upstream site. A pair the owner
  declined (`ledger/issue_dedup_rulings.toml`) is listed there under `declined`, not as a closure;
- bodies: the evidence block of `render_issue_evidence.py` is appended to, or replaces the block of, every
  issue the ledger covers.

`--skip` leaves out whole kinds of action and `--close` keeps only the closures of the issues it names,
so that an approval can exclude them; both are recorded in the plan. `--close` refuses an issue that
the dedup plan does not close. `--canary N` posts the actions of
issue N only and reads that issue back, before the rest is posted. `--apply` computes the
plan again from GitHub and runs only when every action left is one of PLAN.json (a run stopped half way
resumes with the same PLAN.json); a write refused for its rate is retried after a pause. It then reads
every issue back: the batch has succeeded when a new plan has no action left and the number of issues
carrying `soundness` equals the ledger's count of issues whose impact is `soundness`.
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
KINDS = ("closures", "unconfirmed", "bodies")
RATE = ("rate limit", "secondary rate", "HTTP 403", "HTTP 429", "submitted too quickly", "timeout", "HTTP 502")


def gh(args: list[str]) -> str:
    return subprocess.run(["gh", *args], capture_output=True, text=True, encoding="utf-8", check=True).stdout


def gh_write(args: list[str], attempts: int = 6) -> None:
    """One write, retried after a growing pause when GitHub refuses it for its rate."""
    for attempt in range(attempts):
        try:
            gh(args)
            time.sleep(PAUSE_SECONDS)
            return
        except subprocess.CalledProcessError as error:
            text = (error.stderr or "") + (error.stdout or "")
            if attempt + 1 == attempts or not any(mark in text for mark in RATE):
                raise
            time.sleep(min(60 * 2**attempt, 900))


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


MAX_BODY = 65536


def unplanned_closures(dedup: dict[str, Any], numbers: list[int]) -> list[str]:
    """The issues of `--close` that `ledger/issue_dedup.json` does not plan to close, each with why."""
    planned = {c["close"] for c in dedup.get("closures", [])}
    ruled = {r["close"]: "declined" for r in dedup.get("declined", [])} | {
        r["issue"]: "already closed" for r in dedup.get("closed", [])
    }
    return [f"#{n} ({ruled.get(n, 'not planned')})" for n in numbers if n not in planned]


def plan(
    data: dict[str, Any], live: dict[str, Any], skip: tuple[str, ...] = (), close_only: list[int] | None = None
) -> dict[str, Any]:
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
        if entry["soundness"] and "soundness" not in have:
            add.append("soundness")
        elif "soundness" in have and not entry["soundness"]:
            remove.append("soundness")
        if "unconfirmed" not in skip and issue["state"] == "OPEN":
            if not entry["confirmed"] and "unconfirmed" not in have:
                add.append("unconfirmed")
            elif entry["confirmed"] and "unconfirmed" in have:
                remove.append("unconfirmed")
        assert ("soundness" in add) <= bool(entry["soundness"])
        action: dict[str, Any] = {}
        if add:
            action["add"] = sorted(add)
        if remove:
            action["remove"] = sorted(remove)
        if number in covered and "bodies" not in skip:
            block = render_issue_evidence.render(number, data)
            body = render_issue_evidence.apply_block(issue["body"], block)
            if body != issue["body"]:
                action["body"] = "replace" if render_issue_evidence.BLOCK.search(issue["body"]) else "append"
                action["body_text"] = body
        closure = closures.get(number)
        if (
            closure
            and issue["state"] == "OPEN"
            and "closures" not in skip
            and (close_only is None or number in close_only)
        ):
            lines = closure.get("lines") or {}
            refs = ", ".join(
                f"#{n} lines {lo}-{hi}" for n, (lo, hi) in sorted(lines.items(), key=lambda kv: int(kv[0]))
            )
            action["close"] = {
                "duplicate_of": closure["duplicate_of"],
                "comment": (
                    f"Closed as a duplicate of #{closure['duplicate_of']}: the first upstream reference of both "
                    f"bodies resolves to `{closure['file']}`, function `{closure['function']}`, at overlapping lines "
                    f"({refs}; upstream commit {str(dedup.get('commit'))[:10]}), and AGENTS.md Section 1 keeps one "
                    "issue per root cause. The rows of this issue stay in the ledger as symptoms of that site."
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
    for number, action in actions.items():
        if len(action.get("body_text", "")) >= MAX_BODY:
            raise SystemExit(f"#{number}: the new body is longer than GitHub accepts ({MAX_BODY} characters)")
    ledger_count = sum(1 for e in computed.values() if e["soundness"])
    carrying_after = sorted(n for n, labels in after.items() if "soundness" in labels)
    return {
        "repository": REPOSITORY,
        "skipped": sorted(skip),
        "close_only": sorted(close_only) if close_only is not None else None,
        "create_labels": create,
        "actions": actions,
        "not_in_ledger": not_in_ledger,
        "totals": {
            "issues_read": len(live["issues"]),
            "issues_with_an_action": len(actions),
            "label_additions": sum(len(a.get("add", [])) for a in actions.values()),
            "label_removals": sum(len(a.get("remove", [])) for a in actions.values()),
            "soundness_added": sum("soundness" in a.get("add", []) for a in actions.values()),
            "soundness_removed": sum("soundness" in a.get("remove", []) for a in actions.values()),
            "unconfirmed_added": sum("unconfirmed" in a.get("add", []) for a in actions.values()),
            "unconfirmed_removed": sum("unconfirmed" in a.get("remove", []) for a in actions.values()),
            "bodies_appended": sum(a.get("body") == "append" for a in actions.values()),
            "bodies_replaced": sum(a.get("body") == "replace" for a in actions.values()),
            "closures": sum("close" in a for a in actions.values()),
            "longest_body": max((len(a["body_text"]) for a in actions.values() if "body_text" in a), default=0),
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


def within(fresh: dict[str, Any], approved: dict[str, Any]) -> bool:
    """Every action left in the fresh plan is one of the approved plan (both without the body texts)."""
    if fresh["skipped"] != approved["skipped"] or fresh.get("close_only") != approved.get("close_only"):
        return False
    if not set(fresh["create_labels"]) <= set(approved["create_labels"]):
        return False
    for number, action in fresh["actions"].items():
        mine = approved["actions"].get(number)
        if mine is None:
            return False
        if not set(action.get("add", [])) <= set(mine.get("add", [])):
            return False
        if not set(action.get("remove", [])) <= set(mine.get("remove", [])):
            return False
        if "body_sha256" in action and action["body_sha256"] != mine.get("body_sha256"):
            return False
        if "close" in action and action["close"] != mine.get("close"):
            return False
    return True


def apply(result: dict[str, Any]) -> None:
    for name in result["create_labels"]:
        family = next((f for f in COLORS if name.startswith(f)), "unconfirmed")
        gh_write(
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
        try:
            if len(args) > 5:
                gh_write(args)
        finally:
            if body_file:
                Path(body_file).unlink()
        if "close" in action:
            gh_write(
                [
                    "issue",
                    "close",
                    number,
                    "--repo",
                    REPOSITORY,
                    "--duplicate-of",
                    str(action["close"]["duplicate_of"]),
                    "--comment",
                    action["close"]["comment"],
                ]
            )


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("--out", type=Path, help="write the plan (with the new bodies) here")
    parser.add_argument("--skip", default="", help=f"comma-separated kinds of action to leave out: {', '.join(KINDS)}")
    parser.add_argument("--close", default=None, help="comma-separated issues: keep only their closures")
    parser.add_argument("--apply", action="store_true", help="post the plan: owner-approved batch only")
    parser.add_argument("--plan", type=Path, help="with --apply: the approved dry run's plan")
    parser.add_argument("--canary", type=int, help="with --apply: post the actions of this one issue only")
    args = parser.parse_args(argv)
    data = render_issue_evidence.load()
    if args.apply:
        if not args.plan:
            parser.error("--apply needs --plan, the output of a dry run")
        approved = json.loads(args.plan.read_text(encoding="utf-8"))
        skip = tuple(approved["skipped"])
        close_only = approved.get("close_only")
    else:
        skip = tuple(sorted(k for k in args.skip.split(",") if k))
        unknown = set(skip) - set(KINDS)
        if unknown:
            parser.error(f"unknown kinds to skip: {sorted(unknown)}")
        close_only = sorted(int(n) for n in args.close.split(",") if n) if args.close is not None else None
        refused = unplanned_closures(data["dedup"], close_only or [])
        if refused:
            parser.error("--close names issues the dedup plan does not close: " + "; ".join(refused))
    result = plan(data, read_github(), skip, close_only)
    if not args.apply:
        if args.out:
            args.out.write_text(json.dumps(result, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        print(summary(result))
        print("dry run: nothing was posted")
        return 0
    if not within(without_text(result), without_text(approved)):
        print("GitHub or the ledger changed since the dry run: run it again and have the new plan approved.")
        return 1
    if args.canary is not None:
        mine = result["actions"].get(str(args.canary))
        if mine is None:
            print(f"#{args.canary} has no action left")
            return 1
        apply(result | {"actions": {str(args.canary): mine}})
        left = plan(data, read_github(), skip, close_only)["actions"].get(str(args.canary))
        print(f"canary #{args.canary}: " + ("no action left" if not left else f"left: {sorted(left)}"))
        return 0 if not left else 1
    apply(result)
    after = plan(data, read_github(), skip, close_only)
    print(summary(after))
    left = after["totals"]["issues_with_an_action"] or after["create_labels"]
    if left or not after["totals"]["counts_equal_after"]:
        print("read-back: the plan is not complete; see above")
        return 1
    print("read-back: no action left; the soundness label count equals the ledger's count")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
