"""Refresh the dated snapshot of GitHub issue states and labels (needs an authenticated `gh`).

    python tools/ledger/snapshot_issues.py 2026-12-11

The snapshot is the only source for issue counts in generated documents. A ledger build never
contacts GitHub, so the date is passed explicitly and stored with the data.

With the state and the labels, each issue keeps the names its body writes in backticks that look like
a file name or an identifier (`NAMED`): the defect ledger links a row with no issue to the one issue
whose body names the row's id or one of its source files. The evidence block that
`render_issue_evidence.py` generates in a body is not read: the ledger does not take names from its own
output.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys

import ledgerlib

REPO = "Harvester57/Frama-C-verification"
# A backticked name with no space: a file name or an identifier of seven characters or more.
NAMED = re.compile(r"`([A-Za-z_][\w.\-]{6,})`")
GENERATED = re.compile(r"<!-- BEGIN GENERATED: evidence -->.*?<!-- END GENERATED: evidence -->", re.DOTALL)


def named(body: str | None) -> list[str]:
    return sorted(set(NAMED.findall(GENERATED.sub("", body or ""))))


def main(argv: list[str]) -> int:
    if len(argv) != 1 or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", argv[0]):
        print(__doc__)
        return 2
    raw = subprocess.run(
        [
            "gh",
            "issue",
            "list",
            "--repo",
            REPO,
            "--state",
            "all",
            "--limit",
            "5000",
            "--json",
            "number,state,labels,body",
        ],
        capture_output=True,
        check=True,
    ).stdout.decode("utf-8")
    issues = sorted(
        (
            {
                "number": i["number"],
                "state": i["state"],
                "labels": sorted(lb["name"] for lb in i["labels"]),
                "named": named(i.get("body")),
            }
            for i in json.loads(raw)
        ),
        key=lambda i: i["number"],
    )
    # One issue per line keeps the committed snapshot short and its diffs readable.
    rows = ",\n".join("  " + json.dumps(issue, sort_keys=True) for issue in issues)
    header = json.dumps({"repository": REPO, "snapshot_date": argv[0]}, sort_keys=True)[1:-1]
    ledgerlib.write_text(ledgerlib.SNAPSHOT_PATH, "{\n " + header + ',\n "issues": [\n' + rows + "\n ]\n}\n")
    print(f"wrote {len(issues)} issues to {ledgerlib.SNAPSHOT_PATH.relative_to(ledgerlib.REPO_ROOT).as_posix()}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
