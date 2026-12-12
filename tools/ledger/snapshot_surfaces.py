"""Record the public surfaces that live outside this repository, so the claims inventory can list them.

    python tools/ledger/snapshot_surfaces.py [--fork ../frama-c-verified] [--packages ../frama-c]

Three surfaces carry claims about this project and are not files of this repository: the README of
the verified fork, the issues of this repository on GitHub (labels and bodies), and the report
packages prepared for upstream Frama-C in the sibling `frama-c` repository. This tool reads them
(the issues through `gh`, read-only) and writes `ledger/snapshots/external_surfaces.json`: for each surface
where it was read from, at which commit or on which day, a content hash, and the same count of
hand-typed figures and flagged wording that `claims.py` makes for the Markdown of this repository.
The labels of each issue stay in `ledger/snapshots/github_issues.json` (`snapshot_issues.py`); this
snapshot adds a hash of each body, so a later edit of an issue is visible.

The ledger build does not run this tool and needs no network: it reads the committed snapshot. The
snapshot states its date, and nothing in it is recomputed afterwards. It changes nothing on GitHub.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import claims
import ledgerlib

OUTPUT = "ledger/snapshots/external_surfaces.json"
REPOSITORY = "Harvester57/Frama-C-verification"


def _sha(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=True).stdout.strip()


def _count(texts: list[str]) -> dict[str, Any]:
    """Figures and flagged wording of some documents, as `claims.scan` finds them."""
    figures = 0
    wording: Counter[str] = Counter()
    for text in texts:
        found = claims.scan(text)
        figures += len(found["figures"])
        wording.update(entry["text"].lower() for entry in found["flagged_wording"])
    return {"figures": figures, "flagged_wording": dict(sorted(wording.items()))}


def fork_readme(fork: Path) -> dict[str, Any]:
    text = ledgerlib.read_text(fork / "README.md")
    return {
        "repository": "Harvester57/Frama-C-verified-fork",
        "file": "README.md",
        "branch": _git(fork, "rev-parse", "--abbrev-ref", "HEAD"),
        "commit": _git(fork, "log", "-1", "--format=%H", "--", "README.md"),
        "uncommitted_changes": bool(_git(fork, "status", "--short", "--", "README.md")),
        "sha256": _sha(text),
        "lines": text.count("\n"),
        **_count([text]),
    }


def github_issues(raw_out: Path | None) -> dict[str, Any]:
    listed = subprocess.run(
        [
            "gh",
            "issue",
            "list",
            "--repo",
            REPOSITORY,
            "--state",
            "all",
            "--limit",
            "2000",
            "--json",
            "number,title,state,labels,body",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    issues = sorted(json.loads(listed.stdout), key=lambda issue: issue["number"])
    if raw_out:
        raw_out.write_bytes((json.dumps(issues, indent=1) + "\n").encode("utf-8"))
    labels: Counter[str] = Counter()
    states: Counter[str] = Counter()
    rows = []
    for issue in issues:
        names = sorted(label["name"] for label in issue["labels"])
        labels.update(names)
        states[issue["state"].lower()] += 1
        rows.append({"number": issue["number"], "body_sha256": _sha(issue["body"] or "")[:16]})
    return {
        "repository": REPOSITORY,
        "issues": len(issues),
        "by_state": dict(sorted(states.items())),
        "by_label": dict(sorted(labels.items())),
        "titles_and_bodies": _count([f"{issue['title']}\n\n{issue['body'] or ''}" for issue in issues]),
        "rows": rows,
    }


def upstream_packages(repo: Path) -> dict[str, Any]:
    folder = "docs/upstream/frama-c"
    files = [f for f in ledgerlib.tracked_files(repo, f"{folder}/*.md") if f.count("/") == folder.count("/") + 1]
    texts = {f: ledgerlib.read_text(repo / f) for f in files}
    digest = hashlib.sha256()
    for name in files:
        digest.update(name.encode("utf-8") + b"\0" + _sha(texts[name]).encode("ascii") + b"\n")
    return {
        "repository": "the sibling `frama-c` checkout",
        "folder": folder,
        "commit": _git(repo, "log", "-1", "--format=%H", "--", folder),
        "uncommitted_changes": bool(_git(repo, "status", "--short", "--", folder)),
        "documents": len(files),
        "sha256_of_all": digest.hexdigest(),
        **_count(list(texts.values())),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Snapshot the public surfaces outside this repository.")
    root = ledgerlib.REPO_ROOT
    parser.add_argument("--fork", type=Path, default=root.parent / "frama-c-verified")
    parser.add_argument("--packages", type=Path, default=root.parent / "frama-c")
    parser.add_argument("--raw-issues", type=Path, help="also write the issues as returned by GitHub to this file")
    args = parser.parse_args()
    snapshot = {
        "taken_on": datetime.datetime.now(datetime.UTC).date().isoformat(),
        "note": "Read once on the day stated and not recomputed by the ledger build. Counts use tools/ledger/claims.py.",
        "fork_readme": fork_readme(args.fork),
        "github_issues": github_issues(args.raw_issues),
        "upstream_packages": upstream_packages(args.packages),
    }
    (root / OUTPUT).write_bytes(ledgerlib.dump_json(snapshot).encode("utf-8"))
    summary = {
        key: {k: v for k, v in value.items() if k != "rows"}
        for key, value in snapshot.items()
        if isinstance(value, dict)
    }
    print(json.dumps(summary, indent=1)[:3000])
    return 0


if __name__ == "__main__":
    sys.exit(main())
