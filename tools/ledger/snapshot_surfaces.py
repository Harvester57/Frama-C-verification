"""Record the public surfaces that live outside this repository, so the claims inventory can list them.

    python tools/ledger/snapshot_surfaces.py [--fork ../frama-c-verified] [--packages ../frama-c]
    python tools/ledger/snapshot_surfaces.py --check [--offline] [--fork ../frama-c-verified]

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
With `--check`, the freshly computed surfaces are compared against the committed snapshot without
rewriting it; any drift prints a field and unified diff and exits non-zero.
"""

from __future__ import annotations

import argparse
import datetime
import difflib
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
SURFACE_KEYS = ("fork_readme", "github_issues", "upstream_packages")


def _sha(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=True,
    ).stdout.strip()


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


def _is_packages_repo(repo: Path) -> bool:
    return (repo / ".git").exists() and (repo / "docs" / "upstream" / "frama-c").is_dir()


def _field_diffs(committed: Any, fresh: Any, prefix: str = "") -> list[str]:
    """Produce concise field-level differences between two JSON-like structures."""
    diffs: list[str] = []
    if isinstance(committed, dict) and isinstance(fresh, dict):
        all_keys = sorted(set(committed) | set(fresh))
        for key in all_keys:
            path = f"{prefix}.{key}" if prefix else str(key)
            if key not in committed:
                diffs.append(f"{path}: missing in committed (fresh={fresh[key]!r})")
            elif key not in fresh:
                diffs.append(f"{path}: extra in committed (committed={committed[key]!r})")
            else:
                diffs.extend(_field_diffs(committed[key], fresh[key], path))
        return diffs
    if committed != fresh:
        if isinstance(committed, list) and isinstance(fresh, list):
            diffs.append(f"{prefix}: list differs (committed len={len(committed)}, fresh len={len(fresh)})")
        else:
            diffs.append(f"{prefix}: committed={committed!r} != fresh={fresh!r}")
    return diffs


def diff_surfaces(committed: dict[str, Any], fresh: dict[str, Any]) -> tuple[list[str], str]:
    """Compare each freshly computed surface against the committed snapshot (ignoring metadata like taken_on)."""
    changed_fields: list[str] = []
    committed_subset: dict[str, Any] = {}
    fresh_subset: dict[str, Any] = {}
    for key in sorted(fresh):
        fresh_subset[key] = fresh[key]
        if key not in committed:
            changed_fields.append(f"{key}: missing from committed snapshot")
        else:
            committed_subset[key] = committed[key]
            changed_fields.extend(_field_diffs(committed[key], fresh[key], key))
    if not changed_fields:
        return [], ""
    # Omit bulky per-issue row lists from unified diff unless rows themselves changed, to keep diffs readable.
    committed_text = ledgerlib.dump_json(committed_subset).splitlines()
    fresh_text = ledgerlib.dump_json(fresh_subset).splitlines()
    unified_lines = list(
        difflib.unified_diff(
            committed_text,
            fresh_text,
            fromfile="committed (ledger/snapshots/external_surfaces.json)",
            tofile="fresh",
            lineterm="",
            n=2,
        )
    )
    if len(unified_lines) > 120:
        unified_lines = [*unified_lines[:115], f"... ({len(unified_lines) - 115} more diff lines truncated)"]
    return changed_fields, "\n".join(unified_lines)


def collect_surfaces(
    fork: Path,
    packages: Path | None,
    *,
    offline: bool = False,
    raw_issues: Path | None = None,
    packages_explicit: bool = False,
    fallback_offline_on_gh_error: bool = False,
) -> tuple[dict[str, Any], list[str]]:
    """Compute surface dicts from local checkouts (and GitHub issues unless offline)."""
    surfaces: dict[str, Any] = {}
    notes: list[str] = []

    if not fork.is_dir() or not (fork / "README.md").is_file():
        raise FileNotFoundError(f"fork README.md not found under {fork}")
    surfaces["fork_readme"] = fork_readme(fork)

    if offline:
        notes.append("github_issues: skipped (--offline)")
    else:
        try:
            surfaces["github_issues"] = github_issues(raw_issues)
        except (FileNotFoundError, subprocess.CalledProcessError) as exc:
            if not fallback_offline_on_gh_error:
                raise
            notes.append(f"github_issues: skipped (gh unavailable or offline: {exc.__class__.__name__})")

    if packages is not None and _is_packages_repo(packages):
        surfaces["upstream_packages"] = upstream_packages(packages)
    elif packages_explicit:
        raise FileNotFoundError(f"upstream packages repo not found at {packages}")
    else:
        notes.append("upstream_packages: skipped (sibling frama-c checkout not found)")

    return surfaces, notes


def check_snapshot(snapshot_path: Path, fresh: dict[str, Any]) -> tuple[bool, list[str], str]:
    """Compare fresh surfaces against a committed external_surfaces.json without modifying it."""
    if not snapshot_path.is_file():
        return False, [f"missing snapshot file: {snapshot_path}"], ""
    try:
        committed = json.loads(ledgerlib.read_text(snapshot_path))
    except json.JSONDecodeError as exc:
        return False, [f"invalid JSON in {snapshot_path}: {exc}"], ""
    if not isinstance(committed, dict):
        return False, [f"snapshot file {snapshot_path} is not a JSON object"], ""
    changed_fields, unified = diff_surfaces(committed, fresh)
    return len(changed_fields) == 0, changed_fields, unified


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Snapshot the public surfaces outside this repository.")
    parser.add_argument("--repo-root", type=Path, default=None, help="Path to Frama-C-Verification checkout.")
    parser.add_argument("--fork", type=Path, default=None, help="Path to verified fork checkout.")
    parser.add_argument("--packages", type=Path, default=None, help="Path to sibling frama-c checkout.")
    parser.add_argument("--raw-issues", type=Path, help="also write the issues as returned by GitHub to this file")
    parser.add_argument(
        "--check",
        action="store_true",
        help="compare fresh surfaces against ledger/snapshots/external_surfaces.json without rewriting it",
    )
    parser.add_argument(
        "--offline",
        action="store_true",
        help="do not query GitHub via gh; check or refresh local surfaces only",
    )
    args = parser.parse_args(argv)

    root = args.repo_root.resolve() if args.repo_root is not None else ledgerlib.REPO_ROOT
    fork = args.fork if args.fork is not None else root.parent / "frama-c-verified"
    packages_explicit = args.packages is not None
    packages = args.packages if args.packages is not None else root.parent / "frama-c"
    snapshot_path = root / OUTPUT

    if args.check:
        try:
            fresh, notes = collect_surfaces(
                fork,
                packages,
                offline=args.offline,
                raw_issues=args.raw_issues,
                packages_explicit=packages_explicit,
                fallback_offline_on_gh_error=False,
            )
        except (FileNotFoundError, subprocess.CalledProcessError) as exc:
            print(f"snapshot_surfaces --check error: {exc}", file=sys.stderr)
            return 2
        is_fresh, changed_fields, unified = check_snapshot(snapshot_path, fresh)
        if not is_fresh:
            print(f"stale: {OUTPUT}")
            for line in changed_fields:
                print(f"  diff: {line}")
            if unified:
                print(unified)
            print("external_surfaces.json is out of date: run `python tools/ledger/snapshot_surfaces.py`")
            return 1
        checked = ", ".join(sorted(fresh))
        suffix = f" ({'; '.join(notes)})" if notes else ""
        print(f"external_surfaces.json is current (checked: {checked}){suffix}")
        return 0

    existing: dict[str, Any] = {}
    if args.offline and snapshot_path.is_file():
        try:
            loaded = json.loads(ledgerlib.read_text(snapshot_path))
            if isinstance(loaded, dict):
                existing = loaded
        except json.JSONDecodeError:
            existing = {}

    surfaces, _notes = collect_surfaces(
        fork,
        packages,
        offline=args.offline,
        raw_issues=args.raw_issues,
        packages_explicit=packages_explicit,
        fallback_offline_on_gh_error=False,
    )
    snapshot: dict[str, Any] = {
        "taken_on": datetime.datetime.now(datetime.UTC).date().isoformat(),
        "note": "Read once on the day stated and not recomputed by the ledger build. Counts use tools/ledger/claims.py.",
    }
    for key in SURFACE_KEYS:
        if key in surfaces:
            snapshot[key] = surfaces[key]
        elif key in existing:
            snapshot[key] = existing[key]

    snapshot_path.parent.mkdir(parents=True, exist_ok=True)
    snapshot_path.write_bytes(ledgerlib.dump_json(snapshot).encode("utf-8"))
    summary = {
        key: {k: v for k, v in value.items() if k != "rows"}
        for key, value in snapshot.items()
        if isinstance(value, dict)
    }
    print(json.dumps(summary, indent=1)[:3000])
    return 0


if __name__ == "__main__":
    sys.exit(main())
