#!/usr/bin/env python3
"""Group GitHub issues by the upstream code site their body names first (AGENTS.md, Section 1).

    python tools/ledger/dedup_sites.py --issues ISSUES.json --fork ../frama-c-verified [--commit 438c6df4c2]

ISSUES.json is the output of `gh issue list --state all --json number,title,labels,state,body`. The first
`file:line` reference of each body (an OCaml, C or Why3 file of Frama-C) is resolved in the upstream tree
at the commit (read with `git show`, nothing is checked out): the file by its path or, failing that, by
the longest matching suffix of its path; the function as the outermost `let` or `and` definition whose
block holds the line, below the nearest `module`, `struct` or `functor` line. Two issues whose first
site resolves to the same file and function, at line ranges that overlap, have one root-cause site, and
the generated plan closes all but one of them as duplicates of it: the canonical issue is the one filed
upstream, else the lowest number. Issues of one function at lines apart are listed for review and not
closed (a long function holds several defects). A group with two issues filed upstream is listed and not
closed: each has its own upstream report. Closed issues are not grouped.

The owner's rulings (`ledger/issue_dedup_rulings.toml`) are read last: a closure whose issue, canonical
issue, file and function match a `declined` ruling is listed under `declined` and not planned, and the
`closed` rulings are copied as they are.

Nothing is posted; the plan is printed as JSON (`issue_batch.py` reads it).
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any

import snapshot_issues

RULINGS = Path(__file__).resolve().parents[2] / "ledger" / "issue_dedup_rulings.toml"
RULING_KEYS = ("issue", "duplicate_of", "file", "function", "date", "ruling")

REF = re.compile(r"`?((?:[\w.-]+/)*[\w.-]+\.(?:mli?|mll|mly|c|h|mlw|why)):~?(\d+)(?:\s*[-\u2013]\s*(\d+))?")
HEADER = re.compile(r"^(\s*)(?:let|and)\s+(?:rec\s+)?(?:\(\s*)?([a-z_][\w']*)")
BOUNDARY = re.compile(r"^\s*(?:module\b|struct\b|functor\b|end\b)|=\s*struct\s*$")


def tree_files(fork: Path, commit: str) -> list[str]:
    out = subprocess.run(
        ["git", "-C", str(fork), "ls-tree", "-r", "--name-only", commit], capture_output=True, text=True, check=True
    ).stdout
    return [p for p in out.splitlines() if p]


def resolve_path(ref: str, files: list[str]) -> str | None:
    if ref in files:
        return ref
    parts = ref.split("/")
    best: tuple[int, list[str]] = (0, [])
    for path in files:
        theirs = path.split("/")
        if theirs[-1].lower() != parts[-1].lower():
            continue
        common = 1
        while common < min(len(parts), len(theirs)) and parts[-1 - common] == theirs[-1 - common]:
            common += 1
        if common > best[0]:
            best = (common, [path])
        elif common == best[0]:
            best[1].append(path)
    return best[1][0] if len(best[1]) == 1 else None


def enclosing_function(lines: list[str], line: int) -> str | None:
    """The outermost definition whose block holds the line (1-based), below the nearest module boundary."""
    if not 1 <= line <= len(lines):
        return None
    target = line - 1
    floor = None
    found = None
    for i in range(target, -1, -1):
        text = lines[i]
        if not text.strip():
            continue
        indent = len(text) - len(text.lstrip())
        if floor is not None and indent >= floor:
            continue
        match = HEADER.match(text)
        if match:
            found = match.group(2)
            floor = indent
            if indent == 0:
                break
            continue
        if BOUNDARY.search(text) and found is not None:
            break
        if floor is None or indent < floor:
            floor = indent
    return found


def sites(issues: list[dict[str, Any]], fork: Path, commit: str) -> dict[int, dict[str, Any]]:
    files = tree_files(fork, commit)
    cache: dict[str, list[str]] = {}
    out: dict[int, dict[str, Any]] = {}
    for issue in issues:
        match = REF.search(snapshot_issues.GENERATED.sub("", issue.get("body") or ""))
        entry: dict[str, Any] = {"ref": None, "file": None, "function": None, "lines": None}
        if match:
            ref, line = match.group(1), int(match.group(2))
            last = int(match.group(3)) if match.group(3) and int(match.group(3)) >= line else line
            entry["ref"] = f"{ref}:{line}" + (f"-{last}" if last != line else "")
            entry["lines"] = [line, last]
            path = resolve_path(ref, files)
            entry["file"] = path
            if path and path.endswith((".ml", ".mll", ".mly")):
                if path not in cache:
                    blob = subprocess.run(
                        ["git", "-C", str(fork), "show", f"{commit}:{path}"], capture_output=True, check=True
                    ).stdout
                    cache[path] = blob.decode("utf-8", "replace").splitlines()
                entry["function"] = enclosing_function(cache[path], line)
        out[int(issue["number"])] = entry
    return out


def load_rulings(path: Path = RULINGS) -> dict[str, list[dict[str, Any]]]:
    """The owner's `closed` and `declined` rulings; each names its pair in full and says when and why."""
    if not path.exists():
        return {"closed": [], "declined": []}
    with path.open("rb") as handle:
        data = tomllib.load(handle)
    unknown = sorted(set(data) - {"closed", "declined"})
    if unknown:
        raise SystemExit(f"{path.name}: unknown tables {unknown}")
    out: dict[str, list[dict[str, Any]]] = {}
    seen: set[int] = set()
    for kind in ("closed", "declined"):
        out[kind] = []
        for entry in data.get(kind, []):
            if set(entry) != set(RULING_KEYS) or not all(entry[k] for k in RULING_KEYS):
                raise SystemExit(f"{path.name}: a `{kind}` ruling needs exactly {list(RULING_KEYS)}: {entry}")
            if entry["issue"] in seen:
                raise SystemExit(f"{path.name}: #{entry['issue']} has more than one ruling")
            seen.add(entry["issue"])
            out[kind].append({k: entry[k] for k in RULING_KEYS})
    return out


def closed_duplicates(path: Path = RULINGS) -> dict[int, int]:
    """Issue closed as a duplicate -> its canonical issue, from the `closed` rulings."""
    return {int(r["issue"]): int(r["duplicate_of"]) for r in load_rulings(path)["closed"]}


def plan(
    issues: list[dict[str, Any]],
    resolved: dict[int, dict[str, Any]],
    rulings: dict[str, list[dict[str, Any]]] | None = None,
) -> dict[str, Any]:
    rulings = rulings or {"closed": [], "declined": []}
    declined_keys = {(r["issue"], r["duplicate_of"], r["file"], r["function"]): r for r in rulings["declined"]}
    declined: list[dict[str, Any]] = []
    labels = {int(i["number"]): {lb["name"] if isinstance(lb, dict) else lb for lb in i["labels"]} for i in issues}
    groups: dict[tuple[str, str], list[int]] = {}
    open_issues = {int(i["number"]) for i in issues if i.get("state", "OPEN") == "OPEN"}
    for number, site in resolved.items():
        if site["file"] and site["function"] and number in open_issues:
            groups.setdefault((site["file"], site["function"]), []).append(number)
    closures, held, review = [], [], []
    for (path, function), numbers in sorted(groups.items()):
        if len(numbers) < 2:
            continue
        numbers.sort()
        # Within one function, issues whose first line ranges overlap name one site; a function may hold
        # several defects at lines apart, which are listed for review and not closed.
        clusters: list[list[int]] = []
        for number in sorted(numbers, key=lambda n: (resolved[n]["lines"] or [0, 0])[0]):
            lo, hi = resolved[number]["lines"] or [0, 0]
            last = clusters[-1] if clusters else None
            if last and lo <= max((resolved[n]["lines"] or [0, 0])[1] for n in last):
                last.append(number)
            else:
                clusters.append([number])
        if len(clusters) > 1:
            review.append(
                {"file": path, "function": function, "issues": numbers, "sites": [sorted(c) for c in clusters]}
            )
        for cluster in clusters:
            if len(cluster) < 2:
                continue
            cluster.sort()
            filed = [n for n in cluster if "upstream-filed" in labels[n]]
            group = {"file": path, "function": function, "issues": cluster}
            if len(filed) > 1:
                held.append(group | {"reason": "more than one issue of the group is filed upstream"})
                continue
            canonical = filed[0] if filed else cluster[0]
            for number in cluster:
                if number != canonical:
                    closure = {
                        "close": number,
                        "duplicate_of": canonical,
                        "file": path,
                        "function": function,
                        "lines": {str(n): resolved[n]["lines"] for n in cluster},
                    }
                    ruling = declined_keys.get((number, canonical, path, function))
                    if ruling:
                        declined.append(closure | {"date": ruling["date"], "ruling": ruling["ruling"]})
                    else:
                        closures.append(closure)
    return {
        "note": "Generated by tools/ledger/dedup_sites.py: issues whose first upstream site resolves to the same "
        "file and function. Nothing is posted by this tool. `declined` and `closed` follow the owner's rulings "
        "of ledger/issue_dedup_rulings.toml.",
        "resolved": sum(1 for s in resolved.values() if s["function"]),
        "unresolved": sorted(n for n, s in resolved.items() if not s["function"]),
        "sites": {str(n): s for n, s in sorted(resolved.items())},
        "closures": closures,
        "declined": declined,
        "closed": rulings["closed"],
        "held": held,
        "same_function_other_lines": review,
    }


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("--issues", type=Path, required=True)
    parser.add_argument("--fork", type=Path, required=True)
    parser.add_argument("--commit", default="438c6df4c2")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--rulings", type=Path, default=RULINGS)
    args = parser.parse_args(argv)
    issues = json.loads(args.issues.read_text(encoding="utf-8"))
    result = plan(issues, sites(issues, args.fork, args.commit), load_rulings(args.rulings))
    result["commit"] = subprocess.run(
        ["git", "-C", str(args.fork), "rev-parse", args.commit], capture_output=True, text=True, check=True
    ).stdout.strip()
    result["issues_read"] = len(issues)
    text = json.dumps(result, indent=1, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(text, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(text)
    print(
        f"{result['resolved']} issues resolved to a function; {len(result['closures'])} closures planned, "
        f"{len(result['declined'])} declined by the owner, {len(result['held'])} groups held",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
