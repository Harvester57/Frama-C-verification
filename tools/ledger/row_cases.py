#!/usr/bin/env python3
"""Cases of `ledger/package_cases.toml` written from the reproducers the defect ledger already commits.

    python tools/ledger/row_cases.py            # rewrite the generated block of the case table
    python tools/ledger/row_cases.py --check    # fail when the block is not what the rows give

A row of the defect ledger (`ledger/defects/<stage>.json`) whose stage commits, in its manifest, a
`frama-c` command line with a check on its output gets a case here: its runnable reproducer and
control command lines, their checks, and the concrete executions the stage commits, copied as they
are. Nothing is written by hand and no driver is invented; the files are the stage's own, staged by
`package_runs.py stage` from the stage's tracked `diff/` folder. A row whose issue a hand-written case
already classifies is left out, except the rows that calibrate the generated cases against those hand
cases: their cases run and are judged, and never give their issue a class (`calibrates`).

Which rule of Phase 3 step 6 judges a generated case is read from its reproducer command lines, in this
order: `-wp` (WP: `run-violates` when the row commits a concrete execution, else `closed-false`),
`-e-acsl` (`monitor-accepts`), the dependency plug-ins (`two-runs`), `-eva`/`-rte` (`run-violates`),
and otherwise the parser and printer row (`printer-diff`). How the outputs are judged is in
`package_runs.judge_row`.

The block sits between two comment lines of `ledger/package_cases.toml`; the cases above them are
the hand-written ones.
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

CASES = "ledger/package_cases.toml"
DEFECTS_DIR = "ledger/defects"
BEGIN = "# BEGIN GENERATED: row cases (tools/ledger/row_cases.py; do not edit by hand)"
END = "# END GENERATED: row cases"
# Kinds of checks that say nothing about the output itself.
EXIT_ONLY = ("exit", "exit_eq", "exit_code", "exit_zero", "exit_nonzero", "timeout")
DEPENDENCY_OPTIONS = ("-deps", "-from", "-pdg", "-slice", "-impact", "-inout", "-taint", "-scope", "-security")
_BARE_KEY = re.compile(r"^[A-Za-z0-9_-]+$")
_ID_CHARS = re.compile(r"[^A-Za-z0-9_.-]+")


# ----------------------------------------------------------------------------- TOML writing


def _value(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        # A JSON string with ASCII escapes is a TOML basic string.
        return json.dumps(value, ensure_ascii=True)
    if isinstance(value, list):
        return "[" + ", ".join(_value(v) for v in value) + "]"
    if isinstance(value, dict):
        return "{ " + ", ".join(f"{_key(k)} = {_value(v)}" for k, v in value.items()) + " }" if value else "{}"
    raise TypeError(f"cannot write {type(value).__name__} as TOML")


def _key(key: str) -> str:
    return key if _BARE_KEY.match(key) else json.dumps(key)


def render(cases: list[dict[str, Any]]) -> str:
    lines = [BEGIN, "#", f"# {len(cases)} cases. Regenerate with `python tools/ledger/row_cases.py`.", ""]
    for case in cases:
        lines.append("[[case]]")
        for key, value in case.items():
            if key in ("runs", "execs"):
                continue
            lines.append(f"{_key(key)} = {_value(value)}")
        for table in ("runs", "execs"):
            for entry in case.get(table, []):
                lines.append("")
                lines.append(f"[[case.{table}]]")
                for key, value in entry.items():
                    lines.append(f"{_key(key)} = {_value(value)}")
        lines.append("")
    lines.append(END)
    return "\n".join(lines) + "\n"


# ----------------------------------------------------------------------------- selecting rows


def output_checks(command: dict[str, Any]) -> list[dict[str, Any]]:
    return [c for c in command["checks"] if c.get("kind") not in EXIT_ONLY]


def runnable(command: dict[str, Any]) -> bool:
    return command["kind"] == "cli" and "not_runnable" not in command and command["argv"][:1] == ["frama-c"]


def rule_of(reproducers: list[dict[str, Any]], has_exec: bool) -> str:
    words = [w.split("=", 1)[0] for c in reproducers for w in c["argv"][1:] if w.startswith("-")]
    if "-wp" in words or any(w.startswith("-wp-") for w in words):
        return "run-violates" if has_exec else "closed-false"
    if any(w == "-e-acsl" or w.startswith("-e-acsl-") for w in words):
        return "monitor-accepts"
    if any(w == opt or w.startswith(opt + "-") for w in words for opt in DEPENDENCY_OPTIONS):
        return "two-runs"
    if any(w in ("-eva", "-val", "-rte") or w.startswith("-eva-") or w.startswith("-rte-") for w in words):
        return "run-violates"
    return "printer-diff"


def _relative(path: str, root: str) -> str | None:
    path, root = path.strip("/"), root.strip("/")
    if path == root:
        return ""
    if path.startswith(root + "/"):
        return path[len(root) + 1 :]
    return None


def case_of(row: dict[str, Any], calibrates: str | None = None) -> dict[str, Any] | None:
    """The generated case of a row, or None when the row commits no runnable reproducer with a check on
    its output, or its files are not under one folder."""
    commands = [c for c in row["reproducer"]["commands"] if runnable(c)]
    reproducers = [c for c in commands if c["role"] == "reproducer"]
    if not any(output_checks(c) for c in reproducers):
        return None
    roots = {c["copy_root"] for c in commands}
    if len(roots) != 1:
        return None
    root = roots.pop()
    runs = []
    for command in commands:
        cwd = _relative(command["cwd"], root)
        if cwd is None:
            return None
        run: dict[str, Any] = {"role": command["role"], "argv": command["argv"][1:], "cwd": cwd}
        if command["env"]:
            run["env"] = dict(sorted(command["env"].items()))
        if command.get("limit_seconds"):
            run["limit_seconds"] = int(command["limit_seconds"])
        run["files"] = list(command.get("files") or [])
        run["checks"] = [dict(c) for c in command["checks"]]
        runs.append(run)
    execs = []
    for execution in row["reproducer"]["exec"]:
        folder = _relative(execution["dir"], root)
        if folder is None:
            return None
        execs.append(
            {
                "file": f"{folder}/{execution['file']}" if folder else execution["file"],
                "defines": list(execution["defines"]),
                "flags": list(execution["compile_flags"]),
                "checks": [dict(c) for c in execution["checks"]],
            }
        )
    stage = row["stage"]
    ident = _ID_CHARS.sub("_", f"row-{row['issue']}-{stage.removesuffix('-verified')}-{row['id']}")
    case: dict[str, Any] = {
        "id": ident,
        "issue": int(row["issue"]),
        "row": f"{stage}:{row['id']}",
        "generated": "row",
        "rule": rule_of(reproducers, bool(execs)),
        "dir": f"{stage}/{root}",
    }
    if calibrates:
        case["calibrates"] = calibrates
    case["runs"] = runs
    case["execs"] = execs
    return case


def load_rows(root: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for path in sorted((root / DEFECTS_DIR).glob("*.json")):
        rows.extend(json.loads(ledgerlib.read_text(path))["defects"])
    return rows


def hand_cases(text: str) -> list[dict[str, Any]]:
    """The hand-written cases: those above the generated block."""
    head = text.split(BEGIN, 1)[0]
    cases: list[dict[str, Any]] = tomllib.loads(head).get("case", [])
    return cases


def generate(root: Path) -> list[dict[str, Any]]:
    text = ledgerlib.read_text(root / CASES)
    hand = hand_cases(text)
    by_issue: dict[int, list[str]] = {}
    for case in hand:
        by_issue.setdefault(int(case["issue"]), []).append(case["id"])
    out = []
    for row in sorted(load_rows(root), key=lambda r: (int(r["issue"] or 0), r["stage"], r["id"])):
        if not row["issue"] or row["source"]["path"] == "ledger/package_runs.json":
            continue
        issue = int(row["issue"])
        calibrates = None
        if issue in by_issue:
            # The row's issue is classified by hand cases: its generated case only calibrates.
            calibrates = ",".join(sorted(by_issue[issue]))
        made = case_of(row, calibrates)
        if made:
            out.append(made)
    ids = [c["id"] for c in out]
    if len(ids) != len(set(ids)):
        raise SystemExit("row_cases: two generated cases share an id")
    return out


def splice(text: str, block: str) -> str:
    if BEGIN in text:
        head, rest = text.split(BEGIN, 1)
        if END not in rest:
            raise SystemExit(f"{CASES}: `{BEGIN}` without `{END}`")
        tail = rest.split(END, 1)[1].lstrip("\n")
        return head.rstrip("\n") + "\n\n" + block + (("\n" + tail) if tail else "")
    return text.rstrip("\n") + "\n\n" + block


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    root = ledgerlib.REPO_ROOT
    cases = generate(root)
    text = ledgerlib.read_text(root / CASES)
    new = splice(text, render(cases))
    tomllib.loads(new)  # the table must still parse
    if args.check:
        if new != text:
            print(f"{CASES}: the generated row cases are out of date; run python tools/ledger/row_cases.py")
            return 1
        print(f"{CASES}: {len(cases)} generated row cases up to date")
        return 0
    ledgerlib.write_text(root / CASES, new)
    calibrating = sum(1 for c in cases if c.get("calibrates"))
    print(f"wrote {len(cases)} generated row cases ({calibrating} calibrate hand cases) into {CASES}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
