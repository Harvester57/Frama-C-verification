"""Per-defect records of the ledger: every stage's defect rows, in one shape.

Each stage keeps its defect rows in `<stage>/diff/diff_report.json`, in a layout of its own. This
module reads all of them into the record of `ledger/schema/defect.json`, written as
`ledger/defects/<stage>.json` by `build_ledger.py`.

What a record says and does not say:

- `claimed` copies the labels the stage's own script wrote (`reproduced_live`, `failure_class`,
  `controls_ok` and the like). They are that script's verdict, not evidence the ledger computed.
- `stage_run` is the recorded replay of that script (`ledger/replay.json`): the report was written by
  a run on a named image. It does not say the row's verdict is right.
- `reproducer.commands` are the command lines a committed file spells out: the stage's
  `diff/live/manifest.json` where there is one (the command, its folder and the checks the stage
  applies to its output), else the command fields of the report row. Nothing is inferred from an
  option list, and a command that needs a module built by the stage's script is not run.
- `executed_run` comes only from `ledger/reproducer_runs.json`, which `run_reproducers.py` writes
  when it executes those command lines. A run is dropped once the command, its checks or a file of
  its folder has changed since.
- `evidence_tier` is `cli` when a reproducer and a control of the row were both run on that image and
  met every check the row commits for them, the reproducer having at least one check that reads its
  output. `confirmed` is true in that case and null otherwise (docs/ALIGNMENT_PLAN.md, Phase 3,
  step 5). `evidence_state` says which condition is missing.
- `reproducer.ub_clean` is true when every concrete execution the row commits was built with
  `-fsanitize=address,undefined` and ran without a sanitizer report.
- `impact` and `reachability` stay null: nothing committed relates a run to the oracle that Phase 3,
  step 6 requires, and no tool fills them from a label.
- `issue` is the number the row carries; failing that, the one issue cited by the single catalog row
  that names the row's id; failing that, null. An issue the owner closed as a duplicate
  (`ledger/issue_dedup_rulings.toml`) gives way to its canonical issue, and the row keeps the closed
  one as `issue_closed_as_duplicate`.

The checks are read one way for every stage, the strictest of the readings the stage scripts use,
except that text is compared after white space is collapsed (`evaluate_check`).
"""

from __future__ import annotations

import hashlib
import json
import posixpath
import re
import shlex
import tomllib
from collections import Counter
from pathlib import Path
from typing import Any

import dedup_sites
import fragment
import issue_classes
import ledgerlib
import replays

CONFIG = "ledger/defects.toml"
DEDUP_RULINGS = "ledger/issue_dedup_rulings.toml"
RUNS = "ledger/reproducer_runs.json"
PACKAGE_RUNS = "ledger/package_runs.json"
PACKAGE_CASES = "ledger/package_cases.toml"
PACKAGE_HARNESS = "tools/ledger/package_harness/cases"
OUTPUT_DIR = "ledger/defects"
SCHEMA = "ledger/schema/defect.json"

CONVENTIONAL_LISTS = ("live_defects", "known_bugs")
ID_FIELDS = ("id", "bug_id", "defect_id")
ISSUE_FIELDS = ("github_issue", "issue")
CLASS_FIELDS = ("failure_class", "category", "class")
LABEL_FIELDS = (*CLASS_FIELDS, "kind", "status", "mode", "pillar", "plugin", "subsystem")
TITLE_FIELDS = ("summary", "description", "bug_summary")
SITE_FIELDS = ("upstream_location", "location", "module")
# Verdicts of the stage's own script: did the row reproduce, did its control behave.
REPRODUCED = re.compile(r"^(reproduced\w*|shows_defect|defect_shown)$")
CONTROLS = re.compile(r"^(controls?_(ok|passed|sound|agrees)|\w+_control_sound)$")
REPRODUCER_FIELDS = ("reproducers", "commands", "command", "reproducer", "reproducer_file", "file", "program")
CONTROL_FIELDS = ("controls", "control_commands", "control_command", "control")
# Not inputs of a command: the expectations are hashed with the command, the report is an output.
NOT_INPUTS = ("manifest.json", "diff_report.json")
STATES = (
    "met",
    "met-only-by-absence",
    "stage-replay",
    "run-by-the-stage-script",
    "check-not-met",
    "no-control-run",
    "no-committed-expected-output",
    "not-run",
    "not-runnable-as-written",
    "no-reproducer-entry",
)

_SOURCE_FILE = re.compile(r"(?<![\w./-])([\w./-]+\.(?:c|i|h))(?![\w.])")
_MACRO = re.compile(r"(?:^|\s)@[A-Z][A-Z0-9_]*\b")
_ENV_PREFIX = re.compile(r"^(?:env\s+)?(?:[A-Z_][A-Z0-9_]*=\S*\s+)+")
_ASSIGNMENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*=.*", re.S)
_UNSAFE = re.compile(r"[;&|`$<>\\\n]")

# ----------------------------------------------------------------------------- checks

_PROVED = re.compile(r"Proved goals:\s+(\d+)\s*/\s*(\d+)")
_STATUS = r"\[\s*([A-Za-z -]+?)\s*\]\s+{prop}"
_ALIAS_END = "May-aliases at the end of function main:"
# Exit codes of a command that did not run to an answer of its own: timeout, not found, killed.
NOT_AN_ANSWER = (124, 126, 127, 137)
EXIT_ONLY = ("exit", "exit_eq", "exit_code", "exit_zero", "exit_nonzero", "timeout")
# Checks on what the output must not contain: an output that says nothing meets them too.
ABSENCE = ("absent", "stdout_not_contains", "status_not")
SANITIZER_MARKS = ("ERROR: AddressSanitizer", "runtime error:", "UndefinedBehaviorSanitizer", "SUMMARY:")


def _norm(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def _status(output: str, prop: str) -> str | None:
    found = re.search(_STATUS.format(prop=re.escape(prop)), output)
    return found.group(1).strip() if found else None


def evaluate_check(check: dict[str, Any], exit_code: int, output: str, stdout: str | None = None) -> bool | None:
    """Whether a run meets one committed check; None for a kind the ledger does not read."""
    kind = check.get("kind")
    proved = [(int(a), int(b)) for a, b in _PROVED.findall(output)]
    if kind in ("exit", "exit_eq"):
        return exit_code == int(check["expect"])
    if kind == "exit_code":
        return exit_code == int(check["code"])
    if kind == "exit_zero":
        return exit_code == 0
    if kind == "exit_nonzero":
        return exit_code != 0 and exit_code not in NOT_AN_ANSWER
    if kind == "timeout":
        return exit_code == 124
    if kind in ("contains", "stdout_contains"):
        return _norm(check["text"]) in _norm(output)
    if kind in ("absent", "stdout_not_contains"):
        return _norm(check["text"]) not in _norm(output)
    if kind == "stdout_eq":
        return bool((output if stdout is None else stdout) == check["text"])
    if kind == "regex":
        return re.search(check["pattern"], output, flags=re.MULTILINE) is not None
    if kind == "all_proved":
        return bool(proved) and all(a == b for a, b in proved) and proved[-1][1] > 0
    if kind == "not_all_proved":
        return bool(proved) and proved[-1][0] < proved[-1][1]
    if kind == "status":
        return _status(output, check["prop"]) == check["expect"]
    if kind == "status_not":
        status = _status(output, check["prop"])
        return status is not None and status != check["expect"]
    if kind == "alias_together":
        at = output.rfind(_ALIAS_END)
        if at < 0:
            return False
        rest = output[at + len(_ALIAS_END) :]
        stop = re.search(r"\n\[", rest)
        sets = [
            {x.strip() for x in group.split(";") if x.strip()}
            for group in re.findall(r"\{([^}]*)\}", rest[: stop.start()] if stop else rest)
        ]
        return any(check["a"] in s and check["b"] in s for s in sets) == check["expect"]
    return None


def sanitizer_clean(output: str) -> bool:
    return not any(mark in output for mark in SANITIZER_MARKS)


# ----------------------------------------------------------------------------- reading the rows


def load_config(root: Path) -> dict[str, Any]:
    with (root / CONFIG).open("rb") as handle:
        stages: dict[str, Any] = tomllib.load(handle).get("stages", {})
    return stages


def _at(node: Any, path: str) -> Any:
    for key in path.split("."):
        if not isinstance(node, dict) or key not in node:
            return None
        node = node[key]
    return node


def defect_lists(
    report: dict[str, Any], rules: dict[str, Any], stage: str = ""
) -> list[tuple[str, list[dict[str, Any]]]]:
    """(path, rows) of the lists that hold one row per defect. A fragment the stage's script wrote
    (`fragment.KEY`) is read as it is; an adapter rule beside it would be a second reading of the same
    report, and is refused."""
    if fragment.KEY in report:
        if rules.get("lists") or rules.get("id"):
            raise SystemExit(f"{CONFIG}: the report of {stage} holds `{fragment.KEY}`; drop the `lists` and `id` rules")
        problems = fragment.check(report[fragment.KEY], fragment.load_schema())
        if problems:
            raise SystemExit(f"{stage}: `{fragment.KEY}` does not fit {fragment.SCHEMA}: " + "; ".join(problems[:5]))
        return [(fragment.KEY, report[fragment.KEY])]
    paths = rules.get("lists") or [name for name in CONVENTIONAL_LISTS if isinstance(report.get(name), list)][:1]
    found = []
    for path in paths:
        node = _at(report, path)
        if isinstance(node, dict):
            node = [
                {"id": key, **(value if isinstance(value, dict) else {"value": value})} for key, value in node.items()
            ]
        if not isinstance(node, list) or not all(isinstance(row, dict) for row in node):
            raise SystemExit(f"{CONFIG}: `{path}` is not a list of rows")
        found.append((path, node))
    return found


def _first(row: dict[str, Any], names: tuple[str, ...]) -> Any:
    for name in names:
        if row.get(name) not in (None, ""):
            return row[name]
    return None


def _issue(value: Any) -> int | None:
    if isinstance(value, bool):
        return None
    if isinstance(value, int):
        return value if value > 0 else None
    if isinstance(value, str):
        match = re.fullmatch(r"#?(\d+)", value.strip())
        return int(match.group(1)) if match else None
    return None


def _command(role: str, source: str, argv: list[str] | None, text: str | None) -> dict[str, Any]:
    return {
        "role": role,
        "kind": "other",
        "source": source,
        "text": text,
        "argv": argv,
        "env": {},
        "cwd": None,
        "copy_root": None,
        "files": [],
        "checks": [],
        "limit_seconds": None,
    }


def command_of(entry: Any, role: str) -> dict[str, Any]:
    """One reproducer or control, as a report row spells it."""
    text: str | None = None
    cwd: str | None = None
    if isinstance(entry, dict):
        spelled = entry.get("cmd", entry.get("command"))
        if isinstance(spelled, list):
            spelled = " ".join(str(part) for part in spelled)
        if isinstance(spelled, str):
            text, cwd = spelled, entry.get("cwd") if isinstance(entry.get("cwd"), str) else None
        elif isinstance(entry.get("file"), str):
            text = entry["file"]
    elif isinstance(entry, str):
        text = entry.split("\n", 1)[0].strip()
    record = _command(role, "report", None, text or None)
    if not text:
        record["not_runnable"] = "no text"
        return record
    prefixed = re.match(r"^([\w./-]+):\s+(.*)$", text)
    if prefixed and not text.startswith("frama-c"):
        cwd, text = str(prefixed.group(1)), str(prefixed.group(2))
        record["text"] = text
    record["cwd"] = cwd
    record["files"] = sorted(set(_SOURCE_FILE.findall(text)))
    body = _ENV_PREFIX.sub("", text)
    if not body.startswith("frama-c"):
        if record["files"] and text.strip() == record["files"][0]:
            record["kind"], record["not_runnable"] = "file-only", "the row gives a file and no command line"
        else:
            record["not_runnable"] = "not a frama-c command line"
    elif _MACRO.search(text):
        record["kind"] = "macro"
        record["not_runnable"] = "the command line uses a macro that the stage's script expands"
    elif body != text or "-load-module" in text or ".cmxs" in text:
        record["kind"] = "probe"
        record["not_runnable"] = "the command line sets a variable or loads a module built by the stage's script"
    elif _UNSAFE.search(text):
        record["not_runnable"] = "the command line has shell syntax"
    elif not record["files"]:
        record["kind"], record["not_runnable"] = "cli", "the command line names no source file"
    else:
        record["kind"], record["argv"] = "cli", shlex.split(text)
    return record


def _named_files(row: dict[str, Any], names: tuple[str, ...]) -> set[str]:
    found: set[str] = set()
    for name in names:
        value = row.get(name)
        for entry in value if isinstance(value, list) else [value]:
            if isinstance(entry, str):
                found.update(_SOURCE_FILE.findall(entry))
    return found | {Path(f).name for f in found}


def report_commands(row: dict[str, Any]) -> list[dict[str, Any]]:
    seen: list[dict[str, Any]] = []
    control_files = _named_files(row, CONTROL_FIELDS)
    for role, names in (("reproducer", REPRODUCER_FIELDS), ("control", CONTROL_FIELDS)):
        for name in names:
            value = row.get(name)
            if value in (None, "", [], {}):
                continue
            entries: list[tuple[str, Any]]
            if isinstance(value, dict) and not ({"cmd", "command", "file"} & set(value)):
                # A mapping from a file to its command lines: the role is the one the row gives the file.
                entries = [
                    ("control" if key in control_files or Path(key).name in control_files else role, command)
                    for key, commands in value.items()
                    for command in (commands if isinstance(commands, list) else [commands])
                ]
            else:
                entries = [(role, entry) for entry in (value if isinstance(value, list) else [value])]
            for entry_role, entry in entries:
                record = command_of(entry, entry_role)
                if record["text"] and not any(s["role"] == entry_role and s["text"] == record["text"] for s in seen):
                    seen.append(record)
    # A row often gives a file under one field and the full command line under another.
    full = {file for record in seen if record["kind"] != "file-only" for file in record["files"]}
    full |= {Path(f).name for f in full}
    return [r for r in seen if not (r["kind"] == "file-only" and {Path(f).name for f in r["files"]} <= full)]


def manifest_entries(rules: dict[str, Any], manifest: dict[str, Any]) -> dict[str, dict[str, Any]]:
    """Per defect id: the commands and the concrete executions the stage's manifest commits."""
    macros = manifest.get("macros") or {}
    wp_common = list(manifest.get("wp_common") or ["-wp-cache", "none"])
    eva_common = list(manifest.get("common_eva_flags") or [])
    folder = str(Path(rules["manifest"]).parent).replace("\\", "/")
    out: dict[str, dict[str, Any]] = {}
    for defect in manifest.get("defects", []):
        commands = []
        for role, group in (("reproducer", "reproducers"), ("control", "controls")):
            for entry in defect.get(group) or []:
                argv = [str(token) for part in entry["cmd"] for token in macros.get(part, [part])]
                # The two ways the stage scripts add their common options, as each script does it.
                if rules.get("wp_common") == "append":
                    if argv[0] == "frama-c" and "-wp" in argv and "-wp-cache" not in argv:
                        argv += wp_common
                elif rules.get("wp_common") == "after-wp":
                    if argv[:2] == ["frama-c", "-wp"]:
                        argv = [*argv[:2], *wp_common, *argv[2:]]
                if rules.get("common_flags") == "eva" and argv[:1] == ["frama-c"] and "-eva" not in argv:
                    argv = [argv[0], *eva_common, *argv[1:]]
                env = {str(k): str(v) for k, v in (entry.get("env") or {}).items()}
                if argv[:1] == ["env"]:
                    argv = argv[1:]
                    while argv and _ASSIGNMENT.fullmatch(argv[0]):
                        key, value = argv.pop(0).split("=", 1)
                        env[key] = value
                text = " ".join([*(f"{k}={v}" for k, v in sorted(env.items())), *argv])
                record = _command(role, "manifest", argv, text)
                record["env"] = env
                where = entry.get("cwd", ".")
                record["cwd"] = folder if where in (".", "") else f"{folder}/{where}"
                record["copy_root"] = folder
                record["files"] = sorted(token for token in argv if _SOURCE_FILE.fullmatch(token))
                record["checks"] = [dict(check) for check in entry.get("checks") or []]
                limit = entry.get("timeout_sec")
                if isinstance(limit, int) and not isinstance(limit, bool) and limit > 0:
                    # The time the stage allows the command is part of what it commits: a check
                    # on a timeout means nothing without it.
                    record["limit_seconds"] = limit
                if argv[:1] != ["frama-c"]:
                    record["not_runnable"] = "not a frama-c command line"
                elif any(".cmxs" in token or token == "-load-module" or token.startswith("@") for token in argv):
                    record["kind"] = "probe"
                    record["not_runnable"] = "the command line loads a module built by the stage's script"
                else:
                    record["kind"] = "cli"
                commands.append(record)
        executions = [
            {
                "file": ex["file"],
                "dir": folder,
                "defines": [str(d) for d in ex.get("defines") or []],
                "compile_flags": [str(f) for f in ex.get("compile_flags") or []],
                "checks": [dict(check) for check in ex.get("checks") or []],
            }
            for ex in defect.get("exec") or []
            if isinstance(ex, dict) and isinstance(ex.get("file"), str)
        ]
        out[str(defect["id"])] = {
            "commands": commands,
            "exec": executions,
            "summary": defect.get("summary") if isinstance(defect.get("summary"), str) else None,
        }
    return out


def locate(command: dict[str, Any], present: set[str]) -> str | None:
    """The directory of the stage, relative to it, in which the command's files all exist."""
    names = command["files"]
    if not names:
        return None
    candidates = []
    if command["cwd"]:
        candidates.append(f"diff/{command['cwd']}".replace("/./", "/").rstrip("/.").rstrip("/"))
    candidates += ["diff/live", "diff", "diff/repro"]
    candidates += sorted(
        {str(Path(rel).parent).replace("\\", "/") for rel in present if Path(rel).name == Path(names[0]).name}
    )
    for directory in dict.fromkeys(candidates):
        if all(f"{directory}/{name}".replace("/./", "/") in present for name in names):
            return directory
    return None


class Folders:
    """Digests of the tracked files under a folder of a stage, computed once per folder."""

    def __init__(self, root: Path, stage: str) -> None:
        self.root = root
        self.stage = stage
        self.present = {rel[len(stage) + 1 :] for rel in ledgerlib.tracked_files(root, f"{stage}/diff/*")}
        self._digests: dict[str, str] = {}

    def digest(self, folder: str) -> str:
        if folder not in self._digests:
            total = hashlib.sha256()
            for rel in sorted(self.present):
                if rel.startswith(folder + "/") and Path(rel).name not in NOT_INPUTS:
                    data = (self.root / self.stage / rel).read_bytes().replace(b"\r\n", b"\n")
                    total.update(rel.encode() + b"\0" + hashlib.sha256(data).hexdigest().encode() + b"\n")
            self._digests[folder] = total.hexdigest()
        return self._digests[folder]

    def inputs_of(self, folder: str, what: Any) -> str:
        spelled = json.dumps(what, sort_keys=True, ensure_ascii=True)
        return hashlib.sha256((self.digest(folder) + "\n" + spelled).encode()).hexdigest()


_CATALOG_ROW = re.compile(r"^\| (?!:)(?!Domain )")


def catalog_rows(root: Path) -> list[str]:
    return [line for line in ledgerlib.catalog_lines(root) if _CATALOG_ROW.match(line)]


def catalog_citation(rows: list[str], identifier: str) -> tuple[int | None, list[str]]:
    """Issue and backticked names of the single catalog row that names the identifier, if there is one."""
    naming = [line for line in rows if re.search(r"`" + re.escape(identifier) + r"`", line)]
    if len(naming) != 1:
        return None, []
    issues = sorted({int(n) for n in re.findall(r"#(\d+)", naming[0])})
    names = sorted(set(re.findall(r"`([A-Za-z_][\w']*)`", naming[0])) - {identifier})
    return (issues[0] if len(issues) == 1 else None), names


_WITNESS_PREFIX = re.compile(r"^(?:repro|ctrl|bug|witness)_")


def row_names(identifier: str, commands: list[dict[str, Any]], executions: list[dict[str, Any]]) -> set[str]:
    """The id of a row and the names of its source files, with and without a witness prefix."""
    names = {identifier}
    files = [f for c in commands for f in c.get("files") or []] + [e["file"] for e in executions]
    for path in files:
        base = path.rsplit("/", 1)[-1]
        names |= {base, _WITNESS_PREFIX.sub("", base)}
    return {name for name in names if len(name) >= 7}


def body_citation(names_by_issue: dict[int, set[str]], names: set[str]) -> int | None:
    """The single issue whose body names one of these names in backticks (`snapshot_issues.py`)."""
    hits = [number for number, named in names_by_issue.items() if names & named]
    return hits[0] if len(hits) == 1 else None


def statement_names(root: Path, stage: str, qualified: bool = False) -> set[str]:
    """The names of the stage's Rocq statements; with `qualified`, also as `<file>.<name>` (the way an
    issue body names `NegativeWitnesses.refute_x` of `rocq/NegativeWitnesses.v`)."""
    names: set[str] = set()
    for rel in ledgerlib.tracked_files(root, f"{stage}/rocq/*.v"):
        module = Path(rel).stem
        for statement in ledgerlib.scan_statements(ledgerlib.strip_comments(ledgerlib.read_text(root / rel))):
            names.add(statement["name"])
            if qualified:
                names.add(f"{module}.{statement['name']}")
    return names


def load_runs(root: Path) -> dict[str, Any]:
    path = root / RUNS
    if not path.exists():
        return {}
    runs: dict[str, Any] = json.loads(ledgerlib.read_text(path))
    return runs


# ----------------------------------------------------------------------------- evidence


def is_runnable(command: dict[str, Any]) -> bool:
    return command["kind"] == "cli" and "not_runnable" not in command


def _answered(run: dict[str, Any], command: dict[str, Any]) -> bool:
    """The command ran to an answer of its own: it started, was not killed, and was not cut by a limit of
    time other than the one its stage commits for it."""
    code = run["exit_code"]
    if code in (126, 127, 137):
        return False
    return code != 124 or command.get("limit_seconds") is not None


def _met(run: dict[str, Any], command: dict[str, Any]) -> bool:
    """Every committed check of the command was read by the ledger and met, and the command gave an answer."""
    return _answered(run, command) and all(check.get("met") is True for check in run.get("checks", []))


def _output_kinds(command: dict[str, Any]) -> list[str]:
    """The kinds of the checks a command commits on its output, exit codes aside."""
    return [str(check.get("kind")) for check in command["checks"] if check.get("kind") not in EXIT_ONLY]


def evidence_of(commands: list[dict[str, Any]], runs: list[dict[str, Any]]) -> tuple[str | None, str, str]:
    """(tier, state, note) of a row from its commands and the current runs of them.

    Tier `cli` needs a reproducer whose run met an output its stage commits, one of them being something
    the output must show, and a control whose run met an output its stage commits and ended as committed.
    """
    reproducers = [c for c in commands if c["role"] == "reproducer"]
    if not reproducers:
        return None, "no-reproducer-entry", "the row names no reproducer"
    runnable = [c for c in reproducers if is_runnable(c)]
    if not runnable:
        reasons = sorted({c.get("not_runnable", "") for c in reproducers})
        return None, "not-runnable-as-written", "no reproducer of the row can be run as written: " + "; ".join(reasons)
    by_key = {(r["role"], r["text"]): r for r in runs}
    ran = [(c, by_key[("reproducer", c["text"])]) for c in runnable if ("reproducer", c["text"]) in by_key]
    if not ran:
        return None, "not-run", "no current run of its command lines is on record"
    for command, run in ran:
        if not _output_kinds(command):
            note = "the row commits no expected output for: " + command["text"][:90]
            return None, "no-committed-expected-output", note
        if not _answered(run, command):
            note = f"the command did not run to an answer of its own (exit {run['exit_code']}): {command['text'][:90]}"
            return None, "check-not-met", note
        if not _met(run, command):
            missed = next((c for c in run.get("checks", []) if c.get("met") is not True), {"kind": "exit code"})
            what = "is of a kind the ledger does not read" if missed.get("met") is None else "was not met"
            return None, "check-not-met", f"a check ({missed.get('kind')}) {what} for: {command['text'][:90]}"
    if not any(kind not in ABSENCE for command, _ in ran for kind in _output_kinds(command)):
        note = (
            "the checks its reproducer commits are all on what the output must not contain, and an output that "
            "says nothing meets them too: " + ran[0][0]["text"][:90]
        )
        return None, "met-only-by-absence", note
    controls = [
        (c, by_key[("control", c["text"])])
        for c in commands
        if c["role"] == "control" and ("control", c["text"]) in by_key
    ]
    if not controls:
        return None, "no-control-run", "its reproducer met the committed checks; no control command line was run"
    for command, run in controls:
        if not _met(run, command):
            return None, "check-not-met", "a check was not met for the control: " + run["text"][:90]
        if run["exit_code"] != 0 and not any(check.get("kind") in EXIT_ONLY for check in command["checks"]):
            note = f"the control ended with exit {run['exit_code']} and its stage commits no exit code for it: "
            return None, "check-not-met", note + run["text"][:90]
    if not any(_output_kinds(command) for command, _ in controls):
        note = "its reproducer met the committed checks; no control that was run commits an expected output"
        return None, "no-control-run", note
    note = (
        f"{len(ran)} reproducer and {len(controls)} control command lines ran on the image and met the committed checks"
    )
    left = len(reproducers) - len(ran)
    if left:
        note += f"; {left} other reproducer of the row was not run" if left == 1 else f"; {left} others were not run"
    return "cli", "met", note


def named_sources(record: dict[str, Any]) -> dict[str, set[str]]:
    """The source files a row names in its commands and executions: for each file name, the names of
    the folders the row names it in (an empty name where it gives none)."""
    named: dict[str, set[str]] = {}
    paths = [
        posixpath.join(command.get("cwd") or "", file)
        for command in record["reproducer"]["commands"]
        for file in command["files"]
    ]
    for path in paths + [execution["file"] for execution in record["reproducer"]["exec"]]:
        path = posixpath.normpath(path.replace("\\", "/"))
        named.setdefault(posixpath.basename(path), set()).add(posixpath.basename(posixpath.dirname(path)))
    return named


def attribute(records: list[dict[str, Any]], calls: list[dict[str, Any]]) -> dict[str, int]:
    """Give each recorded call of the stage's script to the one row that names its source files.

    A call goes to a row only when every row that names one of the call's source files is that row.
    Where the script ran a file name in more than one directory, the name alone does not say which
    file a call read: the call then goes to the row only from a folder the row names the file in.
    The row keeps what does not change from one replay to the next: the files, how many calls named
    them and how the calls ended. The calls themselves (temporary directories, hashes, seconds) stay
    in the record of calls. Returns how many calls were left, by reason.
    """
    owners: dict[str, set[str]] = {}
    folders: dict[tuple[str, str], set[str]] = {}
    for record in records:
        for name, parents in named_sources(record).items():
            owners.setdefault(name, set()).add(record["id"])
            folders[record["id"], name] = parents
    ran_in: dict[str, set[str]] = {}
    for call in calls:
        for path in replays.source_paths_of(call):
            ran_in.setdefault(posixpath.basename(path), set()).add(posixpath.dirname(path))
    grouped: dict[tuple[str, tuple[str, ...]], dict[str, Any]] = {}
    left: Counter[str] = Counter()
    for call in calls:
        paths = replays.source_paths_of(call)
        sources = sorted({posixpath.basename(path) for path in paths})
        rows = {row for source in sources for row in owners.get(source, ())}
        elsewhere = len(rows) == 1 and any(
            posixpath.basename(path) in owners
            and len(ran_in[posixpath.basename(path)]) > 1
            and posixpath.basename(posixpath.dirname(path)) not in folders[next(iter(rows)), posixpath.basename(path)]
            for path in paths
        )
        if not sources:
            left["names no source file"] += 1
        elif not rows:
            left["names a source file that no row names"] += 1
        elif len(rows) > 1:
            left["names source files of more than one row"] += 1
        elif elsewhere:
            left["names a file run in several directories, from a folder its row does not name"] += 1
        else:
            seen = grouped.setdefault(
                (rows.pop(), tuple(sources)),
                {"files": sources, "calls": 0, "exit_codes": set(), "ended_by_a_signal": 0, "without_an_end": 0},
            )
            seen["calls"] += 1
            if call.get("exit_code") is not None:
                seen["exit_codes"].add(call["exit_code"])
            elif call.get("ended"):
                seen["ended_by_a_signal"] += 1
            else:
                seen["without_an_end"] += 1
    by_id = {record["id"]: record for record in records}
    for (row, _files), seen in sorted(grouped.items()):
        by_id[row]["stage_script_calls"].append(dict(seen, exit_codes=sorted(seen["exit_codes"])))
    return dict(sorted(left.items()))


def verdicts_computed(root: Path, stage: str, rules: dict[str, Any]) -> bool | None:
    """True when the stage's entry names the file in which its script computes the mark of each row, and
    that file is the one that was read. None without such an entry; False once the file has changed.
    An entry that does not say what was read is refused: the reading is printed with the tier.
    """
    entry = rules.get("verdicts")
    if not entry:
        return None
    if not str(entry.get("reading", "")).strip():
        raise SystemExit(f"{CONFIG}: the `verdicts` entry of {stage} does not say what was read")
    return replays.blob_of(root, f"{stage}/{entry['computed_in']}") == entry["blob"]


def under_a_replay_record(record: dict[str, Any]) -> bool:
    """The stage's differential script passed a recorded replay of its current inputs, and the report in the
    tree is the one that run wrote."""
    run = record["stage_run"] or {}
    return (
        run.get("status") == "passed"
        and run.get("inputs_unchanged_since") is True
        and run.get("report_written_by_the_replay") is True
    )


def stage_evidence(record: dict[str, Any], script: dict[str, Any]) -> None:
    """What the stage's own replay adds for a row the ledger ran no command line of.

    Tier `probe`, never more: the stage's script was replayed, ran no `frama-c` on a source file (so what
    it compared, it compared by calling the code directly), and wrote the committed report, which marks
    the row reproduced; and the file in which the script computes that mark was read, and is unchanged
    since (`verdicts` in the stage's entry). A mark that the script only copies into its report is a
    declaration whatever ran. The ledger read none of the output itself. A row whose files the script
    gave to `frama-c` has a run, and no tier: the row commits no output the ledger can hold the run to.
    """
    if record["evidence_tier"] is not None or record["executed_run"]:
        return
    claimed = record["claimed"]
    marked = bool(claimed["reproduced"]) and all(claimed["reproduced"].values()) and all(claimed["controls"].values())
    run = record["stage_run"] or {}
    computed = script["verdicts_computed_by_the_run"] is True
    if under_a_replay_record(record) and script["runs_no_frama_c_on_a_source_file"] is True and marked and computed:
        record["evidence_tier"], record["evidence_state"] = "probe", "stage-replay"
        record["evidence_note"] = (
            f"the stage's differential script was replayed on {run['taken_on']}, passed, ran no frama-c on a source "
            "file and wrote the committed report, which marks the row reproduced; the ledger read no output of it"
        )
    elif record["stage_script_calls"]:
        count = sum(seen["calls"] for seen in record["stage_script_calls"])
        record["evidence_state"] = "run-by-the-stage-script"
        record["evidence_note"] = (
            f"{count} call{'s' if count != 1 else ''} of frama-c by the stage's script, in its replay of "
            f"{script['taken_on']}, name a source file that only this row names; the row commits no expected output"
        )


def record_of(
    stage: str,
    list_path: str,
    row: dict[str, Any],
    rules: dict[str, Any],
    folders: Folders,
    committed: dict[str, Any] | None,
    catalog: list[str],
    statements: set[str],
    labels_by_issue: dict[int, list[str]],
    stage_run: dict[str, Any] | None,
    runs: dict[str, Any],
    names_by_issue: dict[int, set[str]] | None = None,
    duplicates: dict[int, int] | None = None,
) -> dict[str, Any]:
    identifier = str(_first(row, (rules["id"],) if rules.get("id") else ID_FIELDS) or "")
    if not identifier:
        raise SystemExit(f"{stage}: a row of `{list_path}` has no id ({sorted(row)[:8]})")
    if committed is not None:
        commands = [dict(c) for c in committed["commands"]]
        executions = [dict(e) for e in committed["exec"]]
    else:
        commands, executions = report_commands(row), []
    # Where the issue of a row comes from, first found: the stage's report, a reviewed entry of the
    # adapter configuration, the single catalog row that names the id, the single issue whose body
    # names the id or one of the row's source files.
    issue = _issue(_first(row, ISSUE_FIELDS))
    cited_issue, cited_names = catalog_citation(catalog, identifier)
    linked = (rules.get("issues") or {}).get(identifier, {}).get("issue")
    issue_source = None
    if issue:
        issue_source = "report"
    elif linked:
        issue, issue_source = int(linked), "adapter"
    elif cited_issue:
        issue, issue_source = cited_issue, "catalog"
    elif names_by_issue and (named := body_citation(names_by_issue, row_names(identifier, commands, executions))):
        issue, issue_source = named, "issue-body"
    # An issue the owner closed as a duplicate (`ledger/issue_dedup_rulings.toml`) gives way to its
    # canonical issue: one issue per root cause, which every symptom row cites (AGENTS.md Section 1).
    closed_as_duplicate = None
    if issue and duplicates and issue in duplicates:
        closed_as_duplicate, issue = issue, duplicates[issue]
    for command in commands:
        if command["source"] == "report" and is_runnable(command):
            where = locate(command, folders.present)
            if where is None:
                command["not_runnable"] = "its source files are not found together in the stage's diff folder"
            else:
                command["cwd"] = command["copy_root"] = where
        elif is_runnable(command):
            missing = [f for f in command["files"] if f"{command['cwd']}/{f}" not in folders.present]
            if missing:
                command["not_runnable"] = "a source file it names is not tracked in its folder: " + missing[0]
        if is_runnable(command):
            spelled = [command["argv"], command["env"], command["cwd"], command["checks"]]
            if command["limit_seconds"] is not None:
                spelled.append(command["limit_seconds"])
            command["inputs_sha256"] = folders.inputs_of(command["copy_root"], spelled)
    for execution in executions:
        spelled = [execution["file"], execution["defines"], execution["compile_flags"], execution["checks"]]
        execution["inputs_sha256"] = folders.inputs_of(execution["dir"], spelled)

    taken = runs.get("stages", {}).get(stage, {}) or {}
    recorded = taken.get("defects", {}).get(identifier, {})
    wanted = {(c["role"], c["text"], c["inputs_sha256"]) for c in commands if is_runnable(c)}
    current = [r for r in recorded.get("commands", []) if (r["role"], r["text"], r["inputs_sha256"]) in wanted]
    wanted_exec = {(e["file"], e["inputs_sha256"]) for e in executions}
    current_exec = [r for r in recorded.get("exec", []) if (r["file"], r["inputs_sha256"]) in wanted_exec]
    stale = len(recorded.get("commands", [])) - len(current) + len(recorded.get("exec", [])) - len(current_exec)
    executed = None
    if current or current_exec:
        executed = {
            "image": taken["image"]["id"],
            "frama_c": taken["frama_c"],
            "date": taken["date"],
            "source_tree": taken.get("source_tree"),
            "commands": current,
            "exec": current_exec,
            "verified": None,
        }
    tier, state, note = evidence_of(commands, current)
    if tier and not (stage_run and stage_run.get("status") == "passed" and stage_run.get("inputs_unchanged_since")):
        # The ledger read the commands its own way; the stage's script is the other reading of the same row.
        note += "; the stage's own differential script has no passed replay of its current inputs"
    ub_clean = None
    if executions and len(current_exec) == len(executions):
        ub_clean = all(
            run["configs"].get("gcc_asan_ubsan", {}).get("built") is True
            and run["configs"]["gcc_asan_ubsan"].get("sanitizer_clean") is True
            for run in current_exec
        )
    site = _first(row, SITE_FIELDS)
    title = _first(row, TITLE_FIELDS)
    if not isinstance(title, str) and committed is not None:
        title = committed.get("summary")
    github_labels = labels_by_issue.get(issue) if issue else None
    tracking = next((label for label in github_labels or [] if label.startswith("upstream-")), None)
    return {
        "stage": stage,
        "id": identifier,
        "title": title.split("\n", 1)[0][:300] if isinstance(title, str) else None,
        "source": {"path": f"{stage}/diff/diff_report.json", "list": list_path},
        "issue": issue,
        "issue_source": issue_source,
        # Present only on a row whose source names an issue the owner closed as a duplicate of `issue`.
        **({"issue_closed_as_duplicate": closed_as_duplicate} if closed_as_duplicate else {}),
        "upstream_site": {
            "text": site if isinstance(site, str) else None,
            "file": None,
            "function": None,
            "line": None,
            "commit": None,
        },
        "claimed": {
            "labels": {k: str(row[k]) for k in LABEL_FIELDS if isinstance(row.get(k), (str, int)) and row.get(k) != ""},
            "reproduced": {k: v for k, v in sorted(row.items()) if REPRODUCED.match(k) and isinstance(v, bool)},
            "controls": {k: v for k, v in sorted(row.items()) if CONTROLS.match(k) and isinstance(v, bool)},
        },
        "impact": None,
        "evidence_tier": tier,
        "evidence_state": state,
        "evidence_note": note,
        "confirmed": True if tier == "cli" else None,
        "reachability": None,
        "classification": None,
        "reproducer": {"commands": commands, "exec": executions, "oracle": None, "ub_clean": ub_clean},
        "executed_run": executed,
        # Filled by `build` once every row is read (`run_records`).
        "run_records": [],
        "runs_dropped_as_stale": stale,
        "stage_run": stage_run,
        "stage_script_calls": [],
        "root_cause_group": None,
        "rocq": {
            "cited_by_the_catalog": sorted(name for name in cited_names if name in statements),
            "refutation": [],
            "fix": [],
            "model_fidelity": None,
        },
        "upstream": {"github_labels": github_labels, "tracking_label": tracking},
    }


def classify(
    record: dict[str, Any], package_issues: dict[str, Any], package_cases: dict[str, Any] | None = None
) -> None:
    """Impact and reachability of a row whose issue the package runs classify (`package_runs.py`).

    The class is computed there, from the cases of `ledger/package_cases.toml` and the rules of Phase 3
    step 6; a row takes it through its issue. When a case of the issue names its rows (`rows`), only
    those rows take it. An issue whose cases give several classes and no soundness leaves `impact` empty
    and lists them. `confirmed` is not touched."""
    got = package_issues.get(str(record["issue"])) if record["issue"] else None
    if not got:
        return
    named = {r for case in got["cases"] for r in (package_cases or {}).get(case, {}).get("rows", [])}
    if named and f"{record['stage']}:{record['id']}" not in named:
        return
    impact = got["impact"]
    impacts = [impact] if isinstance(impact, str) else list(impact)
    record["impact"] = impacts[0] if len(impacts) == 1 else None
    record["reachability"] = got["reach"]
    record["classification"] = {
        "record": PACKAGE_RUNS,
        "cases": got["cases"],
        "impacts": impacts,
        "evidence": got["evidence"],
        "control_passed": got["control_passed"],
    }


def package_record(
    stage: str,
    case_id: str,
    case: dict[str, Any],
    run: dict[str, Any],
    package: dict[str, Any],
    labels_by_issue: dict[int, list[str]],
) -> dict[str, Any]:
    """A row for an issue that no stage report lists, written from its case of `ledger/package_cases.toml`
    and the run of that case recorded in `ledger/package_runs.json`. Its commands are run by
    `package_runs.py` in its own container, not by `run_reproducers.py`."""
    folder = f"{PACKAGE_HARNESS}/{case['driver'].rsplit('/', 1)[0]}"
    commands = []
    for key in ("frama_c", "frama_c_2"):
        if case.get(key):
            argv = ["frama-c", *case[key]]
            command = _command("reproducer", "package-case", argv, " ".join(argv))
            command.update(
                kind="cli",
                cwd=folder,
                copy_root=folder,
                files=[case["driver"].rsplit("/", 1)[-1]],
                checks=list(case.get(f"{key}_checks", [])),
                not_runnable="run by tools/ledger/package_runs.py in its own container",
            )
            commands.append(command)
    checks_met = all(c is True for c in (run.get("frama_c") or {}).get("checks", [])) and run.get("evidence") == "cli"
    # No tier and no `confirmed`: those need the ledger's own runs of a reproducer and of a control
    # (`run_reproducers.py`), and the package record keeps hashes and check results, not those runs.
    # What the case shows is in `classification`.
    tier, state = None, "not-run"
    issue = int(case["issue"])
    github_labels = labels_by_issue.get(issue)
    cases_part = package.get("parts", {}).get("cases", {})
    image = package.get("image", {}).get("id")
    return {
        "stage": stage,
        "id": f"package-{case_id}",
        "title": " ".join((case.get("note") or "").split())[:300] or None,
        "source": {"path": PACKAGE_RUNS, "list": f"cases.{case_id}"},
        "issue": issue,
        "issue_source": "package-case",
        "upstream_site": {"text": None, "file": None, "function": None, "line": None, "commit": None},
        "claimed": {"labels": {}, "reproduced": {}, "controls": {}},
        "impact": None,
        "evidence_tier": tier,
        "evidence_state": state,
        "evidence_note": (
            f"not run by the ledger's reproducer runner; the case `{case_id}` of {PACKAGE_CASES} "
            f"(rule {run.get('rule')}) was run by package_runs.py on {cases_part.get('date')}, image {image}: Frama-C checks "
            f"{'met' if checks_met else 'not met'}, and the package's own patch "
            f"{'passed' if run.get('control_passed') else 'did not pass'} its reproducer"
        ),
        "confirmed": None,
        "reachability": None,
        "classification": None,
        "reproducer": {"commands": commands, "exec": [], "oracle": None, "ub_clean": None},
        # `executed_run` is a run of the ledger's own runner; the run of the case, with the image id,
        # is in the record that `classification` names.
        "executed_run": None,
        "run_records": [],
        "runs_dropped_as_stale": 0,
        "stage_run": None,
        "stage_script_calls": [],
        "root_cause_group": None,
        "rocq": {"cited_by_the_catalog": [], "refutation": [], "fix": [], "model_fidelity": None},
        "upstream": {
            "github_labels": github_labels,
            "tracking_label": next((lb for lb in github_labels or [] if lb.startswith("upstream-")), None),
        },
    }


def run_records(record: dict[str, Any], package: dict[str, Any]) -> list[dict[str, Any]]:
    """Every recorded run that covers a row, each with the digests of the images it ran on: the ledger's own
    run of its command lines, the runs of the cases that classify it (`package_runs.py`), and the replay of
    its stage's differential script. A failed run is kept as failed."""
    out: list[dict[str, Any]] = []
    executed = record["executed_run"]
    if executed:
        out.append(
            {"kind": "ledger-reproducer", "images": [executed["image"]], "date": executed["date"], "status": "ran"}
        )
    classification = record["classification"] or {}
    every = dict(package.get("cases", {})) | dict(package.get("row_cases", {}))
    for case_id in classification.get("cases", []):
        case = every.get(case_id)
        if not case:
            continue
        part = package.get("parts", {}).get("row_cases" if case.get("generated") else "cases", {}) or {}
        image = (part.get("image") or {}).get("id") if case.get("generated") else package.get("image", {}).get("id")
        out.append(
            {
                "kind": "row-case" if case.get("generated") else "package-case",
                "case": case_id,
                "images": [image] if image else [],
                "date": part.get("date"),
                "status": "met" if case.get("met") else "not-met",
            }
        )
    run = record["stage_run"] or {}
    if run.get("status"):
        out.append(
            {
                "kind": "stage-replay",
                "images": sorted(set((run.get("images") or {}).values())),
                "date": run.get("taken_on"),
                "status": run["status"],
            }
        )
    return out


def build(root: Path, stages: list[str], replayed: dict[str, Any]) -> dict[str, Any]:
    """Records per stage, the files to write, and the totals for the summary."""
    config = load_config(root)
    unknown = sorted(set(config) - set(stages))
    if unknown:
        raise SystemExit(f"{CONFIG}: entries for directories that are not stages: {unknown}")
    catalog = catalog_rows(root)
    snapshot_path = root / ledgerlib.SNAPSHOT_PATH.relative_to(ledgerlib.REPO_ROOT)
    labels_by_issue: dict[int, list[str]] = {}
    names_by_issue: dict[int, set[str]] = {}
    snapshot_issues: list[dict[str, Any]] = []
    if snapshot_path.exists():
        snapshot_issues = json.loads(ledgerlib.read_text(snapshot_path)).get("issues", [])
        for issue in snapshot_issues:
            labels_by_issue[issue["number"]] = sorted(issue.get("labels", []))
            names_by_issue[issue["number"]] = set(issue.get("named", []))
    duplicates = dedup_sites.closed_duplicates(root / DEDUP_RULINGS)
    runs = load_runs(root)
    package_path = root / PACKAGE_RUNS
    package: dict[str, Any] = json.loads(ledgerlib.read_text(package_path)) if package_path.exists() else {}
    package_issues: dict[str, Any] = package.get("issues", {})
    package_cases: dict[str, Any] = dict(package.get("cases", {})) | dict(package.get("row_cases", {}))
    spec_cases: dict[str, Any] = {}
    if (root / PACKAGE_CASES).exists():
        with (root / PACKAGE_CASES).open("rb") as handle:
            spec_cases = {case["id"]: case for case in tomllib.load(handle).get("case", [])}
    for stage, rules in config.items():
        for identifier, entry in (rules.get("issues") or {}).items():
            if not isinstance(entry.get("issue"), int) or not str(entry.get("reading", "")).strip():
                raise SystemExit(f"{CONFIG}: stages.{stage}.issues.{identifier} needs an `issue` and a `reading`")
    recorded_calls = replays.load_calls(root)
    scripts: dict[str, dict[str, Any]] = {}
    statements_by_stage: dict[str, set[str]] = {}
    files: dict[str, dict[str, Any]] = {}
    by_stage: dict[str, dict[str, Any]] = {}
    skipped: dict[str, str] = {}
    every: list[dict[str, Any]] = []
    for stage in stages:
        rules = config.get(stage, {})
        if rules.get("skip"):
            skipped[stage] = rules["skip"]
            continue
        report_path = root / stage / "diff" / "diff_report.json"
        if not report_path.exists():
            raise SystemExit(f"{stage}: no diff/diff_report.json, and no `skip` entry in {CONFIG}")
        report = json.loads(ledgerlib.read_text(report_path))
        lists = defect_lists(report, rules, stage)
        if not lists:
            raise SystemExit(f"{stage}: no `live_defects` or `known_bugs` list, and no entry in {CONFIG}")
        committed: dict[str, dict[str, Any]] | None = None
        if rules.get("manifest"):
            committed = manifest_entries(rules, json.loads(ledgerlib.read_text(root / stage / rules["manifest"])))
        folders = Folders(root, stage)
        statements = statement_names(root, stage)
        statements_by_stage[stage] = statement_names(root, stage, qualified=True)
        stage_run = (replayed.get("by_stage", {}).get(stage, {}) or {}).get("differential")
        records = []
        for path, rows in lists:
            for row in rows:
                entry = None
                if committed is not None:
                    identifier = str(_first(row, (rules["id"],) if rules.get("id") else ID_FIELDS) or "")
                    if identifier not in committed:
                        raise SystemExit(f"{stage}: row `{identifier}` is not in {rules['manifest']}")
                    entry = committed[identifier]
                records.append(
                    record_of(
                        stage,
                        path,
                        row,
                        rules,
                        folders,
                        entry,
                        catalog,
                        statements,
                        labels_by_issue,
                        stage_run,
                        runs,
                        names_by_issue,
                        duplicates,
                    )
                )
        for record in records:
            classify(record, package_issues, package_cases)
        ids = Counter(r["id"] for r in records)
        repeated = sorted(i for i, n in ids.items() if n > 1)
        if repeated:
            raise SystemExit(f"{stage}: defect ids used by more than one row: {repeated}")
        unlinked = sorted(set(rules.get("issues") or {}) - set(ids))
        if unlinked:
            raise SystemExit(f"{CONFIG}: stages.{stage}.issues names rows the report does not have: {unlinked}")
        absent = sorted(set(committed or {}) - set(ids))
        if absent:
            raise SystemExit(f"{stage}: {rules['manifest']} has defects with no row in the report: {absent}")
        records.sort(key=lambda r: r["id"])
        script = replays.calls_of(root, stage, recorded_calls)
        script["verdicts_computed_by_the_run"] = verdicts_computed(root, stage, rules)
        if script["verdicts_computed_by_the_run"]:
            # What was read, in the words of the entry: it goes to the rendered section with the tier.
            script["marks"] = {
                "computed_in": f"{stage}/{rules['verdicts']['computed_in']}",
                "reading": " ".join(rules["verdicts"]["reading"].split()),
            }
        left = attribute(records, script.pop("calls"))
        for record in records:
            stage_evidence(record, script)
        script["calls_given_to_a_row"] = sum(seen["calls"] for r in records for seen in r["stage_script_calls"])
        script["calls_given_to_no_row"] = left
        scripts[stage] = script
        files[f"{OUTPUT_DIR}/{stage}.json"] = {
            "note": f"Generated by tools/ledger/build_ledger.py from {stage}/diff/diff_report.json. See {SCHEMA}.",
            "stage": stage,
            "stage_script": script,
            "defects": records,
        }
        by_stage[stage] = totals_of(records)
        every.extend(records)
    # An issue the package runs classify and no stage report lists: a row from each of its cases that
    # names the stage of its domain.
    reached = {r["issue"] for r in every if r["issue"]}
    for case_id, case in sorted(spec_cases.items()):
        stage = case.get("stage")
        if not stage or int(case["issue"]) in reached:
            continue
        key = f"{OUTPUT_DIR}/{stage}.json"
        if key not in files:
            raise SystemExit(f"{PACKAGE_CASES}: case {case_id} names `{stage}`, which has no rows file")
        if case_id not in package_cases:
            raise SystemExit(f"{PACKAGE_CASES}: case {case_id} has no run in {PACKAGE_RUNS}")
        record = package_record(stage, case_id, case, package_cases[case_id], package, labels_by_issue)
        classify(record, package_issues, package_cases)
        rows = files[key]["defects"]
        if any(r["id"] == record["id"] for r in rows):
            raise SystemExit(f"{stage}: defect id {record['id']} already used")
        rows.append(record)
        rows.sort(key=lambda r: r["id"])
        by_stage[stage] = totals_of(rows)
        every.append(record)
    known = {f"{r['stage']}:{r['id']}": r for r in every}
    for case_id, case in sorted(spec_cases.items()):
        for name in case.get("rows", []):
            if name not in known or known[name]["issue"] != case["issue"]:
                raise SystemExit(
                    f"{PACKAGE_CASES}: case {case_id} names row {name}, which is not a row of #{case['issue']}"
                )
    for record in every:
        record["run_records"] = run_records(record, package)
    proof_replays = {
        stage: (entry.get("proof") or {}).get("status") == "passed"
        and (entry.get("proof") or {}).get("inputs_unchanged_since") is True
        for stage, entry in (replayed.get("by_stage") or {}).items()
    }
    classes = issue_classes.build(snapshot_issues, every, package, statements_by_stage, proof_replays)
    totals = totals_of(every)
    reached = {r["issue"] for r in every if r["issue"]}
    totals["distinct_issues"] = len(reached)
    taken = runs.get("stages", {})
    return {
        "files": files,
        # Written by build_all next to the files of the stages; not one of them.
        "issue_classes": {issue_classes.OUTPUT: classes},
        "by_stage": by_stage,
        "summary": {
            "path": OUTPUT_DIR,
            "schema": SCHEMA,
            "stages_read": len(by_stage),
            "stages_with_rows": sum(1 for totals in by_stage.values() if totals["rows"]),
            # A stage whose defect list is present and empty: read, with no defect row.
            "stages_read_with_no_row": sorted(stage for stage, totals in by_stage.items() if not totals["rows"]),
            "stages_skipped": skipped,
            "totals": totals,
            "issues": {
                "in_the_snapshot": len(labels_by_issue),
                "reached_by_a_row": len(reached & set(labels_by_issue)),
                "of_the_snapshot_reached_by_no_row": sorted(set(labels_by_issue) - reached),
                "named_by_a_row_and_absent_from_the_snapshot": sorted(reached - set(labels_by_issue)),
                "rows_without_an_issue": sorted(f"{r['stage']}:{r['id']}" for r in every if not r["issue"]),
            },
            "package_runs": {
                "path": PACKAGE_RUNS,
                "issues_classified": len(package_issues),
                "rows_classified": sum(1 for r in every if r["classification"]),
                "issues_classified_with_no_row": sorted(int(i) for i in package_issues if int(i) not in reached),
                "rows_written_from_a_case": sorted(
                    f"{r['stage']}:{r['id']}" for r in every if r["issue_source"] == "package-case"
                ),
                "rows_of_a_classified_issue_its_cases_do_not_name": sorted(
                    f"{r['stage']}:{r['id']}"
                    for r in every
                    if r["issue"] and str(r["issue"]) in package_issues and not r["classification"]
                ),
            },
            "issue_classes": issue_classes.totals(classes),
            "run_records": {
                "rows_by_kind": dict(
                    sorted(
                        Counter(kind for r in every for kind in sorted({x["kind"] for x in r["run_records"]})).items()
                    )
                ),
                "rows_without_a_run_record_with_an_image": sorted(
                    f"{r['stage']}:{r['id']}" for r in every if not any(x["images"] for x in r["run_records"])
                ),
                "rows_whose_only_record_failed": sorted(
                    f"{r['stage']}:{r['id']}"
                    for r in every
                    if r["run_records"] and all(x["status"] == "failed" for x in r["run_records"])
                ),
            },
            "rows_marked_not_reproduced_by_the_stage_script": sorted(
                f"{r['stage']}:{r['id']}" for r in every if any(v is False for v in r["claimed"]["reproduced"].values())
            ),
            "stage_scripts": {
                "path": replays.CALLS,
                "stages_with_recorded_calls": sum(1 for s in scripts.values() if s["recorded"] and s["current"]),
                "stages_without_current_recorded_calls": sorted(
                    stage for stage, s in scripts.items() if not (s["recorded"] and s["current"])
                ),
                "stages_with_no_recorded_call": sorted(
                    stage for stage, s in scripts.items() if s["current"] and not s["calls_recorded"]
                ),
                "calls_without_an_end": sum(s.get("calls_without_an_end", 0) for s in scripts.values() if s["current"]),
                "calls_whose_program_may_have_run_on": sum(
                    s.get("calls_whose_program_may_have_run_on", 0) for s in scripts.values() if s["current"]
                ),
                "stages_whose_marks_are_computed_by_the_run_as_read": sorted(
                    stage for stage, s in scripts.items() if s["verdicts_computed_by_the_run"] is True
                ),
                "how_the_marks_are_computed_as_read": {
                    stage: s["marks"] for stage, s in sorted(scripts.items()) if "marks" in s
                },
                "stages_whose_file_of_marks_changed_since_it_was_read": sorted(
                    stage for stage, s in scripts.items() if s["verdicts_computed_by_the_run"] is False
                ),
                "stages_seen_to_run_no_frama_c_on_a_source_file": sorted(
                    stage for stage, s in scripts.items() if s["runs_no_frama_c_on_a_source_file"] is True
                ),
                "stages_whose_script_can_go_round_the_recorder": sorted(
                    stage for stage, s in scripts.items() if s.get("scripts_that_can_go_round_the_recorder")
                ),
                "calls_recorded": sum(s.get("calls_recorded", 0) for s in scripts.values() if s["current"]),
                "calls_on_a_source_file": sum(
                    s.get("calls_on_a_source_file", 0) for s in scripts.values() if s["current"]
                ),
                "calls_given_to_a_row": sum(s["calls_given_to_a_row"] for s in scripts.values()),
                "calls_given_to_no_row": dict(
                    sorted(sum((Counter(s["calls_given_to_no_row"]) for s in scripts.values()), Counter()).items())
                ),
            },
            "reproducer_runs": {
                "path": RUNS,
                "present": bool(runs),
                "stages_run": len(taken),
                "images": sorted({entry["image"]["id"] for entry in taken.values()}),
                "frama_c": sorted({entry["frama_c"] for entry in taken.values()}),
                "dates": sorted({entry["date"] for entry in taken.values()}),
                "source_trees": sorted(
                    {
                        f"{tree['path']} at {tree['head']}, {tree['tracked_files_modified']} tracked files modified"
                        if (tree := entry.get("source_tree"))
                        else "unknown"
                        for entry in taken.values()
                    }
                ),
                "sanitizer_probe": sorted(
                    {
                        f"{cc}: link {probe.get('link_exit_code')}, run {probe.get('run_exit_code')}"
                        for entry in taken.values()
                        for cc, probe in entry.get("sanitizer_probe", {}).items()
                    }
                ),
            },
        },
    }


def _committed_checks(run: dict[str, Any]) -> str:
    """What the stage commits about the output of a command that was run."""
    kinds = [check.get("kind") for check in run.get("checks", [])]
    if not kinds:
        return "no_committed_check"
    return "exit_code_only" if all(kind in EXIT_ONLY for kind in kinds) else "expected_output"


def totals_of(records: list[dict[str, Any]]) -> dict[str, Any]:
    commands = [c for r in records for c in r["reproducer"]["commands"]]
    ran = [run for r in records if r["executed_run"] for run in r["executed_run"]["commands"]]
    reproducers = [c for c in commands if c["role"] == "reproducer"]
    with_exec = [r for r in records if r["reproducer"]["exec"]]
    return {
        "rows": len(records),
        "rows_with_an_issue": sum(1 for r in records if r["issue"]),
        "issue_taken_from": dict(sorted(Counter(str(r["issue_source"]) for r in records).items())),
        "rows_claimed_reproduced_by_the_stage_script": sum(
            1 for r in records if any(v is True for v in r["claimed"]["reproduced"].values())
        ),
        "rows_with_a_reproducer_entry": sum(
            1 for r in records if any(c["role"] == "reproducer" for c in r["reproducer"]["commands"])
        ),
        "reproducer_entries_by_kind": dict(sorted(Counter(c["kind"] for c in reproducers).items())),
        "command_lines_that_can_be_run_as_written": sum(1 for c in commands if is_runnable(c)),
        "rows_with_a_reproducer_that_can_be_run_as_written": sum(
            1 for r in records if any(c["role"] == "reproducer" and is_runnable(c) for c in r["reproducer"]["commands"])
        ),
        "command_lines_with_a_current_run": sum(
            len(r["executed_run"]["commands"]) for r in records if r["executed_run"]
        ),
        "rows_with_an_executed_run": sum(1 for r in records if r["executed_run"] and r["executed_run"]["commands"]),
        # Three kinds of record of a run, counted apart: a command line the ledger ran and read; a call the
        # stage's script made, which the ledger only saw pass by; the replay of the whole script.
        "rows_by_record_of_a_run": {
            "a_command_line_run_by_the_ledger": sum(1 for r in records if r["executed_run"]),
            "a_call_of_the_stage_script_given_to_the_row": sum(1 for r in records if r["stage_script_calls"]),
            "the_replay_of_the_stage_script_that_wrote_the_report": sum(1 for r in records if under_a_replay_record(r)),
            "none_of_the_three": sum(
                1 for r in records if not (r["executed_run"] or r["stage_script_calls"] or under_a_replay_record(r))
            ),
        },
        # A command that ran says nothing by itself: what counts is what its stage commits about the output.
        "command_lines_run_by_what_the_stage_commits": dict(
            sorted(Counter(_committed_checks(run) for run in ran).items())
        ),
        "command_lines_run_that_met_a_committed_expected_output": sum(
            1
            for run in ran
            if _committed_checks(run) == "expected_output" and all(c.get("met") is True for c in run["checks"])
        ),
        "rows_by_tier_and_reproducer_kinds": dict(
            sorted(
                Counter(
                    f"{r['evidence_tier']}: "
                    + (
                        "+".join(sorted({c["kind"] for c in r["reproducer"]["commands"] if c["role"] == "reproducer"}))
                        or "none"
                    )
                    for r in records
                ).items()
            )
        ),
        "runs_dropped_as_stale": sum(r["runs_dropped_as_stale"] for r in records),
        "evidence_state": {s: n for s in STATES if (n := sum(1 for r in records if r["evidence_state"] == s))},
        "evidence_tier": dict(sorted(Counter(str(r["evidence_tier"]) for r in records).items())),
        "confirmed": sum(1 for r in records if r["confirmed"]),
        "rows_with_a_concrete_execution": len(with_exec),
        "ub_clean": dict(sorted(Counter(str(r["reproducer"]["ub_clean"]) for r in with_exec).items())),
        "impact_computed": sum(1 for r in records if r["impact"]),
        # Rows whose issue's cases compute an impact; a case that ran and decided nothing computes none.
        "rows_classified_by_the_package_runs": sum(
            1 for r in records if r["classification"] and r["classification"]["impacts"]
        ),
        "rows_whose_cases_compute_no_impact": sum(
            1 for r in records if r["classification"] and not r["classification"]["impacts"]
        ),
        "rows_written_from_a_package_case": sum(1 for r in records if r["issue_source"] == "package-case"),
        "claimed_labels": dict(
            sorted(
                Counter(
                    v.lower() for r in records for k, v in r["claimed"]["labels"].items() if k in CLASS_FIELDS
                ).items()
            )
        ),
    }
