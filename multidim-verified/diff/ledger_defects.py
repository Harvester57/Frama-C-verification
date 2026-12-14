"""Append the defect rows of diff_report.json, in the names of the defect ledger, as `ledger_defects`.

run_diff.sh runs it once the report is written: python3 ledger_defects.py REPORT. The ledger
(tools/ledger/defects.py, ledger/schema/defect_fragment.json) reads this list and no other part of the
report. The rest of the report is left byte for byte as it was.
"""
import json
import sys

# This stage's names for what the ledger reads (first non-empty key wins; the booleans are
# true when every key named is true).
SOURCES = ["known_bugs"]
NAMES = {
    "id": ["bug_id"],
    "summary": ["description"],
    "upstream_location": ["location"],
    "category": ["category"],
    "class": ["class"],
    "status": ["status"],
    "reproduced": ["reproduced_live"],
}
COMMANDS = {
    "reproducers": ["command", "reproducer", "reproducer_file"],
    "controls": ["control_command"],
}

def at(node, dotted):
    for key in dotted.split("."):
        node = node[key]
    if isinstance(node, dict):
        node = [{"id": key, **value} for key, value in node.items()]
    return node


def issue_of(value):
    if isinstance(value, bool):
        return None
    if isinstance(value, int):
        return value if value > 0 else None
    text = str(value).strip().lstrip("#")
    return int(text) if text.isdigit() and int(text) > 0 else None


def command(entry):
    if isinstance(entry, str):
        return entry
    if not isinstance(entry, dict):
        return None
    spelled = entry.get("cmd", entry.get("command"))
    if isinstance(spelled, list):
        spelled = " ".join(str(part) for part in spelled)
    if not isinstance(spelled, str):
        return entry.get("file") if isinstance(entry.get("file"), str) else None
    return {"cmd": spelled, "cwd": entry["cwd"]} if isinstance(entry.get("cwd"), str) else spelled


def entries(value):
    return value if isinstance(value, list) else [value]


path = sys.argv[1]
with open(path, encoding="utf-8") as handle:
    text = handle.read()
report = json.loads(text)
if "ledger_defects" in report:
    sys.exit(f"{path} already holds ledger_defects")
rows = []
for d in [row for source in SOURCES for row in at(report, source)]:
    row = {}
    for name, keys in NAMES.items():
        found = [d[k] for k in keys if d.get(k) not in (None, "")]
        if name in ("reproduced", "control_passed"):
            found = [v for v in found if isinstance(v, bool)]
            if found:
                row[name] = all(found)
        elif name == "issue":
            if found and issue_of(found[0]):
                row[name] = issue_of(found[0])
        elif name in ("id",):
            if found:
                row[name] = str(found[0])
        elif name in ("summary", "upstream_location"):
            if found and isinstance(found[0], str):
                row[name] = found[0]
        elif found and isinstance(found[0], (str, int)) and not isinstance(found[0], bool):
            row[name] = str(found[0])
    # A mapping from a file to its command lines gives each line the role of its file: a file the
    # row's controls name is a control.
    named = " ".join(str(c) for k in COMMANDS.get("controls", []) for c in entries(d.get(k)) if c)
    lists = {"reproducers": [], "controls": []}
    for name, keys in COMMANDS.items():
        for k in keys:
            value = d.get(k)
            if value in (None, "", [], {}):
                continue
            if isinstance(value, dict) and not ({"cmd", "command", "file"} & set(value)):
                for file, lines in value.items():
                    role = "controls" if file in named or file.rsplit("/", 1)[-1] in named else name
                    lists[role] += [command(c) for c in entries(lines)]
            else:
                lists[name] += [command(c) for c in entries(value)]
    for name, found in lists.items():
        unique = []
        for c in found:
            if c and c not in unique:
                unique.append(c)
        if unique:
            row[name] = unique
    rows.append(row)
body = text.rstrip()
if not body.endswith("}"):
    sys.exit(f"{path} does not end with a JSON object")
inner = body[:-1].rstrip()
block = json.dumps(rows, indent=2, ensure_ascii=False).replace("\n", "\n  ")
with open(path, "w", encoding="utf-8", newline="\n") as handle:
    handle.write(inner + ("," if report else "") + '\n  "ledger_defects": ' + block + "\n}" + text[len(body):])
