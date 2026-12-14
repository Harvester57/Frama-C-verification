"""The defect fragment a stage's differential script writes into its report.

A stage whose `diff/run_diff.sh` writes the key `ledger_defects` into `diff/diff_report.json` lists
its defects in the names `defects.py` reads, and `defects.py` takes them as they are, in place of the
adapter rules of `ledger/defects.toml` (`lists`, `id`) that read the other reports. The fragment
holds only what the stage knows: the identifier, the issue it tracks, its own labels, what its run
reproduced and the commands. What the ledger computes (where the issue comes from, the evidence, the
executed runs, the class, the reach) is never in it. Its schema is `ledger/schema/defect_fragment.json`.

The stage's script writes the key itself: a replay copies the stage's own folders into its container,
not this module, and brings back `diff/diff_report.json` only.

    python tools/ledger/fragment.py [stage]...   # check the fragments of the stages' reports (all by default)
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from typing import Any

import ledgerlib

KEY = "ledger_defects"
SCHEMA = "ledger/schema/defect_fragment.json"

_TYPES: dict[str, Any] = {
    "object": dict, "array": list, "string": str, "integer": int, "number": (int, float), "boolean": bool,
    "null": type(None),
}  # fmt: skip


def violations(value: Any, schema: dict[str, Any], where: str = "$") -> list[str]:
    """The part of JSON Schema that the fragment schema uses, with no dependency."""
    kinds = schema.get("type")
    if kinds is not None:
        allowed = [kinds] if isinstance(kinds, str) else kinds
        if not any(
            isinstance(value, _TYPES[k]) and not (k in ("integer", "number") and isinstance(value, bool))
            for k in allowed
        ):
            return [f"{where}: {type(value).__name__} is not {allowed}"]
    found: list[str] = []
    if isinstance(value, str) and len(value) < schema.get("minLength", 0):
        found.append(f"{where}: shorter than {schema['minLength']}")
    if isinstance(value, int) and not isinstance(value, bool) and value < schema.get("minimum", value):
        found.append(f"{where}: below {schema['minimum']}")
    if isinstance(value, dict):
        properties = schema.get("properties", {})
        found += [f"{where}: no `{key}`" for key in schema.get("required", []) if key not in value]
        for key, item in value.items():
            if key in properties:
                found += violations(item, properties[key], f"{where}.{key}")
            elif schema.get("additionalProperties", True) is False:
                found.append(f"{where}: unexpected `{key}`")
    if isinstance(value, list) and isinstance(schema.get("items"), dict):
        for index, item in enumerate(value):
            found += violations(item, schema["items"], f"{where}[{index}]")
    return found


def load_schema(root: Path = ledgerlib.REPO_ROOT) -> dict[str, Any]:
    schema: dict[str, Any] = json.loads(ledgerlib.read_text(root / SCHEMA))
    return schema


def check(rows: Any, schema: dict[str, Any]) -> list[str]:
    """What is wrong with a fragment: its schema, and an identifier given twice."""
    found = violations(rows, schema, f"$.{KEY}")
    if isinstance(rows, list):
        ids = [str(row["id"]) for row in rows if isinstance(row, dict) and "id" in row]
        found += [f"$.{KEY}: `{name}` is given twice" for name in sorted({i for i in ids if ids.count(i) > 1})]
    return found


def main(argv: list[str]) -> int:
    root = ledgerlib.REPO_ROOT
    stages = argv or [s["dir"] for s in ledgerlib.load_registry()]
    schema = load_schema(root)
    bad = 0
    for stage in stages:
        path = root / stage / "diff" / "diff_report.json"
        if not path.is_file():
            continue
        report = json.loads(ledgerlib.read_text(path))
        if KEY not in report:
            continue
        problems = check(report[KEY], schema)
        bad += bool(problems)
        print(f"{stage}: {len(report[KEY])} rows" + ("" if not problems else "; " + "; ".join(problems[:5])))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main([re.sub(r"/+$", "", a) for a in sys.argv[1:]]))
