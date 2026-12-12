"""The hook matrix as data: which upstream function is said to call which extracted function.

The drop-in layers describe their wiring in Markdown tables (`dropin-integration/*/TCB_AUDIT.md`):
one row per issue or per upstream entry point, naming the upstream file and the extracted function
it is routed to. `ledger/hooks.json` holds those tables, cell for cell, and the Markdown tables are
rendered from it. It is a record written by hand: a row says what its author intended.

This module derives, from the cells of each row, the issue numbers, the upstream files and the
extracted functions it names, and resolves every function against the values that the extracted
interfaces of this repository declare. A name that no interface declares is reported, not hidden:
it is a table that no longer matches the code. Whether a named function is called at run time, and
with what arguments, is not decided here; that is the coverage run and the wiring audit.

    python tools/ledger/hooks.py --import-markdown   # first conversion: tables -> ledger/hooks.json
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from typing import Any

import ledgerlib
from ledgerlib import read_text

HOOKS = "ledger/hooks.json"
DOCUMENTS = "dropin-integration/*/TCB_AUDIT.md"

_SEPARATOR = re.compile(r"^\|(?:\s*:?-{2,}:?\s*\|)+\s*$")
_ROLES = (
    ("symbol", re.compile(r"rocq symbol|rocq function|routed|entrypoint|symbol\(s\)|extracted `\w+` symbol", re.I)),
    ("adapter", re.compile(r"adapter hook", re.I)),
    ("upstream", re.compile(r"upstream|patched|frama-c `hptmap`|^files$", re.I)),
    ("issue", re.compile(r"issue|defect|target|scope", re.I)),
)
_CODE = re.compile(r"`([^`\n]+)`")
_BARE_PIPE = re.compile(r"(?<!\\)\|")
_ISSUE = re.compile(r"#(\d+)")
_RANGE = re.compile(r"#(\d+)`?\s*(?:-{1,2}|–|to)\s*`?#(\d+)")
_PATH = re.compile(r"^[\w.+*{},-]+(?:/[\w.+*{},-]+)+/?$|^[\w.+-]+\.(?:ml|mli|mll|mly|c|h|why|mlw|patch|json)$")
_VALUE = re.compile(r"^(?:([A-Z]\w*)\.)?([a-z_][\w']*)$")
_VAL = re.compile(r"(?m)^val\s+([a-z_][\w']*)\s*:")


def _closing_run(body: str, start: int, length: int) -> int:
    """Index of the next run of exactly `length` backticks at or after `start`, or -1."""
    i = start
    while i < len(body):
        if body[i] == "`":
            j = i
            while j < len(body) and body[j] == "`":
                j += 1
            if j - i == length:
                return i
            i = j
        else:
            i += 1
    return -1


def split_row(line: str) -> list[str]:
    """Cells of one Markdown table line, as their author meant them.

    A `|` that is escaped, or that sits inside a code span (a run of backticks closed by a run of
    the same length), does not split. GitHub splits on an unescaped `|` even inside a code span;
    `render_table` escapes those, so the rendered row has the cells read here.
    """
    cells: list[str] = []
    current: list[str] = []
    body = line.strip()
    body = body[1:] if body.startswith("|") else body
    i = 0
    while i < len(body):
        ch = body[i]
        if ch == "\\" and i + 1 < len(body) and body[i + 1] == "|":
            current.append("\\|")
            i += 2
        elif ch == "`":
            run = i
            while run < len(body) and body[run] == "`":
                run += 1
            close = _closing_run(body, run, run - i)
            stop = run if close == -1 else close + (run - i)  # an unclosed run is literal text
            current.append(body[i:stop])
            i = stop
        elif ch == "|":
            cells.append("".join(current).strip())
            current = []
            i += 1
        else:
            current.append(ch)
            i += 1
    if "".join(current).strip():
        cells.append("".join(current).strip())
    return cells


def tables(text: str) -> list[dict[str, Any]]:
    """Every Markdown table of a document: first and last line (1-based), section heading, cells."""
    lines = text.split("\n")
    found, i, heading = [], 0, ""
    while i < len(lines):
        if lines[i].startswith("#"):
            heading = lines[i].lstrip("#").strip()
        if lines[i].startswith("|") and i + 1 < len(lines) and _SEPARATOR.match(lines[i + 1]):
            j = i + 2
            while j < len(lines) and lines[j].startswith("|"):
                j += 1
            found.append(
                {
                    "first_line": i + 1,
                    "last_line": j,
                    "section": heading,
                    "columns": split_row(lines[i]),
                    "align": split_row(lines[i + 1]),
                    "rows": [split_row(line) for line in lines[i + 2 : j]],
                }
            )
            i = j
        else:
            i += 1
    return found


def roles(columns: list[str]) -> dict[str, list[int]]:
    """Which columns play which role, decided by their titles; a column has at most one role."""
    out: dict[str, list[int]] = {}
    for index, title in enumerate(columns):
        for role, pattern in _ROLES:
            if pattern.search(title.strip()):
                out.setdefault(role, []).append(index)
                break
    return out


def is_hook_table(columns: list[str]) -> bool:
    found = roles(columns)
    return "symbol" in found or ("issue" in found and "upstream" in found)


def _outside_parentheses(cell: str) -> str:
    out, depth, in_code = [], 0, False
    for ch in cell:
        if ch == "`":
            in_code = not in_code
        if not in_code and ch == "(":
            depth += 1
        elif not in_code and ch == ")":
            depth = max(0, depth - 1)
        elif depth == 0:
            out.append(ch)
    return "".join(out)


def derive(columns: list[str], cells: list[str]) -> dict[str, Any]:
    """Issue numbers, upstream files and extracted functions named by one row."""
    found = roles(columns)

    def cell(role: str) -> str:
        return " ; ".join(cells[index] for index in found.get(role, []) if index < len(cells))

    issue_cell = cell("issue")
    issues = {int(n) for n in _ISSUE.findall(issue_cell)}
    for low, high in _RANGE.findall(issue_cell):
        if int(low) < int(high) <= int(low) + 200:
            issues.update(range(int(low), int(high) + 1))
    files = [code for code in _CODE.findall(cell("upstream")) if _PATH.match(code)]
    symbols: list[dict[str, str]] = []
    # A header such as "Routed `Hptmap_core_rocq` Symbol(s)" names the module of the unqualified names below it.
    named = {
        code
        for index in found.get("symbol", [])
        for code in _CODE.findall(columns[index])
        if re.fullmatch(r"[A-Z]\w*_rocq", code)
    }
    module = named.pop() if len(named) == 1 else ""
    for code in _CODE.findall(_outside_parentheses(cell("symbol"))):
        match = _VALUE.match(code.strip())
        if not match:
            if re.fullmatch(r"[A-Z]\w*_rocq", code.strip()):
                module = code.strip()
            continue
        if match.group(1):
            if not match.group(1).endswith("_rocq"):
                continue  # a qualified name of upstream code, not of an extracted module
            module = match.group(1)
        entry = {"name": match.group(2)}
        if module:
            entry["module"] = module
        if entry not in symbols:
            symbols.append(entry)
    return {"issues": sorted(issues), "upstream_files": files, "symbols": symbols}


def declared_values(root: Path) -> dict[str, set[str]]:
    """OCaml module name -> values declared at the top level of its extracted interface."""
    out: dict[str, set[str]] = {}
    for rel in ledgerlib.tracked_files(root, "*/rocq/extracted/*.mli"):
        module = rel.rsplit("/", 1)[-1][: -len(".mli")]
        out.setdefault(module[0].upper() + module[1:], set()).update(_VAL.findall(read_text(root / rel)))
    return out


def module_stages(root: Path) -> dict[str, str]:
    """OCaml module name of an extracted interface -> the directory that extracts it."""
    out: dict[str, str] = {}
    for rel in ledgerlib.tracked_files(root, "*/rocq/extracted/*.mli"):
        module = rel.rsplit("/", 1)[-1][: -len(".mli")]
        out[module[0].upper() + module[1:]] = rel.split("/")[0]
    return out


def resolve(symbol: dict[str, str], declared: dict[str, set[str]]) -> dict[str, Any]:
    """Where a named function is declared: one module, several, or none."""
    if "module" in symbol:
        if symbol["module"] not in declared:
            return {"status": "module not extracted here", "modules": []}
        ok = symbol["name"] in declared[symbol["module"]]
        return {"status": "declared" if ok else "not declared", "modules": [symbol["module"]] if ok else []}
    modules = sorted(module for module, values in declared.items() if symbol["name"] in values)
    if not modules:
        return {"status": "not declared", "modules": []}
    return {"status": "declared" if len(modules) == 1 else "declared by several modules", "modules": modules}


def load(root: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(read_text(root / HOOKS))
    return data


def build(root: Path, data: dict[str, Any] | None = None) -> dict[str, Any]:
    """The hook matrix with what each row names and where each named function is declared."""
    declared = declared_values(root)
    stages = module_stages(root)
    data = load(root) if data is None else data
    out_tables = []
    totals = {
        "tables": 0,
        "rows": 0,
        "rows_naming_a_function": 0,
        "functions_named": 0,
        "declared": 0,
        "declared_by_several_modules": 0,
    }
    undeclared: list[dict[str, Any]] = []
    by_stage: dict[str, dict[str, Any]] = {}
    for table in data["tables"]:
        rows = []
        for index, cells in enumerate(table["rows"]):
            if len(cells) != len(table["columns"]):
                raise SystemExit(
                    f"{HOOKS}: {table['document']} table {table['id']} row {index + 1} has {len(cells)} cells"
                )
            facts = derive(table["columns"], cells)
            for symbol in facts["symbols"]:
                symbol.update(resolve(symbol, declared))
                totals["functions_named"] += 1
                if symbol["status"] == "declared":
                    totals["declared"] += 1
                    module = symbol["modules"][0]
                    entry = by_stage.setdefault(stages[module], {"rows": set(), "functions": set()})
                    entry["rows"].add((table["document"], table["id"], index))
                    entry["functions"].add(f"{module}.{symbol['name']}")
                elif symbol["status"] == "declared by several modules":
                    # The row does not say which module it means: the name is attributed to no stage.
                    totals["declared_by_several_modules"] += 1
                else:
                    undeclared.append({"document": table["document"], "table": table["id"], "row": index + 1, **symbol})
            totals["rows"] += 1
            totals["rows_naming_a_function"] += bool(facts["symbols"])
            rows.append(facts)
        totals["tables"] += 1
        out_tables.append({key: table[key] for key in ("layer", "document", "id", "section")} | {"rows": rows})
    return {
        "source": HOOKS,
        "totals": totals,
        "not_declared": undeclared,
        "by_stage": {
            stage: {"rows": len(entry["rows"]), "functions_named": sorted(entry["functions"])}
            for stage, entry in sorted(by_stage.items())
        },
        "tables": out_tables,
    }


def render_table(table: dict[str, Any]) -> str:
    """The Markdown of one recorded table."""

    def row(cells: list[str]) -> str:
        # A pipe left unescaped in a cell is inside a code span: escape it, or GitHub splits the cell there.
        return "| " + " | ".join(_BARE_PIPE.sub(r"\\|", cell) for cell in cells) + " |"

    return "\n".join([row(table["columns"]), "| " + " | ".join(table["align"]) + " |", *map(row, table["rows"])])


def import_markdown(root: Path) -> dict[str, Any]:
    """First conversion: read the hook tables out of the layer audit documents."""
    out = []
    for rel in ledgerlib.tracked_files(root, DOCUMENTS):
        ordinal = 0
        for table in tables(read_text(root / rel)):
            if not is_hook_table(table["columns"]):
                continue
            ordinal += 1
            out.append(
                {
                    "layer": rel.split("/")[1],
                    "document": rel,
                    "id": f"hooks-{ordinal}",
                    "section": table["section"],
                    "columns": table["columns"],
                    "align": table["align"],
                    "rows": table["rows"],
                    "first_line": table["first_line"],
                    "last_line": table["last_line"],
                }
            )
    return {
        "note": "Written by hand, cell for cell: the hook tables of the drop-in layer audits. The Markdown tables are "
        "rendered from this file (tools/ledger/render_docs.py); tools/ledger/hooks.py derives what each row names.",
        "tables": out,
    }


MARKER = "(python tools/ledger/render_docs.py)"


def wrap_tables(root: Path, data: dict[str, Any]) -> None:
    """Put each imported table between generated-block markers, in place, from the last one up."""
    by_document: dict[str, list[dict[str, Any]]] = {}
    for table in data["tables"]:
        by_document.setdefault(table["document"], []).append(table)
    for document, found in by_document.items():
        lines = read_text(root / document).split("\n")
        for table in sorted(found, key=lambda t: -t["first_line"]):
            first, last = table["first_line"] - 1, table["last_line"]
            if first and lines[first - 1].startswith("<!-- BEGIN GENERATED: "):
                continue  # already wrapped
            lines[first:last] = [
                f"<!-- BEGIN GENERATED: {table['id']} {MARKER} -->",
                *lines[first:last],
                f"<!-- END GENERATED: {table['id']} -->",
            ]
        ledgerlib.write_text(root / document, "\n".join(lines))


def main(argv: list[str]) -> int:
    root = ledgerlib.REPO_ROOT
    if "--import-markdown" in argv:
        data = import_markdown(root)
        wrap_tables(root, data)
        for table in data["tables"]:
            table.pop("first_line")
            table.pop("last_line")
        ledgerlib.write_text(root / HOOKS, ledgerlib.dump_json(data))
        print(f"wrote {HOOKS}: {len(data['tables'])} tables, {sum(len(t['rows']) for t in data['tables'])} rows")
        return 0
    matrix = build(root)
    print(json.dumps(matrix["totals"]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
