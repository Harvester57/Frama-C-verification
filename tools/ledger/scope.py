"""What each stage's Rocq model contains: the facts behind the scope box of a stage README.

`ledger/scope.toml` is a reviewed description, written by hand: for each stage one or two sentences
saying what the model represents, the central types of the model, and what the model leaves out.
Every statement about what is left out names the declaration it was read from.

This module does not take a count from that file. For each central type it finds the declaration in
the stage's Rocq source and counts its constructors or fields; for each statement it checks that
the declaration it names exists (a statement about a file as a whole, such as the list of an
`Extraction` command, names the file only). A description whose declarations are gone fails the
ledger build, and a count changes when the source changes. A type that a stage takes from a sibling
stage is named by a path that starts with `../`.

It reads text, not meaning: it cannot tell whether a sentence is a fair description of the type it
points at. The figure kind of the sentences is "recorded", that of the counts "computed".
"""

from __future__ import annotations

import posixpath
import re
import tomllib
from pathlib import Path
from typing import Any

from ledgerlib import read_text, strip_comments

REGISTRY = "ledger/scope.toml"

_KEYWORDS = (
    "Inductive|CoInductive|Variant|Record|Structure|Class|Definition|Fixpoint|CoFixpoint|Function|"
    "Theorem|Lemma|Corollary|Proposition|Example|Fact|Remark|Instance|Notation|Parameter|Axiom|with"
)
_DECLARATION = re.compile(
    r"(?m)^[ \t]*(?:#\[[^\]]*\][ \t\n]*)?(?:(?:Local|Global|Program|Polymorphic|Monomorphic)[ \t]+)*"
    r"(" + _KEYWORDS + r")[ \t]+([A-Za-z_][\w']*)"
)
_TYPE_KINDS = {
    "Inductive": "inductive",
    "CoInductive": "inductive",
    "Variant": "inductive",
    "with": "inductive",
    "Record": "record",
    "Structure": "record",
    "Class": "record",
}


def declarations(text: str) -> list[dict[str, Any]]:
    """Every named declaration of a Rocq source, in order: keyword, name, 1-based line, offset."""
    stripped = strip_comments(text)
    return [
        {
            "keyword": m.group(1),
            "name": m.group(2),
            "line": stripped.count("\n", 0, m.start(1)) + 1,
            "start": m.start(1),
        }
        for m in _DECLARATION.finditer(stripped)
    ]


def _sentence(stripped: str, start: int) -> str:
    """The text from `start` to the period that ends the vernacular sentence."""
    i, n = start, len(stripped)
    while i < n:
        ch = stripped[i]
        if ch == '"':
            i = stripped.find('"', i + 1)
            if i < 0:
                break
        elif ch == "." and (i + 1 == n or stripped[i + 1] in " \t\r\n"):
            return stripped[start:i]
        i += 1
    return stripped[start:]


def _top_level(body: str, token: str) -> list[int]:
    """Offsets of `token` in `body` outside parentheses, brackets, braces and `match ... end`."""
    found, depth, i = [], 0, 0
    word = token.isalpha()
    while i < len(body):
        ch = body[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif re.match(r"match\b", body[i:]) and (i == 0 or not (body[i - 1].isalnum() or body[i - 1] == "_")):
            depth += 1
            i += 4
        elif re.match(r"end\b", body[i:]) and (i == 0 or not (body[i - 1].isalnum() or body[i - 1] == "_")) and depth:
            depth -= 1
            i += 2
        elif depth == 0 and body.startswith(token, i):
            before = i == 0 or not (body[i - 1].isalnum() or body[i - 1] == "_")
            after = i + len(token) >= len(body) or not (body[i + len(token)].isalnum() or body[i + len(token)] == "_")
            if not word or (before and after):
                found.append(i)
                i += len(token) - 1
        i += 1
    return found


def _inductive_count(sentence: str) -> int:
    """Constructors of the first type of an `Inductive` sentence that starts at its name."""
    assign = _top_level(sentence, ":=")
    if not assign:
        return 0
    body = sentence[assign[0] + 2 :]
    others = _top_level(body, "with")
    if others:
        body = body[: others[0]]
    if not body.strip():
        return 0
    bars = len(_top_level(body, "|"))
    return bars if body.lstrip().startswith("|") else bars + 1


def _record_count(sentence: str) -> int:
    """Fields of a `Record` sentence: the items between the braces that follow `:=`."""
    assign = _top_level(sentence, ":=")
    if not assign:
        return 0
    body = sentence[assign[0] + 2 :]
    opening = body.find("{")
    closing = body.rfind("}")
    if opening < 0 or closing < opening:
        return 0
    inside = body[opening + 1 : closing]
    cuts = [-1, *_top_level(inside, ";"), len(inside)]
    return sum(1 for a, b in zip(cuts, cuts[1:], strict=False) if inside[a + 1 : b].strip())


def describe(text: str, name: str) -> dict[str, Any] | None:
    """Kind, line and count of the type or definition called `name`, or None when it is not declared.

    When the name is declared more than once (a module and a section of one file), the first type
    declaration wins over a definition, and the first of several.
    """
    stripped = strip_comments(text)
    found = [d for d in declarations(text) if d["name"] == name]
    if not found:
        return None
    found.sort(key=lambda d: (d["keyword"] not in _TYPE_KINDS, d["start"]))
    chosen = found[0]
    kind = _TYPE_KINDS.get(chosen["keyword"], "definition")
    after_name = stripped.index(name, chosen["start"]) + len(name)
    sentence = _sentence(stripped, after_name)
    out: dict[str, Any] = {"kind": kind, "line": chosen["line"]}
    if kind == "inductive":
        out["count"] = _inductive_count(sentence)
    elif kind == "record":
        out["count"] = _record_count(sentence)
    return out


_NUMBER = re.compile(r"(?<![\w.])\d[\d,]*(?:\.\d+)?%?(?![\w])")


def _standalone_number(text: str) -> str | None:
    """A number that stands alone in a sentence (digits inside a name such as `binary64` do not count)."""
    found = _NUMBER.search(text)
    return found.group(0) if found else None


def build(root: Path, stage_dirs: list[str]) -> dict[str, Any]:
    """The scope facts of every stage, or SystemExit with every problem found."""
    registry = tomllib.loads(read_text(root / REGISTRY))
    entries = {entry["dir"]: entry for entry in registry.get("stage", [])}
    problems: list[str] = []
    for extra in sorted(set(entries) - set(stage_dirs)):
        problems.append(f"{REGISTRY}: `{extra}` is not a registered stage")
    out: dict[str, Any] = {}
    sources: dict[str, str] = {}

    def source(stage: str, rel: str) -> str | None:
        path = posixpath.normpath(f"{stage}/{rel}")
        if path.startswith(".."):
            return None
        if path not in sources:
            full = root / path
            sources[path] = read_text(full) if full.is_file() else ""
        return sources[path] or None

    for stage in stage_dirs:
        entry = entries.get(stage)
        if entry is None:
            problems.append(f"{REGISTRY}: no entry for `{stage}`")
            continue
        model = " ".join(entry.get("model", "").split())
        if not model:
            problems.append(f"{REGISTRY}: `{stage}` has no model sentence")
        types = []
        for item in entry.get("type", []):
            text = source(stage, item["file"])
            found = describe(text, item["name"]) if text else None
            if found is None:
                problems.append(f"{REGISTRY}: `{stage}`: no declaration `{item['name']}` in {item['file']}")
                continue
            if found["kind"] != "definition" and not found.get("count"):
                problems.append(f"{REGISTRY}: `{stage}`: cannot count `{item['name']}` in {item['file']}")
                continue
            types.append({"name": item["name"], "file": item["file"], **found})
        if not types:
            problems.append(f"{REGISTRY}: `{stage}` names no central type")
        bounds = []
        for item in entry.get("bound", []):
            sentence = " ".join(item["text"].split())
            text = source(stage, item["file"])
            if text is None:
                problems.append(f"{REGISTRY}: `{stage}`: no file {item['file']}")
                continue
            if "at" not in item:
                bounds.append({"text": sentence, "file": item["file"]})
                continue
            where = [d for d in declarations(text) if d["name"] == item["at"]]
            if not where:
                problems.append(f"{REGISTRY}: `{stage}`: no declaration `{item['at']}` in {item['file']}")
                continue
            bounds.append({"text": sentence, "file": item["file"], "at": item["at"], "line": where[0]["line"]})
        for sentence in [model, *(b["text"] for b in bounds)]:
            number = _standalone_number(sentence)
            if number:
                problems.append(f"{REGISTRY}: `{stage}`: a sentence carries the figure {number!r}: {sentence[:70]!r}")
        out[stage] = {"model": model, "types": types, "bounds": bounds}
    if problems:
        raise SystemExit("scope registry:\n  " + "\n  ".join(problems))
    return out
