"""Extraction directives: what each `Extract ...` command substitutes for a Rocq definition.

`Extract Constant`, `Extract Inlined Constant` and `Extract Inductive` replace a Rocq definition
by OCaml text that Rocq does not check. That text is trusted. This module parses the directives of
every extraction file, gives each realization a verdict, and finds which realizations that do not
compute their Rocq function reach the extracted OCaml.

A verdict comes from one of two places:

- `ledger/extraction_probe.json`: integer realizations run against Rocq on a grid of inputs
  (`tools/ledger/realization_probe.py`, needs Docker). `checked` or `differs`.
- `ledger/extraction_allowlist.toml`: everything the probe cannot run, reviewed by hand.
  `trusted`, `mapping` or `placeholder`.

A directive with neither is `unreviewed`, and the gate fails.
"""

from __future__ import annotations

import hashlib
import json
import re
import tomllib
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any

from ledgerlib import read_text, strip_comments, tracked_files

ALLOWLIST = "ledger/extraction_allowlist.toml"
PROBE = "ledger/extraction_probe.json"
ACCEPTED = ("checked", "trusted", "mapping")

# --------------------------------------------------------------------------- directives

_START = re.compile(r"(?m)^[ \t]*Extract[ \t\n]+(Inlined[ \t\n]+Constant|Constant|Inductive)\b")
_STRING = re.compile(r'"((?:[^"]|"")*)"')
_NAME = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
_TOKEN = re.compile(r'"((?:[^"]|"")*)"|([A-Za-z_][\w\']*(?:\.[A-Za-z_][\w\']*)*)')
_LOOSE = re.compile(r"\bExtract\s+(?:(?:Inlined|Foreign)\s+)?(?:Constant|Inductive)\b")
_REQUIRE = re.compile(r"(?m)^[ \t]*(?:From[ \t]+[\w.]+[ \t]+)?Require\b")
_LIBRARY = re.compile(r"Extr[A-Z]\w*")
_IMPLICIT = re.compile(r"\bExtraction\s+Implicit\b")
_TARGET = re.compile(r'(?m)^[ \t]*(?:Recursive\s+|Separate\s+)?Extraction\s+"([^"]+)"')


def _sentence_end(src: str, start: int) -> int:
    """Index just after the `.` that ends the sentence starting at `start`, skipping string literals."""
    i = start
    while i < len(src):
        if src[i] == '"':
            closing = _STRING.match(src, i)
            if not closing:
                raise ValueError("unterminated string in an extraction directive")
            i = closing.end()
        elif src[i] == "." and (i + 1 == len(src) or src[i + 1] in " \t\n"):
            return i + 1
        else:
            i += 1
    raise ValueError("unterminated extraction directive")


def parse_directives(src: str) -> list[dict[str, Any]]:
    """The extraction directives of one Rocq file, in order.

    Each is {kind, name, strings}: `strings` are the OCaml texts of the directive, quoted or written
    as a bare identifier. For a constant there is one. For an inductive they are the type, then the
    constructors, then the match function when one is given.
    """
    src = strip_comments(src)
    out = []
    for m in _START.finditer(src):
        sentence = src[m.end() : _sentence_end(src, m.end())]
        arrow = sentence.index("=>")
        name = _NAME.search(sentence[:arrow])
        if not name:
            raise ValueError(f"extraction directive without a name: {sentence[:60]!r}")
        strings = [
            t.group(1).replace('""', '"') if t.group(1) is not None else t.group(2)
            for t in _TOKEN.finditer(sentence[arrow + 2 :])
        ]
        if not strings:
            raise ValueError(f"extraction directive without a realization: {name.group(0)}")
        out.append({"kind": re.sub(r"\s+", " ", m.group(1)), "name": name.group(0), "strings": strings})
    return out


def directive_starts(src: str) -> int:
    """How many extraction directives a Rocq file holds; `parse_directives` must return as many.

    Counted with a looser pattern than the parser's (anywhere on a line, `Foreign` included) on text
    whose string literals are emptied, so that the comparison is not the parser checking itself."""
    return len(_LOOSE.findall(_STRING.sub('""', strip_comments(src))))


def required_libraries(src: str) -> list[str]:
    """Extraction libraries a Rocq file requires (`ExtrOcamlBasic`, ...). Each brings directives of
    its own, which this module does not parse."""
    src = strip_comments(src)
    names: set[str] = set()
    for m in _REQUIRE.finditer(src):
        sentence = src[m.start() : _sentence_end(src, m.end())]
        names.update(last for name in _NAME.findall(sentence) if _LIBRARY.fullmatch(last := name.rsplit(".", 1)[-1]))
    return sorted(names)


def extraction_files(root: Path) -> list[str]:
    """Tracked Rocq files that hold at least one extraction directive.

    Every tracked `.v` file is read, and the looser pattern of `directive_starts` decides, so a
    directive in a form or a place the parser does not expect still brings its file in, where the
    count check of `collect` stops the build."""
    return [
        f for f in tracked_files(root, "*.v") if "Extract" in (src := read_text(root / f)) and directive_starts(src)
    ]


def targets_of(root: Path, rel: str) -> list[str]:
    """The tracked OCaml files an extraction file writes: its targets, in its folder or below."""
    folder = rel.rsplit("/", 1)[0]
    found: set[str] = set()
    for name in sorted(set(_TARGET.findall(strip_comments(read_text(root / rel))))):
        files = tracked_files(root, f":(glob){folder}/**/{name}")
        if not files:
            # A target that is not found would take its realizations out of the review without a trace.
            raise SystemExit(f"{rel}: its extraction target {name} is not a tracked file in {folder}")
        found.update(files)
    return sorted(found)


def short_name(name: str) -> str:
    """`Corelib.BinNums.IntDef.Z.add` and `Z.add` name the same function: keep the last two parts."""
    return ".".join(name.split(".")[-2:])


def shim_hash(root: Path, extract_file: str) -> str | None:
    """Content hash of the `zarith_shim.ml` that sits next to an extraction file."""
    shim = root / extract_file.rsplit("/", 1)[0] / "zarith_shim.ml"
    if not shim.is_file():
        return None
    return hashlib.sha256(read_text(shim).encode("utf-8")).hexdigest()[:16]


SHIM_MODULES = {"Zarith_shim": "zarith_shim.ml", "Float_shim": "float_shim.ml"}
_SHIM_REF = re.compile(r"\b(Zarith_shim|Float_shim)\.([A-Za-z_][\w']*)")
_SHIM_DEF = re.compile(r"(?m)^(?:let|and|external|type)\s+(?:rec\s+)?([A-Za-z_][\w']*)")
_SHIM_TYPE = re.compile(r"(?m)^type\b[^\n]*")
_CONSTRUCTOR = re.compile(r"\b[A-Z][A-Za-z0-9_]*\b")


def shim_definitions(src: str) -> set[str]:
    """Names a shim file defines at top level: values, externals, types and their constructors."""
    names = set(_SHIM_DEF.findall(src))
    for line in _SHIM_TYPE.findall(src):
        names.update(_CONSTRUCTOR.findall(line.split("=", 1)[-1]))
    return names


# --------------------------------------------------------------------------- positions in OCaml text

_KEYWORDS = frozenset(
    "fun function let in if then else match with when begin end and rec of do done type module struct sig "
    "open include val mutable lazy assert".split()
)
_OPEN, _CLOSE = "([{", ")]}"
_ITEM = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*|\d[\w.]*")
_SPACE = re.compile(r"\s+")
_CHAR_LITERAL = re.compile(r"'(?:[^\\'\n]|\\(?:[\\'\"ntbr ]|\d{3}|x[0-9a-fA-F]{2}|o[0-3][0-7]{2}))'")


def blank_ocaml(src: str) -> str:
    """OCaml text with comments and string literals replaced by spaces; offsets and lines are kept."""
    out = list(src)
    i, n, depth = 0, len(src), 0
    while i < n:
        if src.startswith("(*", i):
            depth += 1
            out[i] = out[i + 1] = " "
            i += 2
        elif depth and src.startswith("*)", i):
            depth -= 1
            out[i] = out[i + 1] = " "
            i += 2
        elif depth:
            if src[i] != "\n":
                out[i] = " "
            i += 1
        elif src[i] == "'" and (literal := _CHAR_LITERAL.match(src, i)):
            i = literal.end()  # '"' is a character, not the start of a string
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            for k in range(i + 1, min(j, n)):
                if out[k] != "\n":
                    out[k] = " "
            i = j + 1
        else:
            i += 1
    return "".join(out)


def _group_start(s: str, k: int) -> int:
    """Index just after the bracket that encloses position k (0 when there is none)."""
    depth = 0
    for i in range(k - 1, -1, -1):
        c = s[i]
        if c in _CLOSE:
            depth += 1
        elif c in _OPEN:
            if depth == 0:
                return i + 1
            depth -= 1
    return 0


def _skip_group(s: str, i: int) -> int:
    depth = 0
    while i < len(s):
        if s[i] in _OPEN:
            depth += 1
        elif s[i] in _CLOSE:
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return len(s)


def _head_before(s: str, start: int, k: int) -> str | None:
    """The first item of the application that position k continues, or None when k starts one."""
    head: str | None = None
    i = start
    while i < k:
        c = s[i]
        if c.isspace():
            i += 1
        elif c in _OPEN:
            j = _skip_group(s, i)
            if head is None:
                head = _SPACE.sub(" ", s[i : min(j, i + 600)])
            i = j
        else:
            m = _ITEM.match(s, i)
            if m and m.group(0) not in _KEYWORDS:
                if head is None:
                    head = m.group(0)
                i = m.end()
            else:
                head = None  # a keyword, an operator or punctuation: a new expression starts
                i = m.end() if m else i + 1
    return head


def _argument_follows(s: str, j: int) -> bool:
    while j < len(s) and s[j].isspace():
        j += 1
    if j >= len(s) or s[j] in _CLOSE or s[j] in ",;|=<>+-*/&@^:":
        return False
    m = _ITEM.match(s, j)
    return not (m and m.group(0) in _KEYWORDS)


def occurrences(ocaml: str, text: str, eliminators: frozenset[str] = frozenset()) -> Counter[str]:
    """How a realization text occurs in (blanked) OCaml: `applied` to an argument, as a `value`
    (alone, or passed to a function), or as an `arm` (an argument of a match function, which is how
    extraction prints the branches of a `match` and is never a reference to the realized constant)."""
    counts: Counter[str] = Counter()
    wordy_start = text[0].isalnum() or text[0] == "_"
    wordy_end = text[-1].isalnum() or text[-1] in "_'"
    start = 0
    while True:
        k = ocaml.find(text, start)
        if k < 0:
            return counts
        start = k + 1
        end = k + len(text)
        if wordy_start and k and (ocaml[k - 1].isalnum() or ocaml[k - 1] in "_.'"):
            continue
        if wordy_end and end < len(ocaml) and (ocaml[end].isalnum() or ocaml[end] in "_'."):
            continue
        head = _head_before(ocaml, _group_start(ocaml, k), k)
        if head is not None:
            counts["arm" if head in eliminators else "value"] += 1
        elif _argument_follows(ocaml, end):
            counts["applied"] += 1
        else:
            counts["value"] += 1


# --------------------------------------------------------------------------- review


def load_allowlist(root: Path) -> dict[str, Any]:
    return tomllib.loads(read_text(root / ALLOWLIST))


def load_probe(root: Path) -> dict[str, Any]:
    probe: dict[str, Any] = json.loads(read_text(root / PROBE))
    return probe


def collect(root: Path) -> list[dict[str, Any]]:
    """One unit per extraction file: its directives, its extracted OCaml and its integer shim."""
    units = []
    files = extraction_files(root)
    # A library required from a file without directives reaches the extraction through an import, where
    # the review of the extraction files would not see it.
    stray = [
        f"{f} requires {', '.join(names)}"
        for f in tracked_files(root, "*.v")
        if f not in files and "Extr" in (text := read_text(root / f)) and (names := required_libraries(text))
    ]
    if stray:
        raise SystemExit("extraction library required outside an extraction file: " + "; ".join(stray))
    for rel in files:
        src = read_text(root / rel)
        directives = parse_directives(src)
        if len(directives) != directive_starts(src):
            raise SystemExit(f"{rel}: parsed {len(directives)} of {directive_starts(src)} extraction directives")
        ocaml = "\n".join(read_text(root / t) for t in targets_of(root, rel) if t.endswith(".ml"))
        if not ocaml.strip():
            # Without the extracted OCaml every realization of the file would be reported as unused.
            raise SystemExit(f"{rel}: no tracked OCaml file found for its Extraction targets")
        folder = rel.rsplit("/", 1)[0]
        shims = {
            module: shim_definitions(read_text(root / folder / file)) if (root / folder / file).is_file() else None
            for module, file in SHIM_MODULES.items()
        }
        units.append(
            {
                "file": rel,
                "stage": rel.split("/")[0],
                "directives": directives,
                "ocaml": ocaml,
                "shim": shim_hash(root, rel),
                "shim_definitions": shims,
                "libraries": required_libraries(src),
                "implicit": len(_IMPLICIT.findall(strip_comments(src))),
            }
        )
    return units


def _allow_index(
    allowlist: dict[str, Any],
) -> tuple[dict[tuple[str, str], dict[str, Any]], dict[tuple[str, tuple[str, ...]], dict[str, Any]]]:
    constants: dict[tuple[str, str], dict[str, Any]] = {}
    for group in allowlist.get("constants", []):
        for name, text in group["pairs"]:
            if (name, text) in constants:
                raise SystemExit(f"{ALLOWLIST}: {name} => {text[:50]} is listed twice")
            constants[(name, text)] = group
    inductives: dict[tuple[str, tuple[str, ...]], dict[str, Any]] = {}
    for entry in allowlist.get("inductives", []):
        key = (entry["rocq"], tuple(entry["ocaml"]))
        if key in inductives:
            raise SystemExit(f"{ALLOWLIST}: inductive {entry['rocq']} is listed twice with the same texts")
        inductives[key] = entry
    return constants, inductives


def review(
    units: list[dict[str, Any]],
    allowlist: dict[str, Any],
    probe: dict[str, Any],
    read: Callable[[str], str | None] = lambda path: None,
) -> dict[str, Any]:
    """Verdict of every realization, and where a realization that is not accepted reaches the OCaml.

    `read` returns the text of a tracked file, or None: it checks the evidence quoted by a finding."""
    constants, inductives = _allow_index(allowlist)
    probed = {(c["rocq"], c["ocaml"], c["shim"]): c for c in probe["cases"]}
    probeable = set(probe["signatures"])
    generic = set(allowlist.get("generic_lambdas", []))
    used_allow: set[Any] = set()
    entries: dict[tuple[str, str, str], dict[str, Any]] = {}  # (rocq, part, ocaml text)
    unreviewed: list[dict[str, str]] = []
    probe_gaps: list[dict[str, str]] = []
    missing_shim: set[str] = set()
    total = 0
    # Libraries of the Rocq distribution that carry directives of their own: accepted by name only.
    reviewed_libraries = {entry["name"]: entry for entry in allowlist.get("libraries", [])}
    requiring: dict[str, list[str]] = {}
    for unit in units:
        for name in unit.get("libraries", []):
            requiring.setdefault(name, []).append(unit["file"])
        if unit.get("implicit"):
            unreviewed.append({"file": unit["file"], "rocq": "Extraction Implicit", "ocaml": "erases arguments"})

    def entry(rocq: str, part: str, text: str, verdict: str, basis: str, detail: str) -> dict[str, Any]:
        e = entries.setdefault(
            (rocq, part, text),
            {
                "rocq": rocq,
                "ocaml": text,
                "verdict": verdict,
                "basis": basis,
                "detail": detail,
                "names": set(),
                "stages": set(),
                "use": {},
            },
        )
        if part:
            e["part"] = part
        if verdict == "differs" and e["verdict"] == "checked":
            e.update(verdict=verdict, detail=detail)
        return e

    for unit in units:
        stage = unit["stage"]
        mine: list[tuple[dict[str, Any], str]] = []  # (entry, text) declared by this unit
        eliminators: set[str] = set()
        for d in unit["directives"]:
            total += 1
            for module, ident in _SHIM_REF.findall(" ".join(d["strings"])):
                known = unit.get("shim_definitions", {}).get(module)
                if known is not None and ident not in known:
                    missing_shim.add(
                        f"{unit['file']}: {d['name']} names {module}.{ident}, which {SHIM_MODULES[module]} does not define"
                    )
            if d["kind"] == "Inductive":
                base = d["name"].rsplit(".", 1)[-1]
                allowed = inductives.get((base, tuple(d["strings"])))
                if allowed is None:
                    unreviewed.append(
                        {"file": unit["file"], "rocq": d["name"], "ocaml": " | ".join(d["strings"])[:200]}
                    )
                    continue
                used_allow.add((base, tuple(d["strings"])))
                if len(d["strings"]) == allowed["constructors"] + 2:
                    eliminators.add(_SPACE.sub(" ", d["strings"][-1]))
                holes = set(allowed.get("placeholders", []))
                for i, text in enumerate(d["strings"]):
                    if i == 0 or not text:
                        continue  # the type itself, and constructors realized by nothing
                    part = "match" if i == allowed["constructors"] + 1 else f"constructor {i}"
                    verdict = "placeholder" if i in holes else "mapping"
                    e = entry(base, part, text, verdict, "allowlist", allowed["why"])
                    e["names"].add(d["name"])
                    e["stages"].add(stage)
                    mine.append((e, text))
                continue
            text = d["strings"][0]
            short = short_name(d["name"])
            if short in probeable:
                case = probed.get((d["name"], text, unit["shim"] or ""))
                if case is None:
                    probe_gaps.append({"file": unit["file"], "rocq": d["name"], "ocaml": text[:200]})
                    continue
                if case["differences"]:
                    ex = case["examples"][0]
                    detail = (
                        f"{case['differences']} of {case['points']} grid points differ; at ({', '.join(ex['arguments'])}) "
                        f"Rocq gives {ex['rocq']} and the realization gives {ex['ocaml']}"
                    )
                    e = entry(short, "", text, "differs", "probe", detail)
                else:
                    e = entry(short, "", text, "checked", "probe", f"no difference on {case['points']} grid points")
            else:
                allowed = constants.get((short, text))
                if allowed is None:
                    unreviewed.append({"file": unit["file"], "rocq": d["name"], "ocaml": text[:200]})
                    continue
                used_allow.add((short, text))
                e = entry(short, "", text, allowed["verdict"], "allowlist", allowed["why"])
            e["names"].add(d["name"])
            e["stages"].add(stage)
            mine.append((e, text))
        accepted_texts = {text for e, text in mine if e["verdict"] in ACCEPTED}
        all_texts = {text for _, text in mine}
        blanked: str | None = None
        for e, text in mine:
            if e["verdict"] in ACCEPTED or stage in e["use"]:
                continue
            if text not in unit["ocaml"]:
                e["use"][stage] = {"how": "absent"}
                continue
            if blanked is None:
                blanked = blank_ocaml(unit["ocaml"])
            visible = blanked
            for longer in all_texts:
                if text in longer and longer != text:  # an occurrence inside another realization is not a use
                    visible = visible.replace(longer, " " * len(longer))
            seen = occurrences(visible, text, frozenset(eliminators))
            if not (seen["applied"] or seen["value"]):
                how = "absent"
            elif text in accepted_texts:
                how = "shared"  # the same text also realizes a function it does compute
            elif seen["applied"]:
                how = "applied"
            else:
                how = "generic" if text in generic else "value"
            e["use"][stage] = {"how": how, "applied": seen["applied"], "value": seen["value"]}

    findings = allowlist.get("findings", [])
    listed = {(f["stage"], f["rocq"], f["ocaml"]) for f in findings}
    unlisted: list[dict[str, str]] = []
    live: dict[tuple[str, str, str], dict[str, Any]] = {}
    for e in entries.values():
        for stage, use in e["use"].items():
            key = (stage, e["rocq"], e["ocaml"])
            if use["how"] != "absent":
                live[key] = use
            if use["how"] in ("applied", "value") and key not in listed:
                unlisted.append({"stage": stage, "rocq": e["rocq"], "ocaml": e["ocaml"][:200], "how": use["how"]})
    # A text shared with an accepted realization settles nothing, and neither does a text any identity
    # function extracts to when it is only passed as a value. The cases present today are pinned in the
    # allowlist under [[unsettled]], so that a new one does not pass unnoticed.
    pinned = {(stage, u["rocq"], u["ocaml"]) for u in allowlist.get("unsettled", []) for stage in u["stages"]}
    shared = {key for key, use in live.items() if use["how"] in ("shared", "generic")}
    new_shared = sorted(shared - listed - pinned)
    stale_pins = sorted(pinned - (shared - listed))
    # A finding states where a realization that does not compute its Rocq function is used. Where the OCaml
    # text settles it (`applied`), the ledger counts the occurrences. Where the text is shared with an
    # accepted realization, the finding quotes the Rocq source and the extracted expression, and both
    # quotations are checked here, so a finding cannot outlive the code it describes.
    ocaml_of = {unit["stage"]: _SPACE.sub(" ", unit["ocaml"]) for unit in units}
    bad_evidence: list[str] = []
    reported = []
    for f in findings:
        key = (f["stage"], f["rocq"], f["ocaml"])
        use = live.get(key)
        row = dict(f, live=use is not None, how=use["how"] if use else "absent", applied=use["applied"] if use else 0)
        if use is not None and use["how"] != "applied":
            if not f.get("evidence"):
                bad_evidence.append(
                    f"{f['stage']}: {f['rocq']} is not settled by the OCaml text and quotes no evidence"
                )
            for item in f.get("evidence", []):
                source = read(item["source"])
                if source is None or item["contains"] not in source:
                    bad_evidence.append(f"{f['stage']}: {item['source']} does not contain `{item['contains']}`")
                if _SPACE.sub(" ", item["extracted"]) not in ocaml_of.get(f["stage"], ""):
                    bad_evidence.append(f"{f['stage']}: the extracted OCaml does not contain `{item['extracted']}`")
        reported.append(row)
    realizations = []
    for key in sorted(entries):
        e = entries[key]
        e["names"] = sorted(e["names"])
        e["declared_in"] = len(e.pop("stages"))
        if e["verdict"] in ACCEPTED:
            del e["use"]
        else:
            by_how: dict[str, list[str]] = {}
            for stage, use in sorted(e["use"].items()):
                by_how.setdefault(use["how"], []).append(stage)
            e["use"] = dict(sorted(by_how.items()))
        realizations.append(e)
    stale_allow = sorted(
        [f"{n} => {t[:60]}" for (n, t) in constants if (n, t) not in used_allow]
        + [f"inductive {n}: {' | '.join(t)[:60]}" for (n, t) in inductives if (n, t) not in used_allow]
        + [f"library {n}" for n in reviewed_libraries if n not in requiring]
    )
    return {
        "extraction_files": len(units),
        "directives": total,
        "verdicts": dict(sorted(Counter(e["verdict"] for e in realizations).items())),
        "realizations": realizations,
        "findings": reported,
        "libraries": [
            {"name": name, "files": len(files), "why": reviewed_libraries.get(name, {}).get("why", "")}
            for name, files in sorted(requiring.items())
        ],
        "unsettled": [{"stage": stage, "rocq": rocq, "ocaml": text} for stage, rocq, text in sorted(shared - listed)],
        "problems": {
            "unreviewed": unreviewed,
            "library_unreviewed": [
                f"{file} requires {name}"
                for name, files in sorted(requiring.items())
                if name not in reviewed_libraries
                for file in files
            ],
            "probe_missing": probe_gaps,
            "shim_identifier_missing": sorted(missing_shim),
            "use_not_listed": sorted(unlisted, key=lambda u: (u["stage"], u["rocq"], u["ocaml"])),
            "finding_without_use": [
                f"{f['stage']}: {f['rocq']}" for f in findings if (f["stage"], f["rocq"], f["ocaml"]) not in live
            ],
            "finding_evidence_missing": bad_evidence,
            "shared_use_not_listed": [f"{stage}: {rocq} => {text[:80]}" for stage, rocq, text in new_shared],
            "unsettled_without_use": [f"{stage}: {rocq} => {text[:80]}" for stage, rocq, text in stale_pins],
            "allowlist_entry_without_directive": stale_allow,
        },
    }


def problem_lines(report: dict[str, Any]) -> list[str]:
    """One line per reason the gate fails; empty when it passes."""
    p = report["problems"]
    lines = [f"unreviewed realization in {u['file']}: {u['rocq']} => {u['ocaml']}" for u in p["unreviewed"]]
    lines += [
        f"no probe result for {u['rocq']} => {u['ocaml']} with the shim of {u['file']}: "
        "run `python tools/ledger/realization_probe.py`"
        for u in p["probe_missing"]
    ]
    lines += p["shim_identifier_missing"]
    lines += [
        f"{u['stage']}: the extracted OCaml uses ({u['how']}) {u['rocq']} => {u['ocaml']}, which does not compute "
        f"the Rocq function; fix the realization or record it under [[findings]] in {ALLOWLIST}"
        for u in p["use_not_listed"]
    ]
    lines += [
        f"finding with no matching use in the tree, remove it from {ALLOWLIST}: {f}" for f in p["finding_without_use"]
    ]
    lines += [
        f"finding whose quoted evidence is not in the tree ({ALLOWLIST}): {f}" for f in p["finding_evidence_missing"]
    ]
    lines += [
        f"{entry}: an extraction library whose directives nobody reviewed; add it under [[libraries]] in {ALLOWLIST} "
        "only after reading it"
        for entry in p["library_unreviewed"]
    ]
    lines += [
        f"{entry}: this text also realizes a function it does compute, or is a text any identity function extracts to, "
        "so the OCaml does not show which Rocq definition is used; establish it from the Rocq source and record a "
        f"finding, or list the case under [[unsettled]] in {ALLOWLIST}"
        for entry in p["shared_use_not_listed"]
    ]
    lines += [
        f"[[unsettled]] entry with no shared use left, remove it: {entry}" for entry in p["unsettled_without_use"]
    ]
    lines += [f"{ALLOWLIST} entry that matches no directive: {a}" for a in p["allowlist_entry_without_directive"]]
    return lines


def build(root: Path) -> dict[str, Any]:
    """The realization review of the tree, as written to `ledger/extraction_realizations.json`."""
    probe = load_probe(root)

    def read(path: str) -> str | None:
        return read_text(root / path) if path in tracked_files(root, path) else None

    report = review(collect(root), load_allowlist(root), probe, read)
    report["probe"] = {
        "file": PROBE,
        "image": probe["image"],
        "rocq": probe["rocq"],
        "ocaml": probe["ocaml"],
        "cases": len(probe["cases"]),
        "note": probe["note"],
    }
    return report
