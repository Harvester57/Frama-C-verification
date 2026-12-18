"""Find hand-typed figures and flagged wording in Markdown, outside the generated blocks.

A figure is a number that stands for a count, a rate or a size, alone, as a ratio ("12/12") or in a
compound such as "211-defect". Numbers that only name something are skipped: list and heading numbering,
cross-references ("Section 2", "Stage 33"), tool versions ("CompCert `3.18`"), bit widths
("32-bit"), parts of identifiers, dates and ranges ("x86_64", "2026-12-11", "#35-#179"), and
inline code that is an expression or an assignment.

The scan reads text, not meaning. It lists what a reader should not take as recomputed; it does not
decide whether a listed figure is true.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from ledgerlib import read_text, tracked_files

_GENERATED = re.compile(r"<!-- BEGIN GENERATED: (\S+) .*?<!-- END GENERATED: [^>]*-->", re.S)
# Blocks that copy a hand-written record cell for cell (the hook tables of `ledger/hooks.json`). Nothing in
# them is computed, so their figures and wording stay in the count of what is typed by hand.
RECORDED_BLOCK = re.compile(r"hooks-\d+")
_MARKER = re.compile(r"<!-- (?:BEGIN|END) GENERATED: [^>]*-->")
_FENCE = re.compile(r"(?ms)^[ \t]*```.*?^[ \t]*```[ \t]*$")
_LINK_TARGET = re.compile(r"\]\([^)]*\)")
_NUMBERING = re.compile(r"(?m)^[ \t]*(?:#+[ \t]+)?\d+\.(?=[ \t])")
_REFERENCE = re.compile(
    r"\b(?:Sections?|Stages?|Phases?|Items?|Steps?|Parts?|Tracks?|Gates?|Tiers?)[ \t]+\d+(?:(?:[ \t]*(?:,|and|to|-)[ \t]*)\d+)*"
)
_TOOLS = "Rocq|OCaml|CompCert|Flocq|Zarith|GCC|Clang|Python|Frama-C|Why3|Debian|Docker|Alt-Ergo|CVC5|Z3"
_VERSION = re.compile(r"\b(?:" + _TOOLS + r")[ \t]+`?(?:>=)?[ \t]*\d[\w.~]*`?")
_CODE_EXPRESSION = re.compile(r"`[^`\n]*[=<>][^`\n]*`")
_WIDTH = re.compile(r"(?<![\w.])\d+-(?:bit|byte)s?\b")
_NUMBER = re.compile(r"(?<![\w.\-/#~:])(?:\d[\d,]*/\d[\d,]*|\d[\d,]*(?:\.\d+)?(?:%|k\b)?)(?![\w/]|-\d|\.\d|:\d)")

# Wording that AGENTS.md Section 7 reserves for what the ledger computes, plus the bare "100%".
_FLAGGED = re.compile(r"(?i)\bwired live\b|\bconfirmed\b|\beliminat\w*|\b100[ \t]?%")


def _blank(match: re.Match[str]) -> str:
    """Erase a span but keep its newlines, so line numbers stay those of the file."""
    return re.sub(r"[^\n]", " ", match.group(0))


def _blank_generated(match: re.Match[str]) -> str:
    if RECORDED_BLOCK.fullmatch(match.group(1)):
        return _MARKER.sub(_blank, match.group(0))  # keep the table, erase its two marker lines
    return _blank(match)


def hand_written(text: str) -> str:
    """The text with computed blocks, fenced code and link targets erased."""
    text = _GENERATED.sub(_blank_generated, text)
    for pattern in (_FENCE, _LINK_TARGET):
        text = pattern.sub(_blank, text)
    return text


def _context(line: str, start: int, end: int) -> str:
    return line[max(0, start - 40) : end + 30].strip()


def scan(text: str) -> dict[str, list[dict[str, Any]]]:
    """Figures and flagged wording of one document, each with its line and some context."""
    prose = hand_written(text)
    naming_only = prose
    for pattern in (_NUMBERING, _REFERENCE, _VERSION, _CODE_EXPRESSION, _WIDTH):
        naming_only = pattern.sub(_blank, naming_only)
    original = prose.split("\n")
    figures = [
        {"line": i, "text": m.group(0).rstrip(","), "context": _context(original[i - 1], m.start(), m.end())}
        for i, line in enumerate(naming_only.split("\n"), 1)
        for m in _NUMBER.finditer(line)
    ]
    flagged = [
        {"line": i, "text": m.group(0).lower(), "context": _context(line, m.start(), m.end())}
        for i, line in enumerate(original, 1)
        for m in _FLAGGED.finditer(line)
    ]
    return {"figures": figures, "flagged_wording": flagged}


# Hand-written Markdown of the repository: (pattern, how it is recorded, what a reader should know).
#   "none"    the document must carry no figure and no flagged wording outside its generated blocks (a test enforces it)
#   "listed"  every figure and flagged wording is listed with its line
#   "prose"   as "listed" for the prose; the lines of Markdown tables are only counted
#   "counted" only totals are recorded: the entries are too many to list and belong to a later phase
SURFACES: tuple[tuple[str, str, str], ...] = (
    ("README.md", "none", "figures appear only inside the generated blocks"),
    ("docs/TCB_AND_BRIDGES.md", "none", "figures appear only inside the generated blocks"),
    ("docs/DOCKER_REPRODUCTION.md", "listed", "commands and their expected output; not replayed by the ledger"),
    ("docs/TEST_ORACLE_ATTRIBUTION.md", "none", "figures appear only inside the generated blocks"),
    (
        "docs/DEFECT_CATALOG.md",
        "none",
        "the whole document is generated; its hand-written rows come from ledger/catalog_rows.md",
    ),
    (
        "ledger/catalog_rows.md",
        "prose",
        "the hand-written rows and notes of the defect catalog, copied into docs/DEFECT_CATALOG.md; each table row is "
        "one defect report, written by hand, and its class is the project's own label",
    ),
    (
        "docs/PLAN_*.md",
        "counted",
        "plans written when each stage was built; their statuses and figures are historical and are not recomputed",
    ),
    (
        "*-verified/**/*.md",
        "counted",
        "stage READMEs, audit documents and comparisons, written when each stage was built; outside the generated "
        "scope box at the top of each stage README, their figures and statuses are not recomputed",
    ),
    (
        "dropin-integration/**/*.md",
        "counted",
        "drop-in layer READMEs, audits and notes, written when each layer was built; what the fork does with an "
        "operation is computed elsewhere (the classes of docs/TCB_AND_BRIDGES.md), and which issue a patch fixes is "
        "not computed before Phase 3",
    ),
    (
        "cil-clight-bridge/**/*.md",
        "counted",
        "the root README relays named fields of this directory's committed report; its own documents are not recomputed",
    ),
    (
        "wp-why3-proofcheck/**/*.md",
        "counted",
        "the root README relays named fields of this directory's committed reports; its own documents are not recomputed",
    ),
    (
        "realworld-benchmark/**/*.md",
        "counted",
        "the root README relays named fields of one committed report; the triage of property flips in these documents "
        "is written by hand",
    ),
    (
        "*-case-study/**/*.md",
        "counted",
        "the root README relays named fields of a case study's committed reports once they are registered; the case "
        "study's own documents are not recomputed",
    ),
)

# Markdown that is not a claims surface, with the reason.
EXCLUDED: tuple[tuple[str, str], ...] = (
    ("AGENTS.md", "workspace rules; its numbers are versions, limits and dates"),
    ("REVIEW.md", "PR review instructions for human and agent reviewers; makes no claim about the project"),
    (".agents/**/*.md", "instructions for agent sessions; they make no claim about the project"),
    ("docs/ALIGNMENT_PLAN.md", "the plan of this alignment work; its figures are dated findings of the assessment"),
    ("tools/**/*.md", "developer tooling documentation; not a verification claims surface"),
)


def _totals(results: list[dict[str, list[dict[str, Any]]]]) -> dict[str, Any]:
    flagged: dict[str, int] = {}
    for result in results:
        for item in result["flagged_wording"]:
            flagged[item["text"]] = flagged.get(item["text"], 0) + 1
    return {
        "figures": sum(len(result["figures"]) for result in results),
        "flagged_wording": dict(sorted(flagged.items())),
    }


def scan_surfaces(root: Path, texts: dict[str, str] | None = None) -> dict[str, Any]:
    """The inventory of hand-written claims for every tracked Markdown file.

    `texts` replaces the content on disk for the paths it names (a document about to be rendered).
    """
    texts = texts or {}
    out: dict[str, Any] = {}
    covered: set[str] = set()
    for pattern, mode, note in SURFACES:
        files = tracked_files(root, f":(glob){pattern}")
        covered.update(files)
        found = {f: scan(texts[f] if f in texts else read_text(root / f)) for f in files}
        entry: dict[str, Any] = {"recorded": mode, "note": note}
        if mode == "counted":
            entry.update(files=len(files), **_totals(list(found.values())))
        else:
            ((path, only),) = found.items()
            if mode == "prose":
                lines = (texts[path] if path in texts else read_text(root / path)).split("\n")
                in_table = {i for i, line in enumerate(lines, 1) if line.lstrip().startswith("|")}
                rows = {kind: [item for item in items if item["line"] in in_table] for kind, items in only.items()}
                only = {kind: [item for item in items if item["line"] not in in_table] for kind, items in only.items()}
                entry["table_rows"] = _totals([rows])
            entry.update(only)
        out[pattern] = entry
    excluded = {f for pattern, _ in EXCLUDED for f in tracked_files(root, f":(glob){pattern}")}
    unlisted = [f for f in tracked_files(root, "*.md") if f not in covered | excluded]
    if unlisted:
        raise SystemExit(f"claims inventory: no rule for {', '.join(unlisted)} (add it to SURFACES or EXCLUDED)")
    return out
