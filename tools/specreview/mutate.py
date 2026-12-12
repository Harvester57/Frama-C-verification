"""Mutation testing of specifications: which changes to an operation do a stage's theorems reject?

    python tools/specreview/mutate.py plan <stage>
    python tools/specreview/mutate.py run <stage> --image <Track B image> [--workers N] [--only FILE.v]
                                          [--definition NAME] [--limit N] [--out FILE]
    python tools/specreview/mutate.py --check [--strict]

`plan` lists the mutants of a stage from its tracked .v files. Nothing is run.

`run` needs Docker. It works in containers started with --network=none, without bind mounts, on a
copy of the stage: no file of the repository is written except the report. For every mutant it
records two things.

1. What the mutant does, decided by execution and not by the name of the operator: a generated
   Rocq file defines the mutant under a fresh name next to the unmutated stage and searches a grid
   of well-formed inputs for (a) an input where the mutant's result differs from the original's,
   and how, and (b) an instance that makes an audited statement false once the mutant is put in
   place of the original. The same file rejects ill-typed mutants.
2. Whether the stage's proofs reject it: the mutated file replaces the original in the container,
   the stage is rebuilt under a timeout, and the first failing statement of each file is recorded.

`--check` recomputes, without Docker, what a committed report must agree with: the stage sources,
the mutant list and the tool's own files. A report made from other sources is reported as stale.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime
import hashlib
import io
import json
import re
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import tomllib
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ledger"))
import ledgerlib  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
import scan  # noqa: E402

OUTPUT_DIR = "ledger/specreview/mutation"
CONFIG = "tools/specreview/mutation.toml"
GRID_DIR = "tools/specreview/grids"
GENERIC_GRID = "SpecGrid.v"
WORKSPACE = "/tmp/rocq-dev"
GRID_WORKSPACE = "/tmp/specgrid"
VERDICTS = ("Same", "Representation", "Wider", "Differs", "Drops")
# A survivor with one of these verdicts returns, at a well-formed input, something the original
# does not allow and no theorem rejected it.
UNEXPLAINED = ("Differs", "Drops")
OPERATORS = {
    "top": "the body is replaced by the least precise value of the result type",
    "const": "the body of a predicate is replaced by a constant",
    "arg": "the body is replaced by an argument of the result type",
    "cmp": "one comparison, or one of Z.min and Z.max, is replaced by its neighbour",
    "logic": "one && is replaced by ||, or the reverse",
    "bound": "one `Some e` becomes `Some (Z.succ e)` or `Some (Z.pred e)`, or one integer literal grows by one",
    "guard": "one `if c then a else b` is replaced by one of its branches",
}


# ---------------------------------------------------------------------------------------------
# Reading a .v file
# ---------------------------------------------------------------------------------------------


def blank_comments(src: str) -> str:
    """The source with every comment replaced by spaces: same length, same line breaks."""
    out: list[str] = []
    depth = 0
    for match in ledgerlib._TOKEN.finditer(src):
        token = match.group(0)
        if token == "(*":
            depth += 1
            out.append("  ")
        elif token == "*)" and depth > 0:
            depth -= 1
            out.append("  ")
        elif depth == 0:
            out.append(token)
        else:
            out.append(re.sub(r"[^\n]", " ", token))
    return "".join(out)


TOKEN = re.compile(
    r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*|\d+|<=\?|>=\?|<\?|>\?|=\?|&&|\|\||:=|=>|<->|->|<=|>=|<>|[^\s\w]"
)
_OPEN = {"(", "[", "{", "match"}
_CLOSE = {")", "]", "}", "end"}
_DEFINITION = re.compile(r"(?m)^[ \t]*(?:(?:Local|Global|#\[[^\]]*\])\s+)*(Definition|Fixpoint)\s+([A-Za-z_][\w']*)")
_CONTEXT = re.compile(
    r"(?m)^[ \t]*(?:(?:Local|Global|#\[[^\]]*\])\s+)*(?:From\s|Require\s|Import\s|Export\s|Open\s+Scope\s|Close\s+Scope\s|Set\s|Unset\s)[^.]*(?:\.[^\s.][^.]*)*\.(?=\s|$)"
)


def tokens(text: str, offset: int = 0) -> list[tuple[str, int, int]]:
    return [(m.group(0), offset + m.start(), offset + m.end()) for m in TOKEN.finditer(text)]


def top_level(text: str, wanted: str) -> int:
    """Offset of the first `wanted` token outside every bracket, or -1."""
    depth = 0
    for token, start, _ in tokens(text):
        if token in _OPEN:
            depth += 1
        elif token in _CLOSE:
            depth -= 1
        elif token == wanted and depth == 0:
            return start
    return -1


@dataclass(frozen=True)
class Definition:
    name: str
    kind: str
    file: str
    start: int
    name_end: int
    assign: int
    end: int  # offset of the final full stop
    header: str
    binders: tuple[tuple[str, str], ...]
    result: str | None

    @property
    def body(self) -> tuple[int, int]:
        return self.assign + 2, self.end


def squeeze(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def parse_binders(header: str) -> tuple[tuple[tuple[str, str], ...], str | None]:
    """((name, type), ...) of the explicit binders, and the declared result type."""
    colon = -1
    depth = 0
    for token, start, _ in tokens(header):
        if token in _OPEN:
            depth += 1
        elif token in _CLOSE:
            depth -= 1
        elif token == ":" and depth == 0:
            colon = start
    binder_text = header if colon < 0 else header[:colon]
    result = None if colon < 0 else squeeze(header[colon + 1 :])
    binders: list[tuple[str, str]] = []
    for group in re.finditer(r"\(([^():]+):([^()]*(?:\([^()]*\)[^()]*)*)\)", binder_text):
        for name in group.group(1).split():
            binders.append((name, squeeze(group.group(2))))
    return tuple(binders), result


def definitions_of(blank: str, file: str) -> list[Definition]:
    found = []
    for start in _DEFINITION.finditer(blank):
        end = ledgerlib._SENTENCE_END.search(blank, start.end())
        if not end:
            continue
        sentence = blank[start.end() : end.start()]
        assign = top_level(sentence, ":=")
        if assign < 0:
            continue  # a definition finished in proof mode
        header = sentence[:assign]
        binders, result = parse_binders(header)
        found.append(
            Definition(
                name=start.group(2),
                kind=start.group(1),
                file=file,
                start=start.start(),
                name_end=start.end(),
                assign=start.end() + assign,
                end=end.start(),
                header=header,
                binders=binders,
                result=result,
            )
        )
    return found


def statement_spans(blank: str) -> list[dict[str, Any]]:
    """Every statement with the lines it spans, its proof included."""
    found = []
    for statement in scan.statements_of(blank):
        proof_end = ledgerlib._PROOF_END.search(blank, statement["at"] + 1)
        after_statement = ledgerlib._SENTENCE_END.search(blank, statement["at"])
        if after_statement:
            proof_end = ledgerlib._PROOF_END.search(blank, after_statement.end())
        last = proof_end.end() if proof_end else statement["at"]
        found.append(
            {
                "name": statement["name"],
                "kind": statement["kind"],
                "first_line": statement["line"],
                "last_line": blank.count("\n", 0, last) + 1,
                "text": statement["text"],
                "proof": squeeze(statement["proof"]),
                "closed": statement["closed"],
            }
        )
    return found


def context_of(blank: str, raw: str, before: int, after: int = 0) -> list[str]:
    """The import, scope and flag sentences of a file between two offsets."""
    return [
        squeeze(raw[m.start() : m.end()]) for m in _CONTEXT.finditer(blank) if after <= m.start() and m.end() <= before
    ]


def arguments_of(blank: str, raw: str, name: str) -> list[str]:
    """The `Arguments` sentences of a file about a name."""
    pattern = re.compile(
        rf"(?m)^[ \t]*(?:(?:Local|Global|#\[[^\]]*\])\s+)*Arguments\s+{re.escape(name)}(?![\w'])[^.]*\.(?=\s|$)"
    )
    return [squeeze(raw[m.start() : m.end()]) for m in pattern.finditer(blank)]


# ---------------------------------------------------------------------------------------------
# Mutation operators
# ---------------------------------------------------------------------------------------------

_SWAP = {
    "Z.leb": "Z.ltb",
    "Z.ltb": "Z.leb",
    "Z.geb": "Z.gtb",
    "Z.gtb": "Z.geb",
    "<=?": "<?",
    "<?": "<=?",
    ">=?": ">?",
    ">?": ">=?",
    "Z.min": "Z.max",
    "Z.max": "Z.min",
}
_LOGIC = {"&&": "||", "||": "&&"}
_BRANCH_END = {"|", ",", "with", "then", "else"}


def spread(sites: list[Any], cap: int) -> list[Any]:
    """At most `cap` sites, the first, the last and the ones evenly spaced between them."""
    if cap <= 0:
        return []
    if len(sites) <= cap:
        return sites
    if cap == 1:
        return [sites[0]]
    return [sites[round(i * (len(sites) - 1) / (cap - 1))] for i in range(cap)]


def _atom_end(toks: list[tuple[str, int, int]], index: int) -> int | None:
    """Index after the atom that starts at `index`: an identifier, a literal or a bracketed group."""
    if index >= len(toks):
        return None
    token = toks[index][0]
    if token == "(":
        depth = 0
        for at in range(index, len(toks)):
            if toks[at][0] == "(":
                depth += 1
            elif toks[at][0] == ")":
                depth -= 1
                if depth == 0:
                    return at + 1
        return None
    if re.fullmatch(r"[A-Za-z_][\w'.]*|\d+", token) and token not in ("match", "if", "let", "fun"):
        end = index + 1
        # A projection such as t.(min) belongs to the atom.
        while (
            end + 1 < len(toks) and toks[end][0] == "." and toks[end + 1][0] == "(" and toks[end][1] == toks[end - 1][2]
        ):
            closing = _atom_end(toks, end + 1)
            if closing is None:
                break
            end = closing
        return end
    return None


def _conditionals(
    toks: list[tuple[str, int, int]], body_end: int
) -> list[tuple[int, int, tuple[int, int], tuple[int, int]]]:
    """(start, end, then branch, else branch) of each `if`, as offsets."""
    found = []
    for index, (token, start, _) in enumerate(toks):
        if token != "if":
            continue
        depth = nested = 0
        then_at = else_at = None
        at = index + 1
        while at < len(toks):
            current = toks[at][0]
            if current in _OPEN:
                depth += 1
            elif current in _CLOSE:
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and current == "if":
                nested += 1
            elif depth == 0 and current == "then" and then_at is None and nested == 0:
                then_at = at
            elif depth == 0 and current == "else":
                if nested:
                    nested -= 1
                elif then_at is not None:
                    else_at = at
                    break
            at += 1
        if then_at is None or else_at is None:
            continue
        depth = nested = lets = 0
        end = body_end
        at = else_at + 1
        while at < len(toks):
            current, position, _ = toks[at]
            if current in _OPEN:
                depth += 1
            elif current in _CLOSE:
                if depth == 0:
                    end = position
                    break
                depth -= 1
            elif depth == 0:
                if current == "if":
                    nested += 1
                elif current == "let":
                    lets += 1
                elif current == "in":
                    if lets == 0:
                        end = position
                        break
                    lets -= 1
                elif current == "else" and nested:
                    nested -= 1
                elif current == "then" and nested:
                    pass
                elif current in _BRANCH_END:
                    end = position
                    break
            at += 1
        found.append((start, end, (toks[then_at][2], toks[else_at][1]), (toks[else_at][2], end)))
    return found


def _is_pattern(toks: list[tuple[str, int, int]], index: int) -> bool:
    """Whether the tokens from `index` reach `=>` before anything that ends a pattern."""
    depth = 0
    for token, _, _ in toks[index:]:
        if token in ("(", "[", "{"):
            depth += 1
        elif token in (")", "]", "}"):
            if depth == 0:
                return False
            depth -= 1
        elif depth == 0:
            if token == "=>":
                return True
            if token in ("|", "end", "with", ":=", "then", "else", "in", "match", "if", "let", "fun"):
                return False
    return False


@dataclass(frozen=True)
class Mutant:
    id: str
    file: str
    definition: str
    operator: str
    site: int
    line: int
    start: int
    end: int
    original: str
    replacement: str


def mutants_of(definition: Definition, raw: str, blank: str, rules: dict[str, Any]) -> list[Mutant]:
    body_start, body_end = definition.body
    body = blank[body_start:body_end]
    toks = tokens(body, body_start)
    caps = {"arg": 2, "cmp": 3, "logic": 2, "bound": 2, "guard": 2, **rules.get("caps", {})}
    edits: list[tuple[str, int, int, str]] = []

    result = definition.result
    whole = (body_start, body_end)
    if result is not None:
        for value in rules.get("top", {}).get(result, []):
            edits.append(("top", *whole, " " + value))
        for value in rules.get("const", {}).get(result, []):
            edits.append(("const", *whole, " " + value))
        lift = rules.get("lift", {}).get(result)
        candidates = [name for name, kind in definition.binders if kind == result]
        lifted = [lift[1].replace("{}", name) for name, kind in definition.binders if lift and kind == lift[0]]
        for value in spread(candidates + lifted, caps["arg"]):
            edits.append(("arg", *whole, " " + value))

    swaps = [(start, end, _SWAP[token]) for token, start, end in toks if token in _SWAP]
    edits += [("cmp", *site) for site in spread(swaps, caps["cmp"])]
    logic = [(start, end, _LOGIC[token]) for token, start, end in toks if token in _LOGIC]
    edits += [("logic", *site) for site in spread(logic, caps["logic"])]

    bounds: list[tuple[int, int, str]] = []
    for index, (token, _, _) in enumerate(toks):
        if token == "Some":
            atom = _atom_end(toks, index + 1)
            if atom is not None and not _is_pattern(toks, atom):
                start, end = toks[index + 1][1], toks[atom - 1][2]
                bounds.append((start, end, f"(Z.succ {raw[start:end]})"))
                bounds.append((start, end, f"(Z.pred {raw[start:end]})"))
    literals = [
        (start, end, str(int(token) + 1))
        for index, (token, start, end) in enumerate(toks)
        if token.isdigit() and not (index and toks[index - 1][0] == "." and toks[index - 1][2] == start)
    ]
    edits += [("bound", *site) for site in spread(bounds, 2 * caps["bound"]) + spread(literals, caps["bound"])]

    guards: list[tuple[int, int, str]] = []
    for start, end, then_branch, else_branch in _conditionals(toks, body_end):
        guards.append((start, end, "(" + raw[then_branch[0] : then_branch[1]].strip() + ")"))
        guards.append((start, end, "(" + raw[else_branch[0] : else_branch[1]].strip() + ")"))
    edits += [("guard", *site) for site in spread(guards, 2 * caps["guard"])]

    found: list[Mutant] = []
    seen: set[str] = set()
    counts: Counter[str] = Counter()
    for operator, start, end, replacement in edits:
        original = raw[start:end]
        if squeeze(original) == squeeze(replacement):
            continue
        mutated_body = raw[body_start:start] + replacement + raw[end:body_end]
        key = squeeze(mutated_body)
        if key in seen:
            continue
        seen.add(key)
        digest = hashlib.sha256(f"{definition.file}\0{definition.name}\0{operator}\0{key}".encode()).hexdigest()[:12]
        found.append(
            Mutant(
                id=digest,
                file=definition.file,
                definition=definition.name,
                operator=operator,
                site=counts[operator],
                line=raw.count("\n", 0, start) + 1,
                start=start,
                end=end,
                original=original,
                replacement=replacement,
            )
        )
        counts[operator] += 1
    return found


def apply(raw: str, mutant: Mutant) -> str:
    return raw[: mutant.start] + mutant.replacement + raw[mutant.end :]


# ---------------------------------------------------------------------------------------------
# The plan of a stage
# ---------------------------------------------------------------------------------------------


def load_config(root: Path) -> dict[str, Any]:
    return tomllib.loads(ledgerlib.read_text(root / CONFIG))


def stage_files(root: Path, stage: str) -> list[str]:
    return [rel for rel in ledgerlib.tracked_files(root, f"{stage}/rocq/*.v")]


def digest_of(root: Path, files: list[str]) -> str:
    total = hashlib.sha256()
    for rel in sorted(files):
        total.update(rel.encode() + b"\0" + hashlib.sha256((root / rel).read_bytes()).hexdigest().encode() + b"\n")
    return total.hexdigest()


class Stage:
    """What the tracked .v files of a stage say: definitions, statements, operations, mutants."""

    def __init__(self, root: Path, stage: str, config: dict[str, Any]) -> None:
        self.root, self.name = root, stage
        self.rules: dict[str, Any] = config.get("stages", {}).get(stage, {})
        self.files = stage_files(root, stage)
        self.raw: dict[str, str] = {}
        self.blank: dict[str, str] = {}
        self.definitions: dict[str, Definition] = {}
        self.duplicates: list[str] = []
        self.statements: dict[str, list[dict[str, Any]]] = {}
        for rel in self.files:
            file = Path(rel).name
            raw = ledgerlib.read_text(root / rel)
            self.raw[file], self.blank[file] = raw, blank_comments(raw)
            self.statements[file] = statement_spans(self.blank[file])
            if file == "Extract.v":
                continue
            for definition in definitions_of(self.blank[file], file):
                if definition.name in self.definitions:
                    self.duplicates.append(definition.name)
                else:
                    self.definitions[definition.name] = definition
        dune = ledgerlib.read_text(root / stage / "rocq" / "dune")
        theory = re.search(r"\(name\s+([A-Za-z0-9_]+)\)", dune)
        self.theory = theory.group(1) if theory else ""
        roots = ledgerlib.extraction_roots(root, stage)
        self.operations = sorted(name.split(".")[-1] for name in roots.get("stage_operations", []))
        self.audited = {name for _, name in scan.audited_names(root, f"{stage}/rocq")}
        self.uses = {
            name: {
                token for token, _, _ in tokens(self.blank[d.file][d.body[0] : d.body[1]]) if token in self.definitions
            }
            - {name}
            for name, d in self.definitions.items()
        }
        self.users: dict[str, set[str]] = {name: set() for name in self.definitions}
        for name, used in self.uses.items():
            for other in used:
                self.users[other].add(name)
        self.file_order = self._file_order()
        protected = set(self.rules.get("protected", []))
        self.protected = {
            name for name, d in self.definitions.items() if name in protected or (d.result or "").endswith("Prop")
        }
        self.reached = {op: scan.reach({op}, self.uses) for op in self.operations}
        self.targets = sorted(set().union(*self.reached.values()) - self.protected) if self.reached else []
        self.mutants: list[Mutant] = []
        for name in self.targets:
            d = self.definitions[name]
            self.mutants += mutants_of(d, self.raw[d.file], self.blank[d.file], self.rules)

    def _file_order(self) -> list[str]:
        """The stage's files, each after the stage files it requires."""
        modules = {Path(file).stem: file for file in self.blank}
        requires = {
            file: {
                modules[token]
                for sentence in context_of(blank, self.raw[file], len(blank))
                if "Require" in sentence
                for token in re.findall(r"[A-Za-z_][\w']*", sentence)
                if token in modules and modules[token] != file
            }
            for file, blank in self.blank.items()
        }
        ordered: list[str] = []
        visiting: set[str] = set()

        def visit(file: str) -> None:
            if file in ordered or file in visiting:
                return
            visiting.add(file)
            for other in sorted(requires[file]):
                visit(other)
            ordered.append(file)

        for file in sorted(requires):
            visit(file)
        return ordered

    def affected(self, name: str) -> list[str]:
        """A definition and every definition that uses it, each after the ones it uses."""
        found = scan.reach({name}, self.users)
        return sorted(found, key=lambda n: (self.file_order.index(self.definitions[n].file), self.definitions[n].start))

    def qualified(self, name: str) -> str:
        return f"{self.theory}.{Path(self.definitions[name].file).stem}.{name}"

    def speaks_of_concrete_values(self, qualified: str) -> bool:
        """Whether a statement, given as Module.name, names the stage's concretisation."""
        module, _, name = qualified.rpartition(".")
        wanted = set(self.rules.get("concretisation", []))
        for statement in self.statements.get(module + ".v", []):
            if statement["name"] == name:
                return any(token in wanted for token, _, _ in tokens(statement["text"]))
        return False

    def operations_of(self, definition: str) -> list[str]:
        return [op for op in self.operations if definition in self.reached.get(op, set())]

    def plan(self) -> dict[str, Any]:
        per_definition = Counter(m.definition for m in self.mutants)
        return {
            "stage": self.name,
            "source_digest": digest_of(self.root, self.files),
            "plan_digest": hashlib.sha256("\n".join(m.id for m in self.mutants).encode()).hexdigest(),
            "operations": len(self.operations),
            "operations_not_found_as_a_definition": [op for op in self.operations if op not in self.definitions],
            "definitions_reached": len(self.targets) + len(self.protected & set().union(*self.reached.values())),
            "definitions_protected": sorted(self.protected & set().union(*self.reached.values())),
            "definitions_with_no_mutant": sorted(name for name in self.targets if not per_definition[name]),
            "definitions_defined_twice": sorted(set(self.duplicates)),
            "mutants": len(self.mutants),
            "mutants_by_operator": dict(sorted(Counter(m.operator for m in self.mutants).items())),
            "mutants_by_file": dict(sorted(Counter(m.file for m in self.mutants).items())),
        }


# ---------------------------------------------------------------------------------------------
# Generated Rocq files
# ---------------------------------------------------------------------------------------------


def chain_source(stage: Stage, name: str, suffix: str, body: str | None) -> list[str]:
    """Copies, under fresh names, of a definition and of every definition that uses it.

    Each copy comes after the import, scope and flag sentences that precede the original in its
    file, and names the copies of the others. `body` replaces the body of `name`; None keeps it.
    """
    affected = stage.affected(name)
    rename = re.compile(
        r"(?<![\w.'])(" + "|".join(re.escape(n) for n in sorted(affected, key=len, reverse=True)) + r")(?![\w'])"
    )

    def fresh(text: str) -> str:
        return rename.sub(lambda m: m.group(1) + suffix, text)

    lines: list[str] = []
    emitted: dict[str, int] = {}
    for other in affected:
        d = stage.definitions[other]
        raw, blank = stage.raw[d.file], stage.blank[d.file]
        lines += context_of(blank, raw, d.start, emitted.get(d.file, 0))
        if d.file not in emitted:
            lines.append(f"From {stage.theory} Require Import {Path(d.file).stem}.")
        emitted[d.file] = d.start
        text = body if other == name and body is not None else raw[d.body[0] : d.body[1]]
        lines.append(f"{d.kind} {other}{suffix} {squeeze(fresh(raw[d.name_end : d.assign]))} :={fresh(text)}.")
        lines += [fresh(sentence) for sentence in arguments_of(blank, raw, other)]
    return lines


def copy_source(stage: Stage, name: str) -> str:
    """The control of a definition: its chain, restated unchanged, must be the original terms."""
    lines = chain_source(stage, name, "__copy", None)
    for other in stage.affected(name):
        lines.append(f"Goal {other}__copy = {stage.qualified(other)}. Proof. reflexivity. Qed.")
    return "\n".join([*lines, ""])


def statements_about(stage: Stage, names: list[str]) -> list[tuple[str, dict[str, Any], list[str]]]:
    """(module, statement, the names it mentions) for the audited statements that mention one of `names`."""
    found = []
    wanted = set(names)
    for file in stage.file_order:
        if file == "Extract.v":
            continue
        for statement in stage.statements[file]:
            if statement["name"] not in stage.audited:
                continue
            mentioned = {token for token, _, _ in tokens(statement["text"])} & wanted
            if mentioned:
                found.append((Path(file).stem, statement, [n for n in names if n in mentioned]))
    return found


def compared_in(stage: Stage, name: str) -> list[str]:
    """What a witness file of a mutant of `name` compares: the definition, then the operations that use it."""
    return [name, *[n for n in stage.affected(name) if n in stage.operations and n != name]]


def identity_source(stage: Stage, name: str) -> str:
    """The control of a comparison: a definition, compared with itself on the grid, must be `Same`.

    A definition that recurses on a proof Rocq keeps opaque (a well-founded recursion started from a
    library lemma) does not reduce to a value inside Rocq, and neither does anything that calls it.
    The comparison of such a definition with a mutant would run until its limit and say nothing.
    """
    definition = stage.definitions[name]
    return "\n".join(
        [
            f"Require {stage.theory}.{Path(definition.file).stem}.",
            f"From SpecGrid Require Import SpecGrid {stage.rules['grid_module']}.",
            "Goal Logic.True.",
            f'  idtac "SPECREVIEW-BEGIN identity {name}".',
            f"  sg_diff_report {stage.qualified(name)} {stage.qualified(name)}.",
            '  idtac "SPECREVIEW-END".',
            "Abort.",
            "",
        ]
    )


def statement_source(stage: Stage, module: str, statement: str) -> str:
    """The control of a search: on the grid, a statement that was proved must have no counterexample."""
    return "\n".join(
        [
            f"Require {stage.theory}.{module}.",
            f"From SpecGrid Require Import SpecGrid {stage.rules['grid_module']}.",
            "Goal Logic.True.",
            f'  idtac "SPECREVIEW-BEGIN search {module}.{statement}".',
            f"  (let T := type of {stage.theory}.{module}.{statement} in sg_search T).",
            '  idtac "SPECREVIEW-END".',
            "Abort.",
            "",
        ]
    )


def read_control(log: str, code: int) -> str:
    """The first word of what the one block of a control file printed, or why there is none."""
    found = _BLOCK.findall(log)
    if not found:
        return f"did not finish (exit {code})"
    content = squeeze(found[0][1]).lstrip("( ")
    return content.split()[0].rstrip(",") if content else "no output"


def witness_source(
    stage: Stage, mutant: Mutant, computable: set[str] | None = None, searchable: set[str] | None = None
) -> str:
    """A file that defines the mutant and its users next to the stage, and reports what changes.

    `computable` and `searchable` are the definitions and the statements (`Module.name`) whose control
    passed; None means every one. A comparison or a search whose control did not pass is left out.
    """
    definition = stage.definitions[mutant.definition]
    raw = stage.raw[definition.file]
    mutated = apply(raw, mutant)
    body = mutated[definition.body[0] : definition.body[1] + len(mutated) - len(raw)]
    affected = stage.affected(definition.name)
    about = [
        (module, statement, named)
        for module, statement, named in statements_about(stage, affected)
        if searchable is None or f"{module}.{statement['name']}" in searchable
    ]
    lines = chain_source(stage, definition.name, "__mut", body)
    lines += [f"Require {stage.theory}.{module}." for module in sorted({module for module, _, _ in about})]
    lines += [
        f"From SpecGrid Require Import SpecGrid {stage.rules['grid_module']}.",
        "Goal Logic.True.",
        '  idtac "SPECREVIEW-DEFINED".',
    ]
    for other in compared_in(stage, definition.name):
        if computable is not None and other not in computable:
            continue
        lines += [
            f'  idtac "SPECREVIEW-BEGIN diff {other}".',
            f"  sg_diff_report {stage.qualified(other)} {other}__mut.",
            '  idtac "SPECREVIEW-END".',
        ]
    for module, statement, named in about:
        originals = ", ".join(stage.qualified(n) for n in named)
        holes = " ".join("_" for _ in named)
        mutants = " ".join(f"{n}__mut" for n in named)
        lines += [
            f'  idtac "SPECREVIEW-BEGIN refute {module}.{statement["name"]}".',
            f"  (let T := type of {stage.theory}.{module}.{statement['name']} in",
            f"   let P := eval pattern {originals} in T in",
            f"   lazymatch P with ?F {holes} => let S := eval cbv beta in (F {mutants}) in sg_search S end).",
            '  idtac "SPECREVIEW-END".',
        ]
    lines += ["Abort.", ""]
    return "\n".join(lines)


# ---------------------------------------------------------------------------------------------
# Reading what Rocq and dune print
# ---------------------------------------------------------------------------------------------

_BLOCK = re.compile(r"SPECREVIEW-BEGIN ([^\n]*)\n(.*?)SPECREVIEW-END", re.S)
_ERROR_AT = re.compile(r'File "(?:\./)?([^"]+)", line (\d+), characters \d+-\d+:\s*\n(?:[^\n]*\n){0,2}?Error')
_UNFOLDING = re.compile(r"^(?:Proof\.\s*)?(?:intros[^.]*\.\s*)?(?:unfold [^.]*\.\s*)?(?:simpl\.\s*)?reflexivity\.\s*$")


def worst(verdicts: list[str]) -> str:
    """One verdict for several comparisons: the worst, or not_computed when one of them is missing."""
    for verdict in reversed(UNEXPLAINED):
        if verdict in verdicts:
            return verdict
    if not verdicts or any(verdict not in VERDICTS for verdict in verdicts):
        return "not_computed"
    return max(verdicts, key=VERDICTS.index)


def read_witness(
    log: str,
    code: int,
    own: str,
    operations: set[str],
    compared: list[str] | None = None,
    left_out: dict[str, str] | None = None,
    not_searchable: dict[str, str] | None = None,
    statements: list[str] | None = None,
) -> dict[str, Any]:
    """What a generated witness file printed: validity, the differences and the refuted statements.

    `compared` is what the file was to compare (the definition, then the operations that use it),
    `left_out` the ones among them whose control did not pass, with what the control said,
    `not_searchable` the statements about them that were left out for the same reason, and
    `statements` every statement about them. A mutant with an operation that was not compared is
    never called the same as the original, and a search the file did not reach is counted as one.
    """
    left_out = left_out or {}
    not_searchable = not_searchable or {}
    if "SPECREVIEW-DEFINED" not in log:
        if code != 1 or "Error" not in log:
            # Stopped (timeout, killed, crashed) before the mutant was even defined: nothing is known.
            return {
                "valid": None,
                "reason": f"the witness file did not finish (exit {code})",
                "witness_file_exit": code,
            }
        return {"valid": False, "reason": squeeze(log[log.find("Error") :])[:300]}
    differences: dict[str, dict[str, str]] = {}
    refuted = []
    searches: Counter[str] = Counter()
    not_searched = []
    reached = set()
    for label, content in _BLOCK.findall(log):
        content = squeeze(content)
        kind, _, subject = label.partition(" ")
        if kind == "refute":
            reached.add(subject)
        if kind == "diff":
            verdict = re.match(r"\(?\s*(" + "|".join(VERDICTS) + r")\b", content)
            if verdict:
                differences[subject] = {"verdict": verdict.group(1), "witness": content[:500]}
            else:
                differences[subject] = {"verdict": content.split()[0] if content else "not_computed"}
        elif kind == "refute":
            content = content.lstrip("( ")
            if content.startswith("Some"):
                refuted.append({"statement": subject, "witness": content[:500]})
                searches["refuted"] += 1
            elif content.startswith("None"):
                searches["holds_on_the_grid"] += 1
            else:
                searches[content.split()[0] if content else "no_output"] += 1
                not_searched.append(subject)
    if compared is None:
        judged = sorted(name for name in differences if name in operations) or [own]
    else:
        judged = sorted(name for name in compared if name in operations) or [own]
    verdicts = [differences.get(name, {}).get("verdict", "not_computed") for name in judged]
    summary = worst(verdicts)
    difference: dict[str, Any] = {
        "verdict": summary,
        "judged_on": "exported operations" if judged != [own] or own in operations else "the definition itself",
        "by_definition": {
            name: seen["verdict"] for name, seen in sorted(differences.items()) if seen["verdict"] != "Same"
        },
    }
    if any(name in left_out for name in judged):
        difference["not_compared"] = {name: left_out[name] for name in judged if name in left_out}
    for name in judged:
        if differences.get(name, {}).get("verdict") == summary and "witness" in differences[name]:
            difference["witness"] = {"definition": name, "values": differences[name]["witness"]}
            break
    if not_searchable:
        searches["left_out_by_its_control"] += len(not_searchable)
        not_searched += sorted(not_searchable)
    # A file that ends before its last block (its limit of time or of memory) leaves searches unrun.
    unreached = sorted(set(statements or []) - reached - set(not_searchable))
    if unreached:
        searches["not_reached_by_the_file"] += len(unreached)
        not_searched += unreached
    result: dict[str, Any] = {
        "valid": True,
        "difference": difference,
        "refuted": refuted,
        "searches": dict(sorted(searches.items())),
        "not_searched": not_searched,
    }
    if code != 0:
        result["witness_file_exit"] = code
    return result


def read_build(log: str, code: int, stage: Stage, mutant: Mutant | None, mutated: str | None) -> dict[str, Any]:
    """Outcome of a rebuild: survived, timeout, killed (with the failing statements) or error."""
    if code == 0:
        return {"outcome": "survived"}
    if code in (124, 137):
        return {"outcome": "timeout"}
    killed_by = []
    elsewhere = []
    for path, line_text in _ERROR_AT.findall(log):
        file = Path(path).name
        line = int(line_text)
        if mutant is not None and mutated is not None and file == mutant.file:
            spans = statement_spans(blank_comments(mutated))
        else:
            spans = stage.statements.get(file, [])
        inside = [s for s in spans if s["first_line"] <= line <= s["last_line"]]
        if not inside:
            elsewhere.append(f"{file}:{line}")
            continue
        statement = inside[-1]
        kind = "statement"
        if statement["closed"]:
            kind = "closed_statement"
        elif _UNFOLDING.match(statement["proof"]):
            kind = "unfolding_lemma"
        entry = {
            "file": file,
            "statement": statement["name"],
            "kind": statement["kind"],
            "audited": statement["name"] in stage.audited,
            "kill_kind": kind,
        }
        if entry not in killed_by:
            killed_by.append(entry)
    if killed_by:
        return {"outcome": "killed", "killed_by": killed_by, "errors_outside_statements": elsewhere}
    if mutant is not None and mutated is not None and elsewhere:
        d = stage.definitions[mutant.definition]
        raw = stage.raw[mutant.file]
        first = raw.count("\n", 0, d.start) + 1
        last = mutated.count("\n", 0, d.end + len(mutated) - len(raw)) + 1
        inside_definition = [f"{mutant.file}:{line}" for line in range(first, last + 1)]
        if all(where in inside_definition for where in elsewhere):
            return {"outcome": "invalid", "reason": "the mutated definition is rejected: " + squeeze(log[-300:])}
    return {"outcome": "error", "errors_outside_statements": elsewhere, "log_tail": squeeze(log[-400:])}


# ---------------------------------------------------------------------------------------------
# Docker
# ---------------------------------------------------------------------------------------------


def sh(
    args: list[str], *, timeout: float | None = None, stdin: bytes | None = None
) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(args, input=stdin, capture_output=True, timeout=timeout)


def text_of(done: subprocess.CompletedProcess[bytes]) -> str:
    return (done.stdout + done.stderr).decode("utf-8", "replace")


def sibling_stages(root: Path, stage: str) -> list[str]:
    """The stage directories whose theories the stage's dune file names, dependencies first."""
    theories: dict[str, tuple[str, list[str]]] = {}
    for dune in sorted(root.glob("*/rocq/dune")):
        text = ledgerlib.read_text(dune)
        name = re.search(r"\(name\s+([A-Za-z0-9_]+)\)", text)
        deps = re.search(r"\(theories\s+([^)]+)\)", text)
        if name:
            theories[name.group(1)] = (dune.parent.parent.name, deps.group(1).split() if deps else [])
    ordered: list[str] = []

    def visit(theory: str) -> None:
        if theory not in theories:
            return
        directory, deps = theories[theory]
        if directory == stage or directory in ordered:
            return
        for dep in deps:
            visit(dep)
        ordered.append(directory)

    own = next((deps for directory, deps in theories.values() if directory == stage), [])
    for theory in own:
        visit(theory)
    return ordered


class Container:
    """A warm offline container holding a copy of the stage, as tools/rocq_dev.ps1 makes one."""

    def __init__(self, name: str, image: str, root: Path, stage: Stage, jobs: int) -> None:
        self.name, self.image, self.root, self.stage, self.jobs = name, image, root, stage, jobs
        self.siblings = sibling_stages(root, stage.name)
        self.targets = " ".join(
            f"{stage.name}/{Path(rel).stem}.vo" for rel in stage.files if Path(rel).name != "Extract.v"
        )

    def exec(
        self, script: str, *, timeout: float | None = None, root: bool = False
    ) -> subprocess.CompletedProcess[bytes]:
        user = ["-u", "root"] if root else []
        return sh(["docker", "exec", *user, self.name, "bash", "-c", script], timeout=timeout)

    def start(self) -> None:
        sh(["docker", "rm", "-f", self.name])
        started = sh(["docker", "run", "-d", "--network=none", "--name", self.name, self.image, "sleep", "infinity"])
        if started.returncode != 0:
            raise SystemExit(f"could not start {self.name} from {self.image}: {text_of(started)[-300:]}")
        with tempfile.TemporaryDirectory() as temp:
            stage_dir = Path(temp) / "in"
            for directory in [*self.siblings, self.stage.name]:
                target = stage_dir / directory
                target.mkdir(parents=True)
                source = self.root / directory / "rocq"
                (target / "dune").write_bytes((source / "dune").read_bytes())
                for rel in ledgerlib.tracked_files(self.root, f"{directory}/rocq/*.v"):
                    if directory != self.stage.name and Path(rel).name == "Extract.v":
                        continue
                    (target / Path(rel).name).write_bytes((self.root / rel).read_bytes())
            project = self.root / self.stage.name / "rocq" / "dune-project"
            text = project.read_bytes() if project.exists() else b"(lang dune 3.21)\n(using rocq 0.11)\n"
            (stage_dir / "dune-project").write_bytes(text)
            self.exec("rm -rf /tmp/stage-in && mkdir -p /tmp/stage-in", root=True)
            copied = sh(["docker", "cp", f"{stage_dir}/.", f"{self.name}:/tmp/stage-in/"])
            if copied.returncode != 0:
                raise SystemExit(f"docker cp into {self.name} failed: {text_of(copied)[-300:]}")
        prepared = self.exec(f"rm -rf {WORKSPACE} && cp -r /tmp/stage-in {WORKSPACE}")
        if prepared.returncode != 0:
            raise SystemExit(f"could not prepare {WORKSPACE} in {self.name}: {text_of(prepared)[-300:]}")

    def build(self, timeout_seconds: int) -> tuple[int, str, float]:
        began = time.perf_counter()
        script = (
            f"cd {WORKSPACE} && timeout --kill-after=10 {timeout_seconds} dune build -j {self.jobs} {self.targets} "
            "> /tmp/build.log 2>&1; code=$?; tail -c 30000 /tmp/build.log; exit $code"
        )
        done = self.exec(script, timeout=timeout_seconds + 120)
        return done.returncode, text_of(done), round(time.perf_counter() - began, 1)

    def put(self, file: str, content: str) -> None:
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / file
            path.write_bytes(content.encode("utf-8"))
            copied = sh(["docker", "cp", str(path), f"{self.name}:{WORKSPACE}/{self.stage.name}/{file}"])
            if copied.returncode != 0:
                raise SystemExit(f"docker cp of {file} into {self.name} failed: {text_of(copied)[-300:]}")

    def remove(self) -> None:
        sh(["docker", "rm", "-f", self.name])


def compile_flags(container: Container) -> str:
    flags = []
    for directory in [*container.siblings, container.stage.name]:
        dune = ledgerlib.read_text(container.root / directory / "rocq" / "dune")
        theory = re.search(r"\(name\s+([A-Za-z0-9_]+)\)", dune)
        if theory:
            flags.append(f"-R {WORKSPACE}/_build/default/{directory} {theory.group(1)}")
    flags.append(f"-R {GRID_WORKSPACE} SpecGrid")
    return " ".join(flags)


def run_generated(
    container: Container, sources: dict[str, str], compiler: str, seconds: int, jobs: int
) -> dict[str, tuple[int, str, int]]:
    """Compile generated files in the container, in parallel; (exit code, output, seconds) per file."""
    if not sources:
        return {}
    with tempfile.TemporaryDirectory() as temp:
        for name, content in sources.items():
            (Path(temp) / name).write_bytes(content.encode("utf-8"))
        copied = sh(["docker", "cp", f"{temp}/.", f"{container.name}:{GRID_WORKSPACE}/"])
        if copied.returncode != 0:
            raise SystemExit(f"docker cp of generated files failed: {text_of(copied)[-300:]}")
    names = " ".join(sorted(sources))
    flags = compile_flags(container)
    # `ulimit -d` and not `-v`: the OCaml runtime reserves address space it never uses, and Rocq does
    # not start under a limit on the address space. The limit is per file, so that a file whose
    # computation grows without bound ends alone instead of taking the memory of the others.
    script = (
        f"cd {GRID_WORKSPACE} && printf '%s\\n' {names} | xargs -P {jobs} -I@ bash -c "
        f"'ulimit -d {FILE_MEMORY_KB}; SECONDS=0; "
        f"timeout --kill-after=5 {seconds} {compiler} {flags} @ > @.log 2>&1; echo $? $SECONDS > @.rc'; "
        f"tar cf /tmp/generated-logs.tar $(for f in {names}; do echo $f.log $f.rc; done)"
    )
    done = container.exec(script, timeout=seconds * max(1, len(sources)) + 600)
    if done.returncode != 0:
        raise SystemExit(f"generated files could not be run: {text_of(done)[-400:]}")
    archive = sh(["docker", "exec", container.name, "cat", "/tmp/generated-logs.tar"])
    results: dict[str, tuple[int, str, int]] = {}
    with tarfile.open(fileobj=io.BytesIO(archive.stdout)) as tar:
        members = {member.name: tar.extractfile(member) for member in tar.getmembers()}
        for name in sources:
            log = members.get(f"{name}.log")
            code = members.get(f"{name}.rc")
            fields = (code.read().decode().split() if code else []) or ["1"]
            results[name] = (
                int(fields[0]),
                log.read().decode("utf-8", "replace") if log else "",
                int(fields[1]) if len(fields) > 1 else 0,
            )
    return results


def prepare_grid(container: Container, root: Path, stage: Stage, compiler: str) -> None:
    container.exec(f"rm -rf {GRID_WORKSPACE} && mkdir -p {GRID_WORKSPACE}", root=True)
    container.exec(f"chmod 777 {GRID_WORKSPACE}", root=True)
    files = {GENERIC_GRID: ledgerlib.read_text(root / GRID_DIR / GENERIC_GRID)}
    files[stage.rules["grid_module"] + ".v"] = ledgerlib.read_text(
        root / GRID_DIR / (stage.rules["grid_module"] + ".v")
    )
    for name in (GENERIC_GRID, stage.rules["grid_module"] + ".v"):
        code, log, _ = run_generated(container, {name: files[name]}, compiler, 600, 1)[name]
        if code != 0:
            raise SystemExit(f"{name} does not compile in {container.image}:\n{log[-1500:]}")


# ---------------------------------------------------------------------------------------------
# A run
# ---------------------------------------------------------------------------------------------


# Memory set aside for one generated file, and the limit each one runs under. Measured on ival-verified:
# a file takes 0.4 GiB when what it computes is small. A file that compares or searches a definition
# that does not reduce to a value inside Rocq grows by about 70 MB a second for as long as it is let
# (17.5 GiB after four minutes for one operation compared with itself); twenty-four files at once
# filled a 35 GiB Docker host, and the kernel then killed files that had nothing to do with it.
WITNESS_BYTES = 3 * 2**30
FILE_MEMORY_KB = 2 * 2**20


def witness_jobs_for(requested: int, limit: int) -> tuple[int, int | None]:
    """How many witness files to compile at once, and the memory of the Docker host it was derived from."""
    info = sh(["docker", "info", "--format", "{{.MemTotal}}"])
    try:
        total: int | None = int(text_of(info).strip())
    except ValueError:
        total = None
    if requested > 0:
        return requested, total
    if total is None:
        return max(1, min(limit, 4)), None
    return max(1, min(limit, total // WITNESS_BYTES)), total


class Progress:
    """Lines with the elapsed time, to standard error and to a file, written as the run goes."""

    def __init__(self, path: str | None) -> None:
        self.began = time.perf_counter()
        self.lock = threading.Lock()
        self.file = open(path, "w", encoding="utf-8", newline="\n") if path else None  # noqa: SIM115

    def say(self, text: str) -> None:
        line = f"[{time.perf_counter() - self.began:8.1f}s] {text}"
        with self.lock:
            print(line, file=sys.stderr, flush=True)
            if self.file:
                self.file.write(line + "\n")
                self.file.flush()

    def close(self) -> None:
        if self.file:
            self.file.close()


def spread_of(values: list[float]) -> dict[str, float]:
    if not values:
        return {"count": 0}
    ordered = sorted(values)
    return {
        "count": len(ordered),
        "total": round(sum(ordered), 1),
        "median": ordered[len(ordered) // 2],
        "max": ordered[-1],
    }


def run(root: Path, stage_name: str, args: argparse.Namespace) -> int:
    config = load_config(root)
    stage = Stage(root, stage_name, config)
    if "grid_module" not in stage.rules:
        raise SystemExit(f"{CONFIG} has no grid for {stage_name}: the mutants could not be classified")
    compiler = stage.rules.get("compiler", "rocq compile")
    mutants = [
        m
        for m in stage.mutants
        if (not args.only or m.file == args.only) and (not args.definition or m.definition == args.definition)
    ]
    if args.limit:
        mutants = spread(mutants, args.limit)
    partial = len(mutants) != len(stage.mutants)
    image_id = text_of(sh(["docker", "image", "inspect", "-f", "{{.Id}}", args.image])).strip()
    if not image_id.startswith("sha256:"):
        raise SystemExit(f"image {args.image} not found locally")
    began = time.perf_counter()
    workers = max(1, args.workers)
    jobs = max(2, args.jobs // workers)
    witness_jobs, host_memory = witness_jobs_for(args.witness_jobs, args.jobs)
    progress = Progress(args.log)
    progress.say(
        f"{stage_name}: {len(mutants)} mutants, image {args.image} ({image_id[:19]}), {workers} containers, "
        f"{jobs} build jobs each, {witness_jobs} witness files at once"
    )
    phases: dict[str, float] = {}
    containers = [Container(f"specreview-mut-{stage_name}-{k}", args.image, root, stage, jobs) for k in range(workers)]
    report: dict[str, Any] = {}
    try:
        with concurrent.futures.ThreadPoolExecutor(workers) as pool:
            list(pool.map(lambda c: c.start(), containers))
            baselines = list(pool.map(lambda c: c.build(args.baseline_timeout), containers))
        for container, (code, log, _seconds) in zip(containers, baselines, strict=True):
            if code != 0:
                raise SystemExit(
                    f"the unmutated stage does not build in {container.name} (exit {code}):\n{log[-1500:]}"
                )
        phases["baseline_builds"] = round(time.perf_counter() - began, 1)
        progress.say(f"baseline built in {workers} containers: {[seconds for _, _, seconds in baselines]} s")
        first = containers[0]
        prepare_grid(first, root, stage, compiler)
        mark = time.perf_counter()
        controls: dict[str, Any] = {"comment_only": {}, "must_be_killed": []}

        # 1. Definitions that can be restated outside their file.
        involved = sorted({m.definition for m in mutants})
        copies = run_generated(
            first,
            {f"C_{name}.v": copy_source(stage, name) for name in involved},
            compiler,
            args.copy_timeout,
            witness_jobs,
        )
        restatable = {name: copies[f"C_{name}.v"][0] == 0 for name in involved}
        phases["copy_controls"] = round(time.perf_counter() - mark, 1)
        progress.say(
            f"copy controls: {sum(restatable.values())} of {len(involved)} definitions restated "
            f"in {phases['copy_controls']} s"
        )
        mark = time.perf_counter()

        # 2. The grid's own controls: which definitions compute inside Rocq, and what a search says of
        #    the statements as they were proved. One file each, so that one that grows ends alone.
        subjects = sorted({name for d in involved if restatable[d] for name in compared_in(stage, d)})
        about: dict[str, tuple[str, str]] = {}
        for d in involved:
            if restatable[d]:
                for module, statement, _ in statements_about(stage, stage.affected(d)):
                    about[f"{module}.{statement['name']}"] = (module, statement["name"])
        control_files = {f"I_{k:04d}.v": identity_source(stage, name) for k, name in enumerate(subjects)}
        control_files |= {f"S_{k:04d}.v": statement_source(stage, *about[key]) for k, key in enumerate(sorted(about))}
        controlled = run_generated(first, control_files, compiler, args.witness_timeout, witness_jobs)
        answers = {file: read_control(log, code) for file, (code, log, _) in controlled.items()}
        identity = {name: answers[f"I_{k:04d}.v"] for k, name in enumerate(subjects)}
        searched = {key: answers[f"S_{k:04d}.v"] for k, key in enumerate(sorted(about))}
        computable = {name for name, said in identity.items() if said == "Same"}
        searchable = {key for key, said in searched.items() if said == "None"}
        controls["identity"] = {
            "definitions": len(identity),
            "same_as_themselves_on_the_grid": len(computable),
            "not_computed": {name: said for name, said in sorted(identity.items()) if said != "Same"},
        }
        controls["statements"] = {
            "statements": len(searched),
            "hold_on_the_grid": len(searchable),
            "refuted_as_proved": sorted(key for key, said in searched.items() if said == "Some"),
            "not_searched": {key: said for key, said in sorted(searched.items()) if said not in ("None", "Some")},
        }
        phases["grid_controls"] = round(time.perf_counter() - mark, 1)
        progress.say(
            f"grid controls: {len(computable)} of {len(identity)} definitions compute, {len(searchable)} of "
            f"{len(searched)} statements hold on the grid, {len(controls['statements']['refuted_as_proved'])} "
            f"refuted as proved, in {phases['grid_controls']} s"
        )
        for name, said in controls["identity"]["not_computed"].items():
            progress.say(f"identity {name}: {said}")
        mark = time.perf_counter()

        # 3. What each mutant does.
        sources = {
            f"W_{m.id}.v": witness_source(stage, m, computable, searchable) for m in mutants if restatable[m.definition]
        }
        witnessed = run_generated(first, sources, compiler, args.witness_timeout, witness_jobs)
        witness: dict[str, dict[str, Any]] = {}
        for mutant in mutants:
            if not restatable[mutant.definition]:
                witness[mutant.id] = {"valid": None, "reason": "the definition cannot be restated outside its file"}
            else:
                code, log, spent = witnessed[f"W_{mutant.id}.v"]
                compared = compared_in(stage, mutant.definition)
                mentioned = [
                    f"{module}.{statement['name']}"
                    for module, statement, _ in statements_about(stage, stage.affected(mutant.definition))
                ]
                witness[mutant.id] = read_witness(
                    log,
                    code,
                    mutant.definition,
                    set(stage.operations),
                    compared,
                    {name: identity[name] for name in compared if name not in computable},
                    {key: searched[key] for key in mentioned if key not in searchable},
                    mentioned,
                )
                witness[mutant.id]["witness_seconds"] = spent
                if code in (124, 137):
                    witness[mutant.id]["witness_file_timeout"] = True
                progress.say(
                    f"witness {mutant.id} {mutant.definition} {mutant.operator}: exit {code}, {spent} s, "
                    f"valid={witness[mutant.id]['valid']}"
                )
        phases["witness_files"] = round(time.perf_counter() - mark, 1)
        witness_exits = Counter(str(code) for code, _, _ in witnessed.values())
        progress.say(
            f"witness files: {len(witnessed)} in {phases['witness_files']} s, exit codes {dict(witness_exits)}"
        )
        mark = time.perf_counter()

        # 4. Cost of a rebuild, and the first control: a comment must change nothing.
        cost: dict[str, float] = {}
        files = sorted({m.file for m in mutants})
        for file in files:
            first.put(file, stage.raw[file] + "\n(* specreview: comment-only control *)\n")
            code, log, seconds = first.build(args.baseline_timeout)
            first.put(file, stage.raw[file])
            cost[file] = seconds
            controls["comment_only"][file] = "survived" if code == 0 else f"exit {code}"
            progress.say(f"comment-only edit of {file}: {controls['comment_only'][file]}, {seconds} s")
        timeouts = {file: int(max(args.min_timeout, 3 * cost[file] + 60)) for file in files}
        phases["comment_only_controls"] = round(time.perf_counter() - mark, 1)
        mark = time.perf_counter()

        # 5. Do the proofs reject it?
        todo = [m for m in mutants if witness[m.id].get("valid") is not False]
        shares = [todo[k::workers] for k in range(workers)]

        def work(share: tuple[Container, list[Mutant]]) -> list[tuple[Mutant, dict[str, Any]]]:
            container, own = share
            done = []
            for mutant in sorted(own, key=lambda m: (m.file, m.start)):
                mutated = apply(stage.raw[mutant.file], mutant)
                container.put(mutant.file, mutated)
                code, log, seconds = container.build(timeouts[mutant.file])
                container.put(mutant.file, stage.raw[mutant.file])
                outcome = read_build(log, code, stage, mutant, mutated)
                outcome["seconds"] = seconds
                done.append((mutant, outcome))
                progress.say(
                    f"rebuild {mutant.id} {mutant.file} {mutant.definition} {mutant.operator}: "
                    f"{outcome['outcome']}, {seconds} s ({container.name})"
                )
            return done

        built: dict[str, dict[str, Any]] = {}
        with concurrent.futures.ThreadPoolExecutor(workers) as pool:
            for results in pool.map(work, zip(containers, shares, strict=True)):
                for mutant, outcome in results:
                    built[mutant.id] = outcome
            finals = list(pool.map(lambda c: c.build(args.baseline_timeout), containers))
        controls["baseline_rebuilt_at_the_end"] = all(code == 0 for code, _, _ in finals)
        phases["rebuilds"] = round(time.perf_counter() - mark, 1)
        progress.say(f"rebuilds: {len(built)} in {phases['rebuilds']} s")

        rows = []
        for mutant in mutants:
            row = {k: v for k, v in asdict(mutant).items() if k not in ("start", "end")}
            row["original"], row["replacement"] = squeeze(mutant.original)[:400], squeeze(mutant.replacement)[:400]
            row["operations"] = stage.operations_of(mutant.definition)
            seen = witness[mutant.id]
            if seen.get("valid") is False:
                row["outcome"] = "invalid"
                row["reason"] = seen["reason"]
                row["witness_seconds"] = seen.get("witness_seconds", 0)
            else:
                row.update(built[mutant.id])
                row["difference"] = seen.get("difference", {"verdict": "not_computed", "reason": seen.get("reason")})
                row["refuted"] = [
                    {**ref, "concrete": stage.speaks_of_concrete_values(ref["statement"])}
                    for ref in seen.get("refuted", [])
                ]
                row["searches"] = seen.get("searches", {})
                row["not_searched"] = seen.get("not_searched", [])
                row["witness_seconds"] = seen.get("witness_seconds", 0)
                if "witness_file_exit" in seen:
                    row["witness_file_exit"] = seen["witness_file_exit"]
            rows.append(row)
        for wanted in stage.rules.get("must_be_killed", []):
            match = [
                r
                for r in rows
                if r["definition"] == wanted["definition"]
                and r["operator"] == wanted["operator"]
                and r["replacement"] == wanted["replacement"]
            ]
            controls["must_be_killed"].append(
                {**wanted, "outcome": match[0]["outcome"] if match else "not in this run"}
            )
        status = sh(["git", "-C", str(root), "status", "--short", "--", stage_name])
        controls["stage_directory_untouched"] = status.returncode == 0 and not status.stdout.strip()
        report = {
            "note": "Generated by tools/specreview/mutate.py run. One run in one image; see `controls` before reading any count.",
            "stage": stage_name,
            "partial": partial,
            **{k: v for k, v in stage.plan().items() if k != "stage"},
            "tool": tool_digests(root, stage),
            "image": {"name": args.image, "id": image_id},
            "run": {
                "date": datetime.date.today().isoformat(),
                "workers": workers,
                "seconds": round(time.perf_counter() - began),
                "phase_seconds": phases,
                "build_jobs_per_container": jobs,
                "rebuild_seconds_after_a_comment_only_edit": cost,
                "rebuild_timeout_seconds": timeouts,
                "rebuild_seconds": spread_of([r["seconds"] for r in rows if "seconds" in r]),
                "witness_timeout_seconds": args.witness_timeout,
                "copy_timeout_seconds": args.copy_timeout,
                "generated_file_memory_limit_kb": FILE_MEMORY_KB,
                "witness_files_at_once": witness_jobs,
                "docker_host_memory_bytes": host_memory,
                "witness_file_exit_codes": dict(sorted(witness_exits.items())),
                "witness_seconds": spread_of([float(seconds) for _, _, seconds in witnessed.values()]),
            },
            "operators": OPERATORS,
            "controls": controls,
            # With the exit code of the file that restates each: 1 is a statement Rocq refused, 124 its limit of time.
            "definitions_not_restatable": {
                name: f"exit {copies[f'C_{name}.v'][0]} after {copies[f'C_{name}.v'][2]} s"
                for name, ok in sorted(restatable.items())
                if not ok
            },
            "totals": totals_of(rows),
            "by_operation": by_operation(stage, rows, identity),
            "mutants": rows,
        }
    finally:
        for container in containers:
            container.remove()
        progress.say("containers removed")
        progress.close()
    problems = control_problems(report, partial)
    out = Path(args.out) if args.out else root / OUTPUT_DIR / f"{stage_name}.json"
    if partial and not args.out:
        raise SystemExit("a partial run is not written to the ledger: pass --out FILE")
    if problems and not args.out:
        print("controls failed, nothing is written:")
        for problem in problems:
            print("  -", problem)
        return 2
    out.parent.mkdir(parents=True, exist_ok=True)
    ledgerlib.write_text(out, ledgerlib.dump_json(report))
    print(f"wrote {out}: {ledgerlib.dump_json(report['totals'])}")
    for problem in problems:
        print("control failed:", problem)
    return 2 if problems else 0


def control_problems(report: dict[str, Any], partial: bool) -> list[str]:
    controls = report["controls"]
    problems = [
        f"a comment-only edit of {file}: {seen}"
        for file, seen in controls["comment_only"].items()
        if seen != "survived"
    ]
    for wanted in controls["must_be_killed"]:
        if wanted["outcome"] != "killed" and not (partial and wanted["outcome"] == "not in this run"):
            problems.append(f"{wanted['definition']} := {wanted['replacement']} was not killed: {wanted['outcome']}")
    if not controls["must_be_killed"]:
        problems.append("no mutant is declared as one that must be killed")
    for name, said in controls["identity"]["not_computed"].items():
        # No answer is an outcome of that definition; an answer other than `Same` is the grid being wrong.
        if said in VERDICTS:
            problems.append(f"{name} compared with itself on the grid is {said}: the comparison is wrong")
    for key in controls["statements"]["refuted_as_proved"]:
        problems.append(f"{key} was proved and the search refutes it as it stands: the search is wrong")
    if not controls["identity"]["same_as_themselves_on_the_grid"]:
        problems.append("no definition could be compared with itself on the grid")
    if not controls["baseline_rebuilt_at_the_end"]:
        problems.append("the unmutated stage did not rebuild at the end")
    if not controls["stage_directory_untouched"]:
        problems.append("the stage directory of the repository has uncommitted changes")
    return problems


def totals_of(rows: list[dict[str, Any]]) -> dict[str, Any]:
    outcomes = Counter(r["outcome"] for r in rows)
    counted = [r for r in rows if r["outcome"] in ("killed", "survived")]
    survivors = [r for r in rows if r["outcome"] == "survived"]
    killed = [r for r in rows if r["outcome"] == "killed"]

    return {
        "mutants": len(rows),
        "outcomes": dict(sorted(outcomes.items())),
        "counted": len(counted),
        "killed": len(killed),
        "survived": len(survivors),
        "killed_with_an_audited_statement_among_the_first_failures": sum(
            any(k["audited"] for k in r["killed_by"]) for r in killed
        ),
        "killed_only_by_closed_statements_or_unfolding_lemmas": sum(
            all(k["kill_kind"] != "statement" for k in r["killed_by"]) for r in killed
        ),
        "killed_and_refuting_an_audited_statement_on_the_grid": sum(bool(r.get("refuted")) for r in killed),
        "killed_and_refuting_a_statement_about_concrete_values_on_the_grid": sum(
            any(ref["concrete"] for ref in r.get("refuted", [])) for r in killed
        ),
        "survivors_refuting_an_audited_statement_on_the_grid": sum(bool(r.get("refuted")) for r in survivors),
        "difference_from_the_original": {
            outcome: dict(sorted(Counter(r["difference"]["verdict"] for r in rows if r["outcome"] == outcome).items()))
            for outcome in ("killed", "survived")
        },
        "survivors_unexplained": sorted(r["id"] for r in survivors if r["difference"]["verdict"] in UNEXPLAINED),
        "survivors_not_classified": sorted(r["id"] for r in survivors if r["difference"]["verdict"] not in VERDICTS),
        "mutants_with_an_operation_that_does_not_compute_in_rocq": sum(
            bool(r.get("difference", {}).get("not_compared")) for r in rows
        ),
        "witness_files_not_finished": sorted(r["id"] for r in rows if "witness_file_exit" in r),
        "statement_searches": dict(sorted(sum((Counter(r.get("searches", {})) for r in rows), Counter()).items())),
        "statements_not_searched": sorted({name for r in rows for name in r.get("not_searched", [])}),
    }


def by_operation(stage: Stage, rows: list[dict[str, Any]], identity: dict[str, str]) -> dict[str, Any]:
    """Per exported operation. `identity` is what its comparison with itself said, where one was run."""
    table = {}
    for op in stage.operations:
        own = [r for r in rows if r["definition"] == op]
        helpers = [r for r in rows if op in r["operations"] and r["definition"] != op]
        survivors = [r for r in own + helpers if r["outcome"] == "survived"]
        table[op] = {
            "compared_with_itself_on_the_grid": identity.get(op, "not run"),
            "mutants_of_its_definition": len(own),
            "mutants_of_definitions_it_uses": len(helpers),
            "killed": sum(r["outcome"] == "killed" for r in own + helpers),
            "survived": len(survivors),
            "not_counted": sum(r["outcome"] not in ("killed", "survived") for r in own + helpers),
            "least_precise_value_survives": any(r["operator"] == "top" for r in survivors if r["definition"] == op),
            "survivors_unexplained": sorted(r["id"] for r in survivors if r["difference"]["verdict"] in UNEXPLAINED),
        }
    return table


def tool_digests(root: Path, stage: Stage) -> dict[str, str]:
    files = ["tools/specreview/mutate.py", CONFIG, f"{GRID_DIR}/{GENERIC_GRID}"]
    if "grid_module" in stage.rules:
        files.append(f"{GRID_DIR}/{stage.rules['grid_module']}.v")
    return {rel: hashlib.sha256((root / rel).read_bytes().replace(b"\r\n", b"\n")).hexdigest() for rel in files}


# ---------------------------------------------------------------------------------------------
# Checking committed reports
# ---------------------------------------------------------------------------------------------


def check(root: Path, strict: bool) -> int:
    config = load_config(root)
    directory = root / OUTPUT_DIR
    reports = sorted(directory.glob("*.json")) if directory.exists() else []
    failures = []
    for path in reports:
        report = json.loads(ledgerlib.read_text(path))
        stage = Stage(root, report["stage"], config)
        plan = stage.plan()
        for key in ("source_digest", "plan_digest"):
            if report.get(key) != plan[key]:
                failures.append(f"{path.name}: {key} differs from the tracked sources; run the mutation again")
        if report.get("tool") != tool_digests(root, stage):
            failures.append(f"{path.name}: made with other versions of the tool's files; run the mutation again")
        if report.get("partial"):
            failures.append(f"{path.name}: a partial run")
        if report.get("totals") != totals_of(report["mutants"]):
            failures.append(f"{path.name}: totals do not follow from the mutants")
        failures += [f"{path.name}: control: {p}" for p in control_problems(report, False)]
        unexplained = report["totals"]["survivors_unexplained"] + report["totals"]["survivors_not_classified"]
        refuting = report["totals"]["survivors_refuting_an_audited_statement_on_the_grid"]
        if refuting:
            failures.append(
                f"{path.name}: {refuting} survivors refute a statement that was proved: the search is wrong"
            )
        if strict and unexplained:
            failures.append(
                f"{path.name}: {len(unexplained)} survivors differ from the original and no theorem rejects them"
            )
    for failure in failures:
        print(failure)
    if failures:
        return 1
    print(f"mutation reports are current: {len(reports)}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--strict", action="store_true")
    sub = parser.add_subparsers(dest="command")
    plan = sub.add_parser("plan")
    plan.add_argument("stage")
    plan.add_argument("--list", action="store_true")
    run_parser = sub.add_parser("run")
    run_parser.add_argument("stage")
    run_parser.add_argument("--image", required=True)
    run_parser.add_argument("--workers", type=int, default=4)
    run_parser.add_argument("--jobs", type=int, default=24)
    run_parser.add_argument("--only")
    run_parser.add_argument("--definition")
    run_parser.add_argument("--limit", type=int, default=0)
    run_parser.add_argument("--out")
    run_parser.add_argument("--baseline-timeout", type=int, default=1500)
    run_parser.add_argument("--min-timeout", type=int, default=120)
    run_parser.add_argument(
        "--witness-timeout", type=int, default=60, help="seconds for one generated file; one computation in it gets 20"
    )
    run_parser.add_argument(
        "--copy-timeout", type=int, default=300, help="seconds for the file that restates one definition and its users"
    )
    run_parser.add_argument("--witness-jobs", type=int, default=0, help="0: derived from the Docker host's memory")
    run_parser.add_argument("--log", help="file that receives one line per step, with timings, as the run goes")
    args = parser.parse_args()
    root = ledgerlib.REPO_ROOT
    if args.check:
        return check(root, args.strict)
    if args.command == "plan":
        stage = Stage(root, args.stage, load_config(root))
        print(ledgerlib.dump_json(stage.plan()))
        if args.list:
            for mutant in stage.mutants:
                print(
                    f"{mutant.id} {mutant.file}:{mutant.line} {mutant.definition} {mutant.operator} | "
                    f"{squeeze(mutant.original)[:50]} -> {squeeze(mutant.replacement)[:50]}"
                )
        return 0
    if args.command == "run":
        return run(root, args.stage, args)
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
