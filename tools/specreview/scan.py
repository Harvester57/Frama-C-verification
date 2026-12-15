"""Text-level review of what the statements of the verified stages say (alignment plan, Phase 5, step 1).

    python tools/specreview/scan.py            # write ledger/review/scan.json
    python tools/specreview/scan.py --check    # fail when the committed file is not what the sources give
    python tools/specreview/scan.py --summary  # print the counts

The scan reads the tracked `.v` files of each stage. It does not run Rocq: every finding below is a
fact about the text, found with the rules written in RULES, and a rule can miss a case or flag a
harmless one. What it looks for:

- closed statements: no quantifier and nothing bound, so the statement is about fixed values;
- tautologies: a conclusion that is `True`, that has the same text on both sides of `=` or `<->`,
  or that repeats one of the statement's own premises;
- default-True branches: a `match` branch `=> True` in a definition that some statement concludes,
  on a pattern that is neither a structural base case nor a top element by name;
- section assumptions: `Hypothesis`, `Variable` and `Context` commands, the statements generalised
  over them when the section closes, and whether an audited statement is among them;
- assumed, never concluded: a predicate defined in the stage that audited statements take as a
  premise and that no statement of the stage establishes. The list says which premises a positive
  witness (step 3 of the phase) has to show satisfiable;
- premises about the conclusion: such a predicate whose definition names the very function the
  conclusion is about, so the statement assumes a property of what it concludes on.

A tautology, a default-True branch, a section hypothesis or a premise about the conclusion needs a
decision, matched against ledger/review/decisions.toml: `limitation` (the statement says less
than its name; the reason says what), `example` (it is an instance, not a general statement),
`no_issue` (the rule flagged something harmless; the reason says why) or `fix_pending` (the source
is to be changed, by a change this branch may not make; the decision names the `[[source_fix]]`
entry of ledger/review/followups.toml that says which). A decision that matches no finding is an
error; a finding with no decision is counted as undecided. A finding goes away when the source is
fixed, and its `fix_pending` decision and follow-up go with it.
"""

from __future__ import annotations

import argparse
import re
import sys
import tomllib
from collections import Counter
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ledger"))
import ledgerlib  # noqa: E402

OUTPUT = "ledger/review/scan.json"
DECISIONS = "ledger/review/decisions.toml"
RESOLUTIONS = ("example", "limitation", "no_issue", "fix_pending")
FOLLOWUPS = "ledger/review/followups.toml"
# What a decision rests on: the definition read, the statement that uses it read as well, or the use
# taken from a read-only review of the stage.
READ = ("definition", "definition_and_use", "definition_use_from_review")
NEEDS_DECISION = ("tautology", "default_true_branch", "section_hypothesis", "premise_about_the_conclusion")

RULES = {
    "statement": "a Theorem, Lemma, Corollary, Fact, Remark, Proposition or Example with a terminated proof, "
    "as the ledger census counts them",
    "closed_statement": "no `forall` in the statement and nothing bound before its colon",
    "clauses": "the statement is read through its `forall` binders, its arrows outside brackets, its "
    "`exists` and a leading `let ... in`; a conjunction outside brackets gives one clause per conjunct, each with the premises met "
    "before it. A clause is a list of premises and a conclusion; a negation ends the reading. A hypothesis "
    "written as a binder `(H : P x)` is compared with conclusions but is not read as a premise",
    "tautology": "a clause holds whatever the definitions are when its conclusion is `True`; or is `L = R` "
    "or `L <-> R` with the same text for L and R; or has the text of one of its premises, of a conjunct of a "
    "premise that is a plain conjunction, or of a binder type. A statement is a tautology, and needs a "
    "decision, when every one of its clauses is such; a statement with some such clauses is listed under "
    "tautological_clauses and needs none",
    "default_true_branch": "a branch `| pattern => True` of a `match` in a Definition, Fixpoint, Function or Let. "
    "Pattern classes: base (`[]`, `nil`, `O`, `0`, tuples of them), top (a constructor whose name is or ends "
    "in Top, Any, All or Unknown), wildcard (`_`, tuples of `_`), absent (`None`), constructor (any other). "
    "The definition is concluded when the conclusion of a clause names it, directly or through other "
    "definitions of the stage. A decision is needed for a wildcard, absent or constructor branch of a "
    "concluded definition; every other branch is listed with the class that cleared it",
    "restated_by": "a statement depending on an assumption-like name whose conclusion has the text of the "
    "assumption's conclusion, or applies the same stage-defined name first",
    "section_assumption": "a `Hypothesis`, `Variable` or `Context` command between `Section` and `End`. A "
    "statement of the section depends on a bound name when its statement or proof names it, directly or "
    "through definitions and statements of the section that do. A `Variable` or `Context` name is called "
    "assumption-like when its type has `=`, `<>`, `<`, `>`, `/\\`, `\\/`, `<->`, `~`, `True` or `False` in "
    "it, or applies a name the stage defines with result `Prop`. A proof can use a hypothesis without naming it (`auto`, `eauto`, `assumption`), so the names a "
    "statement depends on by this rule are a lower bound. A decision is therefore needed for each "
    "`Hypothesis` name, and each assumption-like name, of a section in which an audited statement is stated "
    "after it, whether or not that statement names it",
    "audited": "the statement is named by a `Print Assumptions` command in a tracked file of the stage",
    "established": "a name is established when it is the name a clause's conclusion applies, or one side "
    "of the relation the conclusion states, or is reached from such a name through the definitions of the "
    "stage read the same way (a definition whose body is a `match`, `fun`, `fix`, `let` or `if` passes on "
    "every name of its body)",
    "assumed_never_concluded": "a name defined in the stage by Definition, Fixpoint, Function or Inductive, "
    "which a clause of an audited statement applies as a premise or as a conjunct of one (`name args`, with "
    "no relation or connective outside brackets), and which is not established",
    "premise_about_the_conclusion": "an assumed, never concluded name, itself a Definition, Fixpoint or "
    "Function, whose body names a function (Definition, Fixpoint, Function) that the conclusion of the same "
    "clause is about: the applied name, or one side of its relation. An inductive relation taken as a "
    "premise (an evaluation judgement) is not flagged",
}

_IDENT = re.compile(r"[A-Za-z_][\w']*")
_DEF = re.compile(
    r"(?m)^[ \t]*(?:(?:Local|Global|Program|#\[[^\]]*\])\s+)*(Definition|Fixpoint|Function|Let|Inductive|CoInductive)"
    r"\s+([A-Za-z_][\w']*)"
)
_BRANCH = re.compile(r"\|\s*([^|=]+?)\s*=>\s*True\b(?=\s*(?:\||end\b|\)|\.|$))")
_SECTION = re.compile(r"(?m)^[ \t]*(Section|End)\s+([A-Za-z_][\w']*)\s*\.")
_ASSUME = re.compile(r"(?m)^[ \t]*(?:(?:Local|Global|#\[[^\]]*\])\s+)*(Hypothes[ie]s|Variables?|Context)\b")
_PRINT = re.compile(r"Print\s+Assumptions\s+([A-Za-z_][\w'.]*)")
_TOP_NAME = re.compile(r"(?:Top|Any|All|Unknown)$|^(?:top|any|all|unknown)$", re.I)
# An arrow (`->`, `=>`, `<-`) is not a comparison.
_PROPOSITIONAL = re.compile(
    r"<->|<>|/\\|\\/|<=|>=|(?<![<>:=-])=(?![>=])|(?<!<)<(?![->])|(?<![-=<])>|~|\bTrue\b|\bFalse\b"
)
_OPEN, _CLOSE = "([{", ")]}"


def squeeze(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def unwrap(text: str) -> str:
    """Remove pairs of brackets that enclose the whole text."""
    text = squeeze(text)
    while len(text) > 1 and text[0] == "(" and _matching(text, 0) == len(text) - 1:
        text = text[1:-1].strip()
    return text


def _matching(text: str, start: int) -> int:
    depth = 0
    for index in range(start, len(text)):
        if text[index] in _OPEN:
            depth += 1
        elif text[index] in _CLOSE:
            depth -= 1
            if depth == 0:
                return index
    return -1


def find_top(text: str, token: str, start: int = 0) -> int:
    """Index of `token` outside brackets and outside `match ... end`, or -1."""
    depth = 0
    index = start
    while index < len(text):
        char = text[index]
        if char in _OPEN:
            depth += 1
        elif char in _CLOSE:
            depth -= 1
        elif char.isalpha() or char == "_":
            word = _IDENT.match(text, index)
            assert word
            if word.group(0) == "match":
                depth += 1
            elif word.group(0) == "end" and depth > 0:
                depth -= 1
            index = word.end()
            continue
        elif depth == 0 and text.startswith(token, index):
            if token == "->" and index > 0 and text[index - 1] == "<":
                index += 2
                continue
            if token == "=" and (
                text[index - 1 : index] in ("<", ">", ":", "=", "!") or text[index + 1 : index + 2] in (">", "=")
            ):
                index += 1
                continue
            if token == ":" and text[index + 1 : index + 2] in ("=", ":", ">"):
                index += 2
                continue
            return index
        index += 1
    return -1


def binder_types(binders: str) -> list[str]:
    """The types written in `(x y : T)` groups of a binder list."""
    types = []
    index = 0
    while index < len(binders):
        if binders[index] in "({":
            end = _matching(binders, index)
            if end < 0:
                break
            inner = binders[index + 1 : end]
            colon = find_top(inner, ":")
            if colon >= 0:
                types.append(squeeze(inner[colon + 1 :]))
            index = end + 1
        else:
            index += 1
    return types


def split_top(text: str, token: str) -> list[str]:
    """The parts of `text` between the occurrences of `token` outside brackets."""
    parts = []
    start = 0
    while True:
        at = find_top(text, token, start)
        if at < 0:
            parts.append(text[start:].strip())
            return parts
        parts.append(text[start:at].strip())
        start = at + len(token)


_ARROWS = re.compile(r"<->|->|=>|<-|:=")
_RELATIONS = ("<>", "<=", ">=", "=", "<", ">")


def relation_at(text: str) -> tuple[int, str] | None:
    """The first relation sign outside brackets, arrows aside: its index and the sign."""
    masked = _ARROWS.sub(lambda m: "\x00" * len(m.group(0)), text)
    best: tuple[int, str] | None = None
    for sign in _RELATIONS:
        at = find_top(masked, sign)
        if at >= 0 and (best is None or at < best[0] or (at == best[0] and len(sign) > len(best[1]))):
            best = (at, sign)
    return best


def clauses_of(statement: str) -> dict[str, Any]:
    """Binder types and clauses of `binders : type`.

    A clause is a list of premises and one conclusion. The type is read through its `forall` binders,
    its arrows and its `exists`; a conjunction gives one clause per conjunct, each with the premises
    met so far, so `(A -> B) /\\ (C -> D)` has the clauses `A |- B` and `C |- D`.
    """
    colon = find_top(statement, ":")
    binders, body = (statement[:colon], statement[colon + 1 :]) if colon >= 0 else ("", statement)
    bound = binder_types(binders)
    clauses: list[dict[str, Any]] = []

    def walk(text: str, premises: list[str]) -> None:
        text = squeeze(text)
        while True:
            text = unwrap(text)
            if text.startswith(("forall ", "forall(")):
                comma = find_top(text, ",")
                if comma < 0:
                    break
                bound.extend(binder_types(text[len("forall") : comma]))
                text = text[comma + 1 :].strip()
                continue
            if text.startswith(("exists ", "exists(", "exists2 ")):
                comma = find_top(text, ",")
                if comma < 0:
                    break
                text = text[comma + 1 :].strip()
                continue
            if text.startswith("let "):
                body_at = find_top(text, " in ")
                if body_at < 0:
                    break
                text = text[body_at + len(" in ") :].strip()
                continue
            if text.startswith("~"):
                break
            arrow = find_top(text, "->")
            if arrow < 0:
                break
            premises = [*premises, unwrap(text[:arrow])]
            text = text[arrow + 2 :].strip()
        conjuncts = split_top(text, "/\\")
        if len(conjuncts) > 1:
            for conjunct in conjuncts:
                walk(conjunct, premises)
        else:
            clauses.append({"premises": premises, "conclusion": unwrap(text)})

    walk(body, [])
    return {"binder_types": bound, "clauses": clauses}


def premise_atoms(clause: dict[str, Any]) -> list[str]:
    """The premises of a clause, a plain conjunction counted as its conjuncts.

    A premise that starts with a quantifier or holds an arrow is kept whole: its conjuncts are under
    its own binders and premises, and say nothing by themselves.
    """
    atoms = []
    for premise in clause["premises"]:
        whole = premise.startswith(("forall ", "forall(", "exists ", "exists(", "fun ")) or find_top(premise, "->") >= 0
        atoms += [premise] if whole else [unwrap(atom) for atom in split_top(premise, "/\\")]
    return atoms


def conclusion_heads(conclusion: str) -> set[str]:
    """The names a conclusion establishes something about: the applied name, or the two sides of a relation."""
    text = unwrap(conclusion)
    if text.startswith("~"):
        return set()
    for connective in ("<->", "\\/"):
        sides = split_top(text, connective)
        if len(sides) > 1:
            return set().union(*(conclusion_heads(side) for side in sides))
    relation = relation_at(text)
    if relation and relation[0] > 0:
        at, sign = relation
        return {h for h in (head_of(text[:at]), head_of(text[at + len(sign) :])) if h}
    head = head_of(text)
    return {head} if head else set()


def clause_tautology(clause: dict[str, Any], bound: list[str]) -> str | None:
    """Why the clause holds whatever the definitions are, or None."""
    conclusion = clause["conclusion"]
    if conclusion == "True":
        return "conclusion_true"
    for operator in ("<->", "="):
        sides = split_top(conclusion, operator)
        if len(sides) == 2 and sides[0] and unwrap(sides[0]) == unwrap(sides[1]):
            return "same_text_on_both_sides"
    if conclusion in clause["premises"] or conclusion in premise_atoms(clause) or conclusion in bound:
        return "conclusion_is_a_premise"
    return None


def tautology(parts: dict[str, Any]) -> dict[str, Any] | None:
    """The clauses of the statement that hold whatever the definitions are, or None when there is none.

    `whole` says every clause does: then the statement is true of any function.
    """
    bound = [unwrap(t) for t in parts["binder_types"]]
    why = [clause_tautology(clause, bound) for clause in parts["clauses"]]
    found = sorted({w for w in why if w})
    if not found:
        return None
    return {"why": found, "clauses": len(why), "tautological": sum(1 for w in why if w), "whole": all(why)}


def statements_of(src: str) -> list[dict[str, Any]]:
    """As ledgerlib.scan_statements, keeping the text, the proof and the position."""
    found = []
    pos = 0
    while True:
        start = ledgerlib._START.search(src, pos)
        if not start:
            break
        end_stmt = ledgerlib._SENTENCE_END.search(src, start.end())
        if not end_stmt:
            break
        end_proof = ledgerlib._PROOF_END.search(src, end_stmt.end())
        if not end_proof:
            break
        following = ledgerlib._START.search(src, end_stmt.end())
        if following and following.start() < end_proof.start():
            pos = end_stmt.end()
            continue
        text = squeeze(src[start.end() : end_stmt.start()])
        found.append(
            {
                "kind": start.group(1),
                "name": start.group(2),
                "at": start.start(),
                "line": src.count("\n", 0, start.start()) + 1,
                "text": text,
                "proof": src[end_stmt.end() : end_proof.start()],
                "closed": not re.search(r"\bforall\b", text) and not text.partition(":")[0].strip(),
            }
        )
        pos = end_proof.end()
    return found


def definitions_of(src: str) -> list[dict[str, Any]]:
    found = []
    for start in _DEF.finditer(src):
        end = ledgerlib._SENTENCE_END.search(src, start.end())
        body = src[start.end() : end.start() if end else len(src)]
        names = [start.group(2)]
        if start.group(1) in ("Fixpoint", "Inductive", "CoInductive", "Function"):
            names += re.findall(r"(?m)^[ \t]*with\s+([A-Za-z_][\w']*)\s*[({:]", body)
        found.append(
            {"kind": start.group(1), "name": start.group(2), "names": names, "at": start.start(), "body": body}
        )
    return found


def pattern_class(pattern: str) -> str:
    parts = [p.strip().strip("()").strip() for p in unwrap(pattern).split(",")]
    heads = [p.split()[0] if p.split() else p for p in parts]
    if all(h in ("[]", "nil", "O", "0") for h in heads):
        return "base"
    if all(h == "_" for h in heads):
        return "wildcard"
    if all(_TOP_NAME.search(h) or h == "_" for h in heads):
        return "top"
    if all(h in ("None", "_") for h in heads):
        return "absent"
    return "constructor"


def sections_of(src: str) -> list[dict[str, Any]]:
    """`Section X. ... End X.` ranges, innermost included."""
    open_: list[tuple[str, int]] = []
    found = []
    for mark in _SECTION.finditer(src):
        if mark.group(1) == "Section":
            open_.append((mark.group(2), mark.end()))
        elif open_ and open_[-1][0] == mark.group(2):
            name, start = open_.pop()
            found.append({"name": name, "start": start, "end": mark.start()})
    return sorted(found, key=lambda s: s["start"])


def assumptions_of(src: str, section: dict[str, Any]) -> list[dict[str, Any]]:
    found = []
    region = src[section["start"] : section["end"]]
    for command in _ASSUME.finditer(region):
        end = ledgerlib._SENTENCE_END.search(region, command.end())
        text = squeeze(region[command.end() : end.start() if end else len(region)])
        kind = {"Hypotheses": "Hypothesis", "Variables": "Variable"}.get(command.group(1), command.group(1))
        groups: list[tuple[str, str]] = []
        if text.startswith(("(", "{", "`")):
            index = 0
            while index < len(text):
                if text[index] in "({":
                    close = _matching(text, index)
                    if close < 0:
                        break
                    inner = text[index + 1 : close]
                    colon = find_top(inner, ":")
                    groups.append((inner[:colon], inner[colon + 1 :]) if colon >= 0 else ("", inner))
                    index = close + 1
                else:
                    index += 1
        else:
            colon = find_top(text, ":")
            groups.append((text[:colon], text[colon + 1 :]) if colon >= 0 else (text, ""))
        for names, type_text in groups:
            for name in _IDENT.findall(names):
                found.append(
                    {
                        "command": kind,
                        "name": name,
                        "type": squeeze(type_text),
                        "at": section["start"] + command.start(),
                        "assumption_like": kind == "Hypothesis" or bool(_PROPOSITIONAL.search(type_text)),
                    }
                )
    return found


def _idents(text: str) -> set[str]:
    return set(_IDENT.findall(text))


def head_of(prop: str) -> str | None:
    """The first identifier of a proposition, after brackets and negations."""
    head = _IDENT.match(prop.lstrip("(~ "))
    return head.group(0) if head else None


def predicate_head(premise: str) -> str | None:
    """The applied name when the premise is `name args`, with no relation or connective outside brackets."""
    text = unwrap(premise)
    if text.startswith(("~", "forall ", "forall(", "exists ", "exists(", "fun ")) or relation_at(text):
        return None
    if any(find_top(text, t) >= 0 for t in ("->", "/\\", "\\/")):
        return None
    return head_of(text)


_PROP_SIGNATURE = re.compile(r":\s*(?:[^:]*->\s*)?Prop\s*$")


def definition_signature(definition: dict[str, Any]) -> tuple[str, str | None]:
    """The text of a definition before its `:=`, and the text after it (None when there is none)."""
    at = find_top(definition["body"], ":=")
    if at < 0:
        return squeeze(definition["body"]), None
    return squeeze(definition["body"][:at]), squeeze(definition["body"][at + 2 :])


def definition_heads(definition: dict[str, Any]) -> set[str]:
    """The names the body of a definition establishes something about, when it reads as a proposition."""
    if definition["kind"] in ("Inductive", "CoInductive"):
        return set()
    _, rhs = definition_signature(definition)
    if rhs is None:
        return set()
    if rhs.startswith(("match ", "fun ", "fix ", "let ", "if ")):
        return _idents(rhs)
    return set().union(*(conclusion_heads(c["conclusion"]) for c in clauses_of(": " + rhs)["clauses"]))


def reach(start: set[str], through: dict[str, set[str]]) -> set[str]:
    """The names reached from `start` by following `through`, among its keys."""
    reached: set[str] = set()
    frontier = {name for name in start if name in through}
    while frontier:
        reached |= frontier
        frontier = {used for name in frontier for used in through[name] if used in through} - reached
    return reached


def audited_names(root: Path, stage_dir: str) -> set[tuple[str, str]]:
    """(file stem or '', statement name) for every `Print Assumptions` of the stage's tracked files."""
    names: set[tuple[str, str]] = set()
    for rel in ledgerlib.tracked_files(root, f"{stage_dir}/*.v", f"{stage_dir}/*.sh"):
        for name in _PRINT.findall(ledgerlib.read_text(root / rel)):
            parts = name.rstrip(".").split(".")
            names.add((parts[-2] if len(parts) > 1 else "", parts[-1]))
    return names


def scan_stage(root: Path, stage_dir: str) -> dict[str, Any]:
    files = ledgerlib.tracked_files(root, f"{stage_dir}/*.v")
    audited = audited_names(root, stage_dir)
    by_name_only = {name for stem, name in audited if not stem}

    def is_audited(rel: str, name: str) -> bool:
        return (Path(rel).stem, name) in audited or name in by_name_only

    parsed: dict[str, dict[str, Any]] = {}
    for rel in files:
        src = ledgerlib.strip_comments(ledgerlib.read_text(root / rel))
        statements = statements_of(src)
        for st in statements:
            st["parts"] = clauses_of(st["text"])
            st["audited"] = is_audited(rel, st["name"])
        parsed[rel] = {"src": src, "statements": statements, "definitions": definitions_of(src)}

    # Which definitions the conclusions reach, through the definitions of the stage. `concluded` follows
    # every name of a conclusion and of a body: it says a definition has a part in some conclusion.
    # `concluded_heads` follows only the name a conclusion, or a body read as a proposition, is about:
    # it says some statement establishes the predicate.
    bodies: dict[str, set[str]] = {}
    body_heads: dict[str, set[str]] = {}
    functions: set[str] = set()
    propositions: set[str] = set()
    for data in parsed.values():
        for d in data["definitions"]:
            used = _idents(d["body"])
            heads = definition_heads(d)
            signature, _ = definition_signature(d)
            for name in d["names"]:
                bodies.setdefault(name, set()).update(used)
                body_heads.setdefault(name, set()).update(heads)
            if d["kind"] not in ("Inductive", "CoInductive"):
                functions.update(d["names"])
            if _PROP_SIGNATURE.search(signature) or (
                d["kind"] in ("Inductive", "CoInductive") and re.search(r"\bProp\b", signature)
            ):
                propositions.update(d["names"])
    conclusions = [c["conclusion"] for p in parsed.values() for st in p["statements"] for c in st["parts"]["clauses"]]
    concluded = reach({name for c in conclusions for name in _idents(c)}, bodies)
    concluded_heads = reach({name for c in conclusions for name in conclusion_heads(c)}, body_heads)

    closed = 0
    total = 0
    hits: list[dict[str, Any]] = []
    branch_classes: Counter[str] = Counter()
    sections_out: list[dict[str, Any]] = []
    premise_heads: dict[str, list[str]] = {}
    circular: dict[str, dict[str, set[str]]] = {}
    partial: list[dict[str, Any]] = []
    kind_of: dict[str, str] = {
        name: d["kind"] for data in parsed.values() for d in data["definitions"] for name in d["names"]
    }
    cleared: list[dict[str, Any]] = []
    for rel, data in parsed.items():
        short = rel[len(stage_dir) + 1 :]
        src = data["src"]
        for st in data["statements"]:
            total += 1
            closed += int(st["closed"])
            verdict = tautology(st["parts"])
            if verdict:
                finding = {
                    "file": short,
                    "line": st["line"],
                    "name": st["name"],
                    "why": verdict["why"],
                    "clauses": verdict["clauses"],
                    "tautological": verdict["tautological"],
                    "audited": st["audited"],
                }
                if verdict["whole"]:
                    hits.append({"kind": "tautology", **finding})
                else:
                    partial.append(finding)
            if st["audited"]:
                for clause in st["parts"]["clauses"]:
                    about = conclusion_heads(clause["conclusion"])
                    for premise in premise_atoms(clause):
                        head = predicate_head(premise)
                        if not head or head not in bodies or head in concluded_heads:
                            continue
                        label = f"{Path(short).stem}.{st['name']}"
                        premise_heads.setdefault(head, []).append(label)
                        shared = (bodies[head] & about & functions) - {head}
                        if shared and kind_of[head] not in ("Inductive", "CoInductive"):
                            about_it = circular.setdefault(head, {"statements": set(), "shares": set()})
                            about_it["statements"].add(label)
                            about_it["shares"] |= shared
        for d in data["definitions"]:
            if d["kind"] in ("Inductive", "CoInductive"):
                continue
            role = "concluded" if any(n in concluded for n in d["names"]) else "not_concluded"
            patterns = Counter(squeeze(branch.group(1)) for branch in _BRANCH.finditer(d["body"]))
            for pattern, branches in sorted(patterns.items()):
                cls = pattern_class(pattern)
                branch_classes[f"{role}:{cls}"] += branches
                branch = {
                    "file": short,
                    "line": src.count("\n", 0, d["at"]) + 1,
                    "name": d["name"],
                    "pattern": pattern,
                    "pattern_class": cls,
                    "branches": branches,
                }
                if role == "concluded" and cls in ("wildcard", "absent", "constructor"):
                    hits.append({"kind": "default_true_branch", **branch})
                else:
                    cleared.append({**branch, "cleared_as": "not_concluded" if role == "not_concluded" else cls})
        for section in sections_of(src):
            assumed = assumptions_of(src, section)
            if not assumed:
                continue
            inside_defs = [d for d in data["definitions"] if section["start"] <= d["at"] < section["end"]]
            inside_sts = [s for s in data["statements"] if section["start"] <= s["at"] < section["end"]]
            outside = src[: section["start"]] + src[section["end"] :]
            other_text = "".join(p["src"] for r, p in parsed.items() if r != rel)
            bound_out = []
            for a in assumed:
                a["assumption_like"] = a["assumption_like"] or head_of(a["type"]) in propositions
                dependents = {a["name"]}
                changed = True
                while changed:
                    changed = False
                    for d in inside_defs:
                        if d["name"] not in dependents and _idents(d["body"]) & dependents:
                            dependents.update(d["names"])
                            changed = True
                    for s in inside_sts:
                        if s["name"] not in dependents and (_idents(s["text"]) | _idents(s["proof"])) & dependents:
                            dependents.add(s["name"])
                            changed = True
                using = [s for s in inside_sts if s["name"] in dependents]
                assumed_texts = (
                    {c["conclusion"] for c in clauses_of(": " + a["type"])["clauses"]} if a["type"] else set()
                )
                assumed_heads = {h for text in assumed_texts for h in conclusion_heads(text)} & bodies.keys()

                def restates(
                    st: dict[str, Any], texts: set[str] = assumed_texts, heads: set[str] = assumed_heads
                ) -> bool:
                    stated = [c["conclusion"] for c in st["parts"]["clauses"]]
                    return any(text in texts or conclusion_heads(text) & heads for text in stated)

                entry = {
                    "command": a["command"],
                    "name": a["name"],
                    "type": a["type"][:400],
                    "assumption_like": a["assumption_like"],
                    "statements_depending": len(using),
                    "audited_depending": sorted(s["name"] for s in using if s["audited"]),
                    "audited_stated_after": sorted(s["name"] for s in inside_sts if s["audited"] and s["at"] > a["at"]),
                    "named_outside_the_section": sorted(
                        s["name"]
                        for s in using
                        if re.search(rf"\b{re.escape(s['name'])}\b", outside)
                        or re.search(rf"\b{re.escape(s['name'])}\b", other_text)
                    ),
                    "restated_by": sorted(s["name"] for s in using if a["assumption_like"] and restates(s)),
                }
                bound_out.append(entry)
                if a["assumption_like"] and entry["audited_stated_after"]:
                    hits.append(
                        {
                            "kind": "section_hypothesis",
                            "file": short,
                            "line": src.count("\n", 0, a["at"]) + 1,
                            "name": f"{section['name']}.{a['name']}",
                            "command": a["command"],
                            "audited_stated_after": entry["audited_stated_after"],
                            "audited_depending": entry["audited_depending"],
                            "restated_by": entry["restated_by"],
                        }
                    )
            sections_out.append(
                {"file": short, "section": section["name"], "statements": len(inside_sts), "bound": bound_out}
            )
    assumed_out = []
    for name, users in sorted(premise_heads.items()):
        where = next(
            (rel[len(stage_dir) + 1 :], d) for rel, p in parsed.items() for d in p["definitions"] if name in d["names"]
        )
        place = {
            "file": where[0],
            "line": parsed[f"{stage_dir}/{where[0]}"]["src"].count("\n", 0, where[1]["at"]) + 1,
            "name": name,
            "defined_by": where[1]["kind"],
        }
        assumed_out.append(
            {
                **place,
                "audited_statements_assuming": len(set(users)),
                "first": sorted(set(users))[:3],
                "about_the_conclusion": name in circular,
            }
        )
        if name in circular:
            hits.append(
                {
                    "kind": "premise_about_the_conclusion",
                    **place,
                    "shares": sorted(circular[name]["shares"]),
                    "audited_statements": len(circular[name]["statements"]),
                    "first": sorted(circular[name]["statements"])[:3],
                }
            )
    hits.sort(key=lambda h: (h["kind"], h["file"], h["line"], h["name"], h.get("pattern", "")))
    return {
        "statements": total,
        "closed_statements": closed,
        "audited_statements_named": len(audited),
        "audited_statements_found": sum(1 for p in parsed.values() for s in p["statements"] if s["audited"]),
        "default_true_branches": dict(sorted(branch_classes.items())),
        "default_true_branches_cleared_by_rule": sorted(
            cleared, key=lambda b: (b["file"], b["line"], b["name"], b["pattern"])
        ),
        "section_commands": dict(sorted(Counter(b["command"] for sec in sections_out for b in sec["bound"]).items())),
        "sections_with_assumptions": sections_out,
        "assumed_never_concluded": assumed_out,
        "tautological_clauses": sorted(partial, key=lambda f: (f["file"], f["line"])),
        "hits": hits,
    }


def hit_key(stage_dir: str, hit: dict[str, Any]) -> tuple[str, str, str, str, str]:
    return (stage_dir, hit["kind"], hit["file"], hit["name"], hit.get("pattern", ""))


def source_fixes(root: Path) -> dict[str, dict[str, Any]]:
    """The `[[source_fix]]` entries of the follow-ups: a change to a stage's source that the review asks for."""
    path = root / FOLLOWUPS
    if not path.exists():
        return {}
    return {entry["id"]: entry for entry in tomllib.loads(ledgerlib.read_text(path)).get("source_fix", [])}


def load_decisions(root: Path) -> dict[tuple[str, str, str, str, str], dict[str, str]]:
    path = root / DECISIONS
    if not path.exists():
        return {}
    fixes = source_fixes(root)
    decisions = {}
    for entry in tomllib.loads(ledgerlib.read_text(path)).get("decision", []):
        missing = [k for k in ("stage", "kind", "file", "name", "resolution", "read", "reason") if not entry.get(k)]
        known = (
            entry.get("resolution") in RESOLUTIONS and entry.get("kind") in NEEDS_DECISION and entry.get("read") in READ
        )
        if missing or not known:
            raise SystemExit(
                f"{DECISIONS}: entry {entry.get('stage')}/{entry.get('name')}: missing {missing} "
                "or bad kind/resolution/read"
            )
        key = (entry["stage"], entry["kind"], entry["file"], entry["name"], entry.get("pattern", ""))
        if key in decisions:
            raise SystemExit(f"{DECISIONS}: two decisions for {key}")
        decision = {"resolution": entry["resolution"], "read": entry["read"], "reason": entry["reason"]}
        if (entry["resolution"] == "fix_pending") != ("followup" in entry):
            raise SystemExit(f"{DECISIONS}: {key}: a `fix_pending` decision, and only one, names its `followup`")
        if "followup" in entry:
            fix = fixes.get(entry["followup"])
            if fix is None or (fix.get("stage"), fix.get("file"), fix.get("statement")) != key[0:1] + key[2:4]:
                raise SystemExit(f"{DECISIONS}: {key}: no `[[source_fix]]` {entry['followup']} about this statement")
            decision["followup"] = entry["followup"]
        decisions[key] = decision
    return decisions


def build(root: Path = ledgerlib.REPO_ROOT) -> dict[str, Any]:
    decisions = load_decisions(root)
    used: set[tuple[str, str, str, str, str]] = set()
    stages = {}
    totals: Counter[str] = Counter()
    undecided: Counter[str] = Counter()
    decided: Counter[str] = Counter()
    by_resolution: Counter[str] = Counter()
    by_read: Counter[str] = Counter()
    for stage in ledgerlib.load_registry():
        result = scan_stage(root, stage["dir"])
        for hit in result["hits"]:
            key = hit_key(stage["dir"], hit)
            totals[hit["kind"]] += 1
            if key in decisions:
                hit["decision"] = decisions[key]
                used.add(key)
                decided[hit["kind"]] += 1
                by_resolution[decisions[key]["resolution"]] += 1
                by_read[decisions[key]["read"]] += 1
            else:
                hit["decision"] = None
                undecided[hit["kind"]] += 1
        result["core"] = stage["core"]
        stages[stage["dir"]] = result
        totals["statements"] += result["statements"]
        totals["closed_statements"] += result["closed_statements"]
    stale = sorted(set(decisions) - used)
    if stale:
        raise SystemExit(f"{DECISIONS}: {len(stale)} decisions match no finding, first {stale[0]}")
    return {
        "note": "Generated by tools/specreview/scan.py from the tracked .v files. Text-level findings; Rocq is not run.",
        "rules": RULES,
        "totals": {
            "stages": len(stages),
            "statements": totals["statements"],
            "closed_statements": totals["closed_statements"],
            "stages_with_no_audited_statement_found": sorted(
                d for d, s in stages.items() if not s["audited_statements_found"]
            ),
            "hits": {kind: totals[kind] for kind in NEEDS_DECISION},
            "decided": {kind: decided[kind] for kind in NEEDS_DECISION},
            "undecided": {kind: undecided[kind] for kind in NEEDS_DECISION},
            "decisions_by_resolution": {resolution: by_resolution[resolution] for resolution in RESOLUTIONS},
            "decisions_by_what_was_read": {read: by_read[read] for read in READ},
            "sections_with_assumptions": sum(len(s["sections_with_assumptions"]) for s in stages.values()),
            "assumed_never_concluded": sum(len(s["assumed_never_concluded"]) for s in stages.values()),
            "statements_with_a_tautological_clause": sum(len(s["tautological_clauses"]) for s in stages.values()),
            "section_names_bound": dict(
                sorted(sum((Counter(s["section_commands"]) for s in stages.values()), Counter()).items())
            ),
            "default_true_branches": dict(
                sorted(sum((Counter(s["default_true_branches"]) for s in stages.values()), Counter()).items())
            ),
        },
        "stages": stages,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--summary", action="store_true")
    args = parser.parse_args()
    data = build()
    text = ledgerlib.dump_json(data)
    target = ledgerlib.REPO_ROOT / OUTPUT
    if args.summary:
        print(ledgerlib.dump_json(data["totals"]))
        return 0
    if args.check:
        if not target.exists() or ledgerlib.read_text(target) != text:
            print(f"{OUTPUT} is not current: run `python tools/specreview/scan.py`")
            return 1
        print("specification scan is current")
        return 0
    target.parent.mkdir(parents=True, exist_ok=True)
    ledgerlib.write_text(target, text)
    print(
        f"wrote {OUTPUT}: {sum(data['totals']['hits'].values())} findings need a decision, {sum(data['totals']['undecided'].values())} have none"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
