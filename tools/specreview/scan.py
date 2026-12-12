"""Text-level review of what the statements of the verified stages say (alignment plan, Phase 5, step 1).

    python tools/specreview/scan.py            # write ledger/specreview/scan.json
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
  premise and that no statement of the stage concludes. This list needs no decision: it says which
  premises a positive witness (step 3 of the phase) has to show satisfiable.

A tautology, a default-True branch or a section hypothesis needs a decision, matched against
ledger/specreview/decisions.toml: `limitation` (the statement says less than its name; the reason
says what), `example` (it is an instance, not a general statement) or `no_issue` (the rule flagged
something harmless; the reason says why). A decision that matches no finding is an error; a finding
with no decision is counted as undecided. A finding goes away when the source is fixed.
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

OUTPUT = "ledger/specreview/scan.json"
DECISIONS = "ledger/specreview/decisions.toml"
RESOLUTIONS = ("example", "limitation", "no_issue")
NEEDS_DECISION = ("tautology", "default_true_branch", "section_hypothesis")

RULES = {
    "statement": "a Theorem, Lemma, Corollary, Fact, Remark, Proposition or Example with a terminated proof, "
    "as the ledger census counts them",
    "closed_statement": "no `forall` in the statement and nothing bound before its colon",
    "premises": "the statement is split at the arrows outside brackets, after its leading `forall` binders; "
    "the last part is the conclusion, and an `exists` or a negation ends the split",
    "tautology": "the conclusion is `True`; or it is `L = R` or `L <-> R` with the same text for L and R; "
    "or its text is the text of one of the statement's premises or binder types",
    "default_true_branch": "a branch `| pattern => True` of a `match` in a Definition, Fixpoint, Function or Let. "
    "Pattern classes: base (`[]`, `nil`, `O`, `0`, tuples of them), top (a constructor whose name is or ends "
    "in Top, Any, All or Unknown), wildcard (`_`, tuples of `_`), absent (`None`), constructor (any other). "
    "The definition is concluded when a statement's conclusion names it, directly or through other "
    "definitions of the stage. A decision is needed for a wildcard, absent or constructor branch of a "
    "concluded definition",
    "restated_by": "a statement depending on an assumption-like name whose conclusion has the text of the "
    "assumption's conclusion, or applies the same stage-defined name first",
    "section_assumption": "a `Hypothesis`, `Variable` or `Context` command between `Section` and `End`. A "
    "statement of the section depends on a bound name when its statement or proof names it, directly or "
    "through definitions and statements of the section that do. A `Variable` or `Context` name is called "
    "assumption-like when its type has `=`, `<>`, `<`, `>`, `/\\`, `\\/`, `<->`, `~`, `True` or `False` in "
    "it. A proof can use a hypothesis without naming it (`auto`, `eauto`, `assumption`), so the names a "
    "statement depends on by this rule are a lower bound. A decision is therefore needed for each "
    "`Hypothesis` name, and each assumption-like name, of a section in which an audited statement is stated "
    "after it, whether or not that statement names it",
    "audited": "the statement is named by a `Print Assumptions` command in a tracked file of the stage",
    "assumed_never_concluded": "a name defined in the stage by Definition, Fixpoint, Function or Inductive, "
    "which an audited statement applies as a whole premise (`name args`, with no relation or connective "
    "outside brackets), and which no statement of the stage names in its conclusion, directly or through "
    "other definitions",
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


def split_statement(statement: str) -> dict[str, Any]:
    """Binder types, premises and conclusion of `binders : type`."""
    colon = find_top(statement, ":")
    binders, body = (statement[:colon], statement[colon + 1 :]) if colon >= 0 else ("", statement)
    bound = binder_types(binders)
    premises: list[str] = []
    body = squeeze(body)
    while True:
        body = unwrap(body)
        if body.startswith("forall ") or body.startswith("forall("):
            comma = find_top(body, ",")
            if comma < 0:
                break
            bound += binder_types(body[len("forall") : comma])
            body = body[comma + 1 :].strip()
            continue
        if body.startswith(("exists ", "exists(", "exists2 ", "~")):
            break
        arrow = find_top(body, "->")
        if arrow < 0:
            break
        premises.append(unwrap(body[:arrow]))
        body = body[arrow + 2 :].strip()
    return {"binder_types": bound, "premises": premises, "conclusion": unwrap(body)}


def tautology(parts: dict[str, Any]) -> str | None:
    conclusion = parts["conclusion"]
    if conclusion == "True":
        return "conclusion_true"
    for operator in ("<->", "="):
        at = find_top(conclusion, operator)
        if at > 0 and find_top(conclusion, operator, at + len(operator)) < 0:
            left, right = unwrap(conclusion[:at]), unwrap(conclusion[at + len(operator) :])
            if left and left == right:
                return "same_text_on_both_sides"
    if conclusion in parts["premises"] or conclusion in [unwrap(t) for t in parts["binder_types"]]:
        return "conclusion_is_a_premise"
    return None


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
            names += re.findall(r"\bwith\s+([A-Za-z_][\w']*)\s*[({:]", body)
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
    if any(find_top(text, token) >= 0 for token in ("<->", "/\\", "\\/", "<>", "<=", ">=", "=", "<", ">", "~")):
        return None
    return head_of(text)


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
            st["parts"] = split_statement(st["text"])
            st["audited"] = is_audited(rel, st["name"])
        parsed[rel] = {"src": src, "statements": statements, "definitions": definitions_of(src)}

    # Which definitions a conclusion reaches, through the bodies of the stage's definitions.
    bodies: dict[str, set[str]] = {}
    for data in parsed.values():
        for d in data["definitions"]:
            used = _idents(d["body"])
            for name in d["names"]:
                bodies.setdefault(name, set()).update(used)
    concluded: set[str] = set()
    frontier = set()
    for data in parsed.values():
        for st in data["statements"]:
            frontier |= _idents(st["parts"]["conclusion"]) & bodies.keys()
    while frontier:
        concluded |= frontier
        frontier = {used for name in frontier for used in bodies[name] if used in bodies} - concluded

    closed = 0
    total = 0
    hits: list[dict[str, Any]] = []
    branch_classes: Counter[str] = Counter()
    sections_out: list[dict[str, Any]] = []
    premise_heads: dict[str, list[str]] = {}
    for rel, data in parsed.items():
        short = rel[len(stage_dir) + 1 :]
        src = data["src"]
        for st in data["statements"]:
            total += 1
            closed += int(st["closed"])
            why = tautology(st["parts"])
            if why:
                hits.append(
                    {
                        "kind": "tautology",
                        "file": short,
                        "line": st["line"],
                        "name": st["name"],
                        "why": why,
                        "audited": st["audited"],
                    }
                )
            if st["audited"]:
                for premise in st["parts"]["premises"]:
                    head = predicate_head(premise)
                    if head and head in bodies and head not in concluded:
                        premise_heads.setdefault(head, []).append(f"{Path(short).stem}.{st['name']}")
        for d in data["definitions"]:
            if d["kind"] in ("Inductive", "CoInductive"):
                continue
            role = "concluded" if any(n in concluded for n in d["names"]) else "not_concluded"
            patterns = Counter(squeeze(branch.group(1)) for branch in _BRANCH.finditer(d["body"]))
            for pattern, branches in sorted(patterns.items()):
                cls = pattern_class(pattern)
                branch_classes[f"{role}:{cls}"] += branches
                if role == "concluded" and cls in ("wildcard", "absent", "constructor"):
                    hits.append(
                        {
                            "kind": "default_true_branch",
                            "file": short,
                            "line": src.count("\n", 0, d["at"]) + 1,
                            "name": d["name"],
                            "pattern": pattern,
                            "pattern_class": cls,
                            "branches": branches,
                        }
                    )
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
                hypothesis_conclusion = split_statement(": " + a["type"])["conclusion"] if a["type"] else ""
                head = head_of(hypothesis_conclusion)

                def restates(
                    st: dict[str, Any], assumed_text: str = hypothesis_conclusion, assumed_head: str | None = head
                ) -> bool:
                    concluded_text = st["parts"]["conclusion"]
                    if not assumed_text:
                        return False
                    same_head = (
                        assumed_head is not None and assumed_head in bodies and head_of(concluded_text) == assumed_head
                    )
                    return concluded_text == assumed_text or same_head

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
        assumed_out.append(
            {
                "file": where[0],
                "line": parsed[f"{stage_dir}/{where[0]}"]["src"].count("\n", 0, where[1]["at"]) + 1,
                "name": name,
                "defined_by": where[1]["kind"],
                "audited_statements_assuming": len(set(users)),
                "first": sorted(set(users))[:3],
            }
        )
    hits.sort(key=lambda h: (h["kind"], h["file"], h["line"], h["name"], h.get("pattern", "")))
    return {
        "statements": total,
        "closed_statements": closed,
        "audited_statements_named": len(audited),
        "audited_statements_found": sum(1 for p in parsed.values() for s in p["statements"] if s["audited"]),
        "default_true_branches": dict(sorted(branch_classes.items())),
        "sections_with_assumptions": sections_out,
        "assumed_never_concluded": assumed_out,
        "hits": hits,
    }


def hit_key(stage_dir: str, hit: dict[str, Any]) -> tuple[str, str, str, str, str]:
    return (stage_dir, hit["kind"], hit["file"], hit["name"], hit.get("pattern", ""))


def load_decisions(root: Path) -> dict[tuple[str, str, str, str, str], dict[str, str]]:
    path = root / DECISIONS
    if not path.exists():
        return {}
    decisions = {}
    for entry in tomllib.loads(ledgerlib.read_text(path)).get("decision", []):
        missing = [k for k in ("stage", "kind", "file", "name", "resolution", "reason") if not entry.get(k)]
        if missing or entry.get("resolution") not in RESOLUTIONS or entry.get("kind") not in NEEDS_DECISION:
            raise SystemExit(
                f"{DECISIONS}: entry {entry.get('stage')}/{entry.get('name')}: missing {missing} or bad kind/resolution"
            )
        key = (entry["stage"], entry["kind"], entry["file"], entry["name"], entry.get("pattern", ""))
        if key in decisions:
            raise SystemExit(f"{DECISIONS}: two decisions for {key}")
        decisions[key] = {"resolution": entry["resolution"], "reason": entry["reason"]}
    return decisions


def build(root: Path = ledgerlib.REPO_ROOT) -> dict[str, Any]:
    decisions = load_decisions(root)
    used: set[tuple[str, str, str, str, str]] = set()
    stages = {}
    totals: Counter[str] = Counter()
    undecided: Counter[str] = Counter()
    decided: Counter[str] = Counter()
    for stage in ledgerlib.load_registry():
        result = scan_stage(root, stage["dir"])
        for hit in result["hits"]:
            key = hit_key(stage["dir"], hit)
            totals[hit["kind"]] += 1
            if key in decisions:
                hit["decision"] = decisions[key]
                used.add(key)
                decided[hit["kind"]] += 1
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
            "sections_with_assumptions": sum(len(s["sections_with_assumptions"]) for s in stages.values()),
            "assumed_never_concluded": sum(len(s["assumed_never_concluded"]) for s in stages.values()),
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
