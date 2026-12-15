#!/usr/bin/env python3
"""Independent specification digests of the shortlist stages (alignment plan, Phase 5, step 4).

    python tools/specreview/digest.py template <stage>   # print the skeleton of <stage>/SPEC_DIGEST.md
    python tools/specreview/digest.py --check            # digests and reviews agree with each other and the tree
    python tools/specreview/digest.py --summary          # print what the reviews found

A first session that reads only the Rocq sources of a stage and the upstream OCaml they model writes
`<stage>/SPEC_DIGEST.md` from TEMPLATE. Every claim of a digest is one bullet `- [Cn] ...` that cites at
least one file and line: a file of this repository as `` `path:line` `` (or `path:first-last`), an upstream
file as `` `upstream:path:line` ``, read at the commit the digest names on its `Upstream:` line.

A second session, given the digest and the sources and nothing of the first session's reasoning, tries
to falsify each claim and writes `ledger/review/<stage>.json`: one verdict per claim and the findings it
made on the way. The digests are advisory (the plan's step 4): no class is derived from them here.

`--check` verifies what can be verified without reading prose: the sections of the template are there,
every claim cites a line that exists in the tree, the review names the digest it reviewed by digest and
gives a verdict to every claim and to no other, and its totals follow from its rows. Upstream citations
are checked against the upstream commit only when `../frama-c-verified` is present.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ledger"))
import ledgerlib  # noqa: E402

# The shortlist of the plan's Phase 4: S1 the Eva value stack, S2 the eight built-in Eva domains, S3 the
# certificate checker of cil-clight-bridge.
SHORTLIST: dict[str, tuple[str, ...]] = {
    "S1": (
        "ival-verified",
        "fval-verified",
        "offsetmap-verified",
        "cvalue-verified",
        "model-verified",
        "hptmap-verified",
    ),
    "S2": (
        "octagons-verified",
        "gauges-verified",
        "equality-verified",
        "multidim-glue-verified",
        "bitwise-offsm-verified",
        "taint-verified",
        "symbolic-locs-verified",
        "inout-sign-verified",
    ),
    "S3": ("cil-clight-bridge",),
}
DIGEST = "SPEC_DIGEST.md"
REVIEW_DIR = "ledger/review"
FORK = "../frama-c-verified"

SECTIONS = (
    "## 1. What the stage models",
    "## 2. Concretisation",
    "## 3. Well-formedness",
    "## 4. Top-level statements",
    "## 5. Fidelity to upstream",
    "## 6. Limits of what is proved",
)

TEMPLATE = """# Specification digest: `{stage}`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/{stage}.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `{stage}/` at the commit this file was added in.
Upstream: Frama-C `{upstream}` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- Upstream files and functions modelled.
- What the Rocq type of an abstract value is, constructor by constructor, against the OCaml type.
- What is left out of the model (representations, caches, hash-consing, options, modes).

## 2. Concretisation

- The predicates that relate an abstract value to concrete values, each with its definition site.
- For each constructor, what it stands for. Branches that hold of every concrete value, one by one.
- What "bottom" and "top" are, and whether the concretisation of bottom is empty.

## 3. Well-formedness

- The invariant, clause by clause.
- Which operations are proved to preserve it, and which statements assume it without a proof that the
  callers establish it.

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- Operations with no statement about their concrete values.
- Statements whose premises restrict the inputs (ranges, non-zero, alignment), with the restriction.
- Statements that assume a property of another component (section hypotheses, parameters).

## 5. Fidelity to upstream

- Where the Rocq definition is a transcription of the OCaml function, a paraphrase, or another algorithm.
- Differences in behaviour that the stage records itself (negative witnesses), by name.
- Differences seen while reading and not recorded by the stage. Each one is a candidate, not a finding:
  no claim that upstream is wrong is made here.

## 6. Limits of what is proved

- What a caller must establish that no statement of the stage establishes.
- What the extraction replaces (realised constants, extracted types), read from `Extract.v`.
- Anything in the statements that a reader would expect and that is absent.
"""

VERDICTS = ("upheld", "refuted", "imprecise", "unverifiable")
FINDING_KINDS = (
    "spec_gap",  # an operation or a case that no statement constrains
    "vacuity",  # a statement that holds whatever the operation does, or whose premises cannot all hold
    "fidelity",  # the model and the upstream function differ, and the stage does not record it
    "limitation",  # the statement is narrower than its name or than the digest says, and the stage says so
    "digest_error",  # the digest says something the sources do not
)
CLAIM = re.compile(r"^- \[(C\d+)\] (.+)$")
CITE = re.compile(r"`(upstream:)?([A-Za-z0-9_./-]+\.(?:v|ml|mli|toml|json|py|sh|c|h)):(\d+)(?:-(\d+))?`")
UPSTREAM = re.compile(r"^Upstream: Frama-C `([0-9a-f]{40})`", re.MULTILINE)


def stages() -> list[str]:
    return [stage for group in SHORTLIST.values() for stage in group]


def group_of(stage: str) -> str:
    return next(group for group, members in SHORTLIST.items() if stage in members)


def normalized(text: str) -> bytes:
    return text.replace("\r\n", "\n").encode("utf-8")


def claims_of(text: str) -> dict[str, str]:
    """Claim id -> the bullet's text, continuation lines included."""
    found: dict[str, str] = {}
    current: str | None = None
    for line in text.replace("\r\n", "\n").split("\n"):
        match = CLAIM.match(line)
        if match:
            current = match.group(1)
            if current in found:
                raise ValueError(f"claim {current} is written twice")
            found[current] = match.group(2)
        elif current and line.startswith("  ") and line.strip():
            found[current] += " " + line.strip()
        else:
            current = None
    return found


_line_counts: dict[str, int | None] = {}


def lines_in(root: Path, rel: str, upstream: str | None) -> int | None:
    """Lines of a file of the tree, or of an upstream file at `upstream`; None when it cannot be read."""
    key = f"{upstream or ''}:{rel}"
    if key not in _line_counts:
        if upstream is None:
            path = root / rel
            _line_counts[key] = len(ledgerlib.read_text(path).split("\n")) if path.is_file() else None
        else:
            done = subprocess.run(
                ["git", "-C", str(root / FORK), "show", f"{upstream}:{rel}"], capture_output=True, check=False
            )
            _line_counts[key] = len(done.stdout.split(b"\n")) if done.returncode == 0 else None
    return _line_counts[key]


def citation_problems(
    root: Path, stage: str, claims: dict[str, str], upstream: str | None, fork_present: bool, tree: bool = True
) -> list[str]:
    """The citations that do not fall inside their file: those of upstream files at the digest's commit
    (where ../frama-c-verified is present), and with `tree` those of this tree, which a later change to the
    stage can move."""
    problems = []
    for claim, body in claims.items():
        for is_upstream, rel, first, last in CITE.findall(body):
            if (is_upstream and not fork_present) or (not is_upstream and not tree):
                continue
            count = lines_in(root, rel, upstream if is_upstream else None)
            where = f"upstream:{rel}" if is_upstream else rel
            if count is None:
                problems.append(f"{stage} {claim}: {where} cannot be read")
            elif int(last or first) > count or int(first) < 1:
                problems.append(f"{stage} {claim}: {where}:{first} is outside the file ({count} lines)")
    return problems


def check_digest(
    root: Path, stage: str, fork_present: bool, tree_citations: bool = True
) -> tuple[list[str], dict[str, str], str | None]:
    """The format of a digest and its citations. With `tree_citations` false, the citations of this tree
    are left to the caller (tools/specreview/gate.py counts a digest whose citations the sources have moved
    out of their files as stale)."""
    path = root / stage / DIGEST
    if not path.exists():
        return [f"{stage}: no {DIGEST}"], {}, None
    text = ledgerlib.read_text(path)
    problems = []
    if not text.startswith(f"# Specification digest: `{stage}`\n"):
        problems.append(f"{stage}: the digest does not open with its title line")
    upstream_match = UPSTREAM.search(text)
    upstream = upstream_match.group(1) if upstream_match else None
    if upstream is None:
        problems.append(f"{stage}: no `Upstream: Frama-C <40-hex commit>` line")
    positions = [text.find("\n" + heading + "\n") for heading in SECTIONS]
    if any(p < 0 for p in positions) or positions != sorted(positions):
        problems.append(f"{stage}: the six sections of the template are not all there, in order")
    try:
        claims = claims_of(text)
    except ValueError as error:
        return [*problems, f"{stage}: {error}"], {}, upstream
    if not claims:
        problems.append(f"{stage}: no claim `- [Cn] ...`")
    for claim, body in claims.items():
        if not CITE.findall(body):
            problems.append(f"{stage} {claim}: cites no file and line")
    problems += citation_problems(root, stage, claims, upstream, fork_present, tree=tree_citations)
    return problems, claims, upstream


def totals_of(review: dict[str, Any]) -> dict[str, Any]:
    verdicts = Counter(row["verdict"] for row in review["claims"])
    kinds = Counter(row["kind"] for row in review["findings"])
    return {
        "claims": len(review["claims"]),
        "by_verdict": {verdict: verdicts[verdict] for verdict in VERDICTS},
        "findings": len(review["findings"]),
        "findings_by_kind": {kind: kinds[kind] for kind in FINDING_KINDS},
    }


def check_review(root: Path, stage: str, claims: dict[str, str]) -> list[str]:
    path = root / REVIEW_DIR / f"{stage}.json"
    if not path.exists():
        return [f"{stage}: no {REVIEW_DIR}/{stage}.json"]
    review = json.loads(ledgerlib.read_text(path))
    problems = []
    digest_bytes = normalized(ledgerlib.read_text(root / stage / DIGEST))
    if review.get("stage") != stage or review.get("group") != group_of(stage):
        problems.append(f"{stage}: the review names another stage or group")
    if review.get("digest_sha256") != hashlib.sha256(digest_bytes).hexdigest():
        problems.append(f"{stage}: the review was made of another version of the digest")
    rows = review.get("claims", [])
    ids = [row.get("id") for row in rows]
    if sorted(ids) != sorted(claims) or len(ids) != len(set(ids)):
        problems.append(f"{stage}: the review's claims are not the digest's (one verdict per claim)")
    for row in rows:
        if row.get("verdict") not in VERDICTS or not str(row.get("note", "")).strip():
            problems.append(f"{stage} {row.get('id')}: bad verdict or no note")
        if row.get("verdict") in ("refuted", "imprecise") and not row.get("evidence"):
            problems.append(f"{stage} {row.get('id')}: a refuted or imprecise claim needs evidence")
    finding_ids = [finding.get("id") for finding in review.get("findings", [])]
    if len(finding_ids) != len(set(finding_ids)):
        problems.append(f"{stage}: two findings share an id")
    for finding in review.get("findings", []):
        if finding.get("kind") not in FINDING_KINDS or not str(finding.get("summary", "")).strip():
            problems.append(f"{stage} {finding.get('id')}: bad kind or no summary")
        if not finding.get("evidence"):
            problems.append(f"{stage} {finding.get('id')}: a finding cites no evidence")
        for claim in finding.get("claims", []):
            if claim not in claims:
                problems.append(f"{stage} {finding.get('id')}: names {claim}, which the digest does not have")
    if "claims" in review and "findings" in review and review.get("totals") != totals_of(review):
        problems.append(f"{stage}: totals do not follow from the rows")
    return problems


def check(root: Path) -> int:
    fork_present = (root / FORK / ".git").exists()
    problems: list[str] = []
    for stage in stages():
        found, claims, _ = check_digest(root, stage, fork_present)
        problems += found
        if claims:
            problems += check_review(root, stage, claims)
    for path in sorted((root / REVIEW_DIR).glob("*.json")):
        name = path.stem
        if name.endswith("-verified") or name == "cil-clight-bridge":
            if name not in stages():
                problems.append(f"{path.name}: a review of a stage outside the shortlist")
    for problem in problems:
        print(problem)
    if problems:
        return 1
    note = "" if fork_present else " (upstream citations not checked: ../frama-c-verified is absent)"
    print(f"specification digests and reviews are consistent: {len(stages())} stages{note}")
    return 0


def summary(root: Path) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for stage in stages():
        path = root / REVIEW_DIR / f"{stage}.json"
        if path.exists():
            review = json.loads(ledgerlib.read_text(path))
            out[stage] = review["totals"]
        else:
            out[stage] = None
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--summary", action="store_true")
    sub = parser.add_subparsers(dest="command")
    template = sub.add_parser("template")
    template.add_argument("stage")
    template.add_argument("--upstream", default="0" * 40)
    args = parser.parse_args()
    root = ledgerlib.REPO_ROOT
    if args.check:
        return check(root)
    if args.summary:
        print(ledgerlib.dump_json(summary(root)))
        return 0
    if args.command == "template":
        if args.stage not in stages():
            raise SystemExit(f"{args.stage} is not on the shortlist")
        sys.stdout.write(TEMPLATE.format(stage=args.stage, upstream=args.upstream))
        return 0
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
