"""Render the generated blocks of the public documents from the committed ledger.

    python tools/ledger/render_docs.py            # rewrite the blocks and ledger/claims_inventory.json
    python tools/ledger/render_docs.py --check    # exit 1 if any block or the inventory is out of date

A block sits between `<!-- BEGIN GENERATED: <id> ... -->` and `<!-- END GENERATED: <id> -->`. Text
outside the markers is never touched. Every figure printed inside a block is registered with the
file and formula that produce it; a figure with no committed source is not printed.
"""

from __future__ import annotations

import json
import re
import sys
from typing import Any

import ledgerlib
from ledgerlib import REPO_ROOT, read_text

INVENTORY_PATH = "ledger/claims_inventory.json"
BASELINE_TAG = "baseline-2026-12"

# Claims printed at the baseline tag that no committed file reproduces. They are withdrawn from the
# generated blocks until a later phase of docs/ALIGNMENT_PLAN.md computes them.
WITHDRAWN = (
    (
        "3,955 exported operations (3,409 verified + 546 upstream models)",
        "hand-summed per-stage figures; replaced by extraction roots",
    ),
    ("15,982 machine-checked statements", "replaced by a keyword census of the stage sources"),
    ("463 confirmed live defects", "no per-defect evidence record; Phase 3"),
    (
        "48 extracted cores wired live, eliminating 438 GitHub issues",
        "no per-operation liveness measurement and no issue-to-fix list; Phases 2 and 3",
    ),
    (
        "3,041 / 3,313 upstream ptests byte-identical (+218 soundness fixes, +54 precision)",
        "no committed aggregate; categories come from hand-written allowlists; Phase 3",
    ),
)

# Surfaces whose claims are not inventoried yet (Phase 0 gate is not met while this list is non-empty).
PENDING_SURFACES = (
    "README.md outside the generated blocks",
    "*-verified/README.md and *-verified/TCB_AUDIT.md",
    "docs/TCB_AND_BRIDGES.md",
    "docs/verification_map.html",
    "docs/DEFECT_CATALOG.md table rows",
    "dropin-integration/**/README.md and TCB_AUDIT.md",
    "Harvester57/Frama-C-verified-fork README.md",
    "GitHub issue labels and bodies",
    "upstream report packages (../frama-c/docs/upstream/frama-c/)",
)


class Figures:
    """Every number that enters a generated block, with where it comes from."""

    def __init__(self) -> None:
        self.entries: dict[str, dict[str, Any]] = {}

    def add(self, key: str, value: int | str, source: str, formula: str) -> str:
        self.entries[key] = {"value": value, "source": source, "formula": formula}
        return f"`{value:,}`" if isinstance(value, int) else f"`{value}`"


def _load(path: str) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(read_text(REPO_ROOT / path))
    return data


def render_blocks() -> tuple[dict[str, dict[str, str]], dict[str, Any]]:
    """Returns ({document path: {block id: text}}, claims inventory)."""
    registry = ledgerlib.load_registry()
    summary = _load("ledger/summary.json")
    stages = {s["dir"]: _load(f"ledger/stages/{s['dir']}.json") for s in registry}
    fig = Figures()
    ops, stm, cat, gh, integ = (
        summary[k] for k in ("operations", "statements", "catalog", "github_issues", "integration")
    )
    src_sum = "ledger/summary.json"

    n_stages = fig.add("stages", summary["stages"], "ledger/stages.toml", "number of [[stage]] entries")
    roots = fig.add(
        "operations.roots", ops["roots"], "*/rocq/Extract.v", "identifiers named in each stage's Extraction command"
    )
    upstream = fig.add(
        "operations.upstream_model_roots",
        ops["upstream_model_roots"],
        "*/rocq/Extract.v",
        "roots whose name contains `upstream` or `buggy`",
    )
    own = fig.add(
        "operations.stage_operation_roots",
        ops["roots"] - ops["upstream_model_roots"],
        "*/rocq/Extract.v",
        "roots minus upstream-model roots",
    )
    layers = fig.add(
        "integration.patch_layers",
        integ["patch_layers"],
        "dropin-integration/",
        "directories holding at least one tracked .patch file",
    )
    patches = fig.add("integration.patch_files", integ["patch_files"], "dropin-integration/", "tracked .patch files")
    total = fig.add(
        "statements.total",
        stm["total"],
        "*-verified/**/*.v",
        "Theorem, Lemma, Corollary, Fact, Remark, Proposition and Example statements with a terminated proof",
    )
    theorems = fig.add(
        "statements.theorems",
        stm["by_kind"].get("Theorem", 0),
        "*-verified/**/*.v",
        "statements introduced by `Theorem`",
    )
    lemmas = fig.add(
        "statements.lemmas", stm["by_kind"].get("Lemma", 0), "*-verified/**/*.v", "statements introduced by `Lemma`"
    )
    others = fig.add(
        "statements.other_kinds",
        stm["total"] - stm["by_kind"].get("Theorem", 0) - stm["by_kind"].get("Lemma", 0),
        "*-verified/**/*.v",
        "total minus Theorems and Lemmas",
    )
    closed = fig.add(
        "statements.no_quantifier_or_binder",
        stm["no_quantifier_or_binder"],
        "*-verified/**/*.v",
        "statements with no `forall` and nothing bound before the colon (text heuristic)",
    )
    closed_pct = fig.add(
        "statements.no_quantifier_or_binder_percent",
        f"{100 * stm['no_quantifier_or_binder'] / stm['total']:.1f}%",
        src_sum,
        "no_quantifier_or_binder / total",
    )
    admitted = fig.add(
        "statements.admitted", stm["admitted"], "*-verified/**/*.v", "occurrences of `Admitted.` outside comments"
    )
    axioms = fig.add(
        "statements.axiom_like",
        sum(stm["axiom_like"].values()),
        "*-verified/**/*.v",
        "`Axiom`, `Parameter` and `Conjecture` commands outside comments",
    )
    v_lines = fig.add(
        "statements.lines",
        stm["lines"],
        "*-verified/**/*.v",
        "lines of the tracked .v files under the stage directories",
    )
    sec = stm["section_assumptions"]
    hyps = fig.add(
        "statements.hypothesis_commands",
        sec["Hypothesis"],
        "*-verified/**/*.v",
        "`Hypothesis`/`Hypotheses` commands outside comments",
    )
    variables = fig.add(
        "statements.variable_commands",
        sec["Variable"],
        "*-verified/**/*.v",
        "`Variable`/`Variables` commands outside comments",
    )
    contexts = fig.add(
        "statements.context_commands", sec["Context"], "*-verified/**/*.v", "`Context` commands outside comments"
    )
    rows = fig.add("catalog.rows", cat["rows"], cat["path"], "data rows of the catalog table")
    rows_no_issue = fig.add(
        "catalog.rows_citing_no_issue", cat["rows_citing_no_issue"], cat["path"], "rows containing no `#<number>`"
    )
    rows_issue = fig.add(
        "catalog.rows_citing_an_issue", cat["rows_citing_an_issue"], cat["path"], "rows containing `#<number>`"
    )
    issues_cited = fig.add(
        "catalog.distinct_issues_cited", cat["distinct_issues_cited"], cat["path"], "distinct `#<number>` references"
    )

    if gh["present"]:
        snap = gh["path"]
        gh_total = fig.add("github.issues", gh["issues"], snap, "issues in the snapshot")
        gh_open = fig.add("github.open", gh["by_state"].get("open", 0), snap, "issues whose state is open")
        gh_sound = fig.add(
            "github.label.soundness", gh["by_label"].get("soundness", 0), snap, "issues labelled `soundness`"
        )
        gh_filed = fig.add(
            "github.label.upstream-filed",
            gh["by_label"].get("upstream-filed", 0),
            snap,
            "issues labelled `upstream-filed`",
        )
        gh_drafted = fig.add(
            "github.label.upstream-drafted",
            gh["by_label"].get("upstream-drafted", 0),
            snap,
            "issues labelled `upstream-drafted`",
        )
        gh_date = fig.add("github.snapshot_date", gh["snapshot_date"], snap, "snapshot_date field")
        gh_uncited = fig.add(
            "github.issues_cited_by_no_row",
            cat["snapshot_issues_cited_by_no_row"],
            snap,
            "snapshot issues whose number appears in no catalog row",
        )
        gh_headline = f"{gh_total} GitHub issues ({gh_open} open), {gh_sound} labelled `soundness` (snapshot {gh_date})"
        gh_sentence = (
            f"On GitHub (`Harvester57/Frama-C-verification`, snapshot {gh_date}) there are {gh_total} issues, {gh_open} of them open: "
            f"{gh_sound} labelled `soundness`, {gh_filed} `upstream-filed` and {gh_drafted} `upstream-drafted`. "
            f"{gh_uncited} of these issues are cited by no catalog row."
        )
    else:
        gh_headline = "no GitHub issue snapshot committed"
        gh_sentence = "No GitHub issue snapshot is committed."

    headline = "\n".join(
        [
            f"Rocq `9.2` models of [Frama-C](https://frama-c.com/) (`34.0~beta` / `35.0~~dev`) components in **{summary['stages']} staged theories**: "
            "proved against their own specifications, extracted to OCaml and compared with live Frama-C by differential tests. "
            f"{layers} patch layers call extracted code from [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork); "
            "which stages and operations that covers is not measured yet. "
            "Every figure in this block is recomputed from files committed in this repository by "
            "[`./tools/ledger/render_docs.py`](./tools/ledger/render_docs.py); a figure that no committed file reproduces is not printed.",
            "",
            "| Metric | Value | Computed from |",
            "| :--- | :--- | :--- |",
            f"| **Verified stages** | {n_stages} | [`./ledger/stages.toml`](./ledger/stages.toml) ([index](#verified-stages-50)) |",
            f"| **Exported operations** | {roots} extraction roots: {own} stage operations + {upstream} models of upstream behaviour (name contains `upstream` or `buggy`) | `Extraction` command of each stage's `rocq/Extract.v` |",
            f"| **Use inside Frama-C** | Not measured per operation yet. {layers} patch layers ({patches} patch files) call extracted code from Frama-C; which operations run on live data is unknown until coverage is measured | [Drop-In Integration](./dropin-integration/README.md) and the [Verified Fork](https://github.com/Harvester57/Frama-C-verified-fork) |",
            f"| **Proved statements** | {total} in the stage directories: {theorems} Theorems + {lemmas} Lemmas + {others} Corollaries, Examples and Remarks. {closed} ({closed_pct}) have no quantifier or binder in their statement | Stage `.v` sources ([TCB](./docs/TCB_AND_BRIDGES.md)) |",
            f"| **Proof hygiene** | {admitted} `Admitted` and {axioms} `Axiom`/`Parameter`/`Conjecture` commands in {v_lines} lines of `.v`. "
            f"{hyps} `Hypothesis`, {variables} `Variable` and {contexts} `Context` commands introduce section-scoped assumptions, which become premises of the theorems that use them; they are not reviewed yet | Stage `.v` sources |",
            f"| **Defect reports** | {rows} catalog rows citing {issues_cited} distinct issues; {gh_headline}. Classes are this project's own labels; evidence per defect is not computed yet | [Defect Catalog](./docs/DEFECT_CATALOG.md) |",
            "| **Upstream regression suites** | No committed aggregate. Per-layer comparison reports are in `dropin-integration/` | [Coverage Map](./docs/verification_map.html) |",
            "",
            f"Claims printed at tag `{BASELINE_TAG}` and withdrawn here until a committed file reproduces them: "
            + "; ".join(f'"{claim}"' for claim, _ in WITHDRAWN)
            + ". The plan that restores or retires each one is [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md).",
        ]
    )

    index: list[str] = [
        "Ops: extraction roots, with models of upstream behaviour in parentheses. Statements: Theorems + Lemmas (+ other kinds). "
        "Catalog rows: rows of the defect catalog that name the core. Whether an operation runs inside Frama-C is not measured yet for any stage.",
        "",
    ]
    pillars = sorted(
        {s["pillar"] for s in registry}, key=lambda p: min(s["number"] for s in registry if s["pillar"] == p)
    )
    for pillar in pillars:
        index += [
            f"### {pillar}",
            "",
            "| # | Core | Scope | Ops | Statements | Catalog rows | Links |",
            "| :-: | :--- | :--- | ---: | ---: | ---: | :--- |",
        ]
        for s in (s for s in registry if s["pillar"] == pillar):
            st = stages[s["dir"]]
            o, k = st["operations"], st["statements"]["by_kind"]
            ops_cell = f"{o['roots']} ({o['upstream_model_roots']})" if o["upstream_model_roots"] else f"{o['roots']}"
            rest = st["statements"]["total"] - k.get("Theorem", 0) - k.get("Lemma", 0)
            stm_cell = f"{k.get('Theorem', 0)} + {k.get('Lemma', 0)}" + (f" + {rest}" if rest else "")
            index.append(
                f"| {s['number']} | **`{s['core']}`** | {s['scope']} | {ops_cell} | {stm_cell} | {cat['rows_by_core'].get(s['core'], 0)} | {s['links']} |"
            )
            fig.entries[f"stage.{s['dir']}"] = {
                "value": {"ops": ops_cell, "statements": stm_cell},
                "source": f"ledger/stages/{s['dir']}.json",
                "formula": "operations.roots, operations.upstream_model_roots, statements.by_kind",
            }
        index.append("")
    index.pop()

    labels = (
        ("soundness", "Soundness"),
        ("crash_or_undefined_behaviour", "Crash or undefined behaviour"),
        ("non_termination", "Non-termination"),
        ("precision_or_functional", "Precision or functional"),
        ("rejects_valid_code", "Rejects valid code"),
        ("other_label", "Other label"),
    )
    label_rows = []
    for key, title in labels:
        count = cat["rows_by_catalog_label"].get(key, 0)
        label_rows.append(
            f"| {title} | {fig.add('catalog.label.' + key, count, cat['path'], 'rows whose failure-class cell starts with this label')} |"
        )
    defects = "\n".join(
        [
            "## Reported Defects",
            "",
            f"The [defect catalog](./docs/DEFECT_CATALOG.md) has {rows} rows; {rows_issue} cite a GitHub issue ({issues_cited} distinct issues) and {rows_no_issue} cite none. {gh_sentence}",
            "",
            "These are reports, not graded evidence. The failure class is the label this project gave each row. `upstream-filed` records that a report was "
            "packaged or filed upstream and says nothing about its acceptance. Whether a defect reproduces from a C file on stock Frama-C, and under which "
            "options it is reachable, is computed in Phase 3 of [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md).",
            "",
            "| Catalog label | Rows |",
            "| :--- | ---: |",
            *label_rows,
            "",
            "See [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md) for the complete catalog and [`./docs/verification_map.html`](./docs/verification_map.html) for an interactive coverage dashboard.",
        ]
    )

    catalog_header = "\n".join(
        [
            "# Frama-C Defect Catalog",
            "",
            "Back to [repository overview](../README.md).",
            "",
            f"{rows} rows, {rows_issue} citing a GitHub issue ({issues_cited} distinct issues). Rows cover the fifty stages, drop-in integration "
            "([`../dropin-integration/`](../dropin-integration/README.md)) and `wp-why3-proofcheck` ([`../wp-why3-proofcheck/`](../wp-why3-proofcheck/README.md)). "
            "The failure class of a row is this project's own label. The evidence tier of each row (C reproducer on stock Frama-C, OCaml probe, or proof only) "
            "is not computed yet; see [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md), Phase 3.",
        ]
    )

    inventory = {
        "status": "partial: generated blocks only",
        "generated_figures": dict(sorted(fig.entries.items())),
        "withdrawn_baseline_claims": [{"claim": c, "status": "unsupported", "reason": r} for c, r in WITHDRAWN],
        "surfaces_not_inventoried": list(PENDING_SURFACES),
    }
    blocks = {
        "README.md": {"headline": headline, "stage-index": "\n".join(index), "defects": defects},
        "docs/DEFECT_CATALOG.md": {"catalog-header": catalog_header},
    }
    return blocks, inventory


_BLOCK = "(<!-- BEGIN GENERATED: {id} [^\n]*-->\n)(.*?)(<!-- END GENERATED: {id} -->)"


def apply_blocks(text: str, blocks: dict[str, str], path: str) -> str:
    for block_id, body in blocks.items():
        pattern = re.compile(_BLOCK.format(id=re.escape(block_id)), re.S)
        found = list(pattern.finditer(text))
        if len(found) != 1:
            raise SystemExit(f"{path}: expected exactly one generated block `{block_id}`")
        m = found[0]
        text = text[: m.start()] + m.group(1) + body + "\n" + m.group(3) + text[m.end() :]
    return text


def rendered_files() -> dict[str, str]:
    """Every file this tool owns a part of, with the content it should have."""
    blocks, inventory = render_blocks()
    out = {path: apply_blocks(read_text(REPO_ROOT / path), doc_blocks, path) for path, doc_blocks in blocks.items()}
    out[INVENTORY_PATH] = ledgerlib.dump_json(inventory)
    return out


def out_of_date() -> list[str]:
    return sorted(
        p for p, text in rendered_files().items() if not (REPO_ROOT / p).exists() or read_text(REPO_ROOT / p) != text
    )


def main(argv: list[str]) -> int:
    if "--check" in argv:
        stale = out_of_date()
        for path in stale:
            print(f"out of date: {path}")
        if stale:
            print("run `python tools/ledger/build_ledger.py` then `python tools/ledger/render_docs.py`")
            return 1
        print("generated documents are current")
        return 0
    for path, text in rendered_files().items():
        ledgerlib.write_text(REPO_ROOT / path, text)
        print(f"rendered {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
