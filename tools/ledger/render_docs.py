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

import claims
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
    (
        "100.0% of 264.2k soundness-critical upstream lines verified and live (coverage dashboard)",
        "whole upstream directories were attributed to stages by hand; no phase of the plan measures verified upstream lines, so this claim is retired",
    ),
)

# Surfaces whose claims are not inventoried yet (Phase 0 gate is not met while this list is non-empty).
# The root README.md, docs/ and the stage map are inventoried: see `hand_written_surfaces`.
PENDING_SURFACES = (
    "*-verified/README.md and *-verified/TCB_AUDIT.md",
    "cil-clight-bridge, wp-why3-proofcheck, realworld-benchmark and case-study README.md files",
    "dropin-integration/**/README.md and TCB_AUDIT.md",
    "Harvester57/Frama-C-verified-fork README.md",
    "GitHub issue labels and bodies",
    "upstream report packages (../frama-c/docs/upstream/frama-c/)",
)


class Figures:
    """Every number that enters a generated block, with where it comes from."""

    def __init__(self) -> None:
        self.entries: dict[str, dict[str, Any]] = {}

    def add(self, key: str, value: int | str, source: str, formula: str, kind: str = "computed") -> str:
        """`kind` is "computed" (recomputed from committed sources by the ledger) or "relayed" (copied
        from a report that a stage's own tooling wrote; the ledger cannot recompute it)."""
        self.entries[key] = {"value": value, "source": source, "formula": formula, "kind": kind}
        return f"`{value:,}`" if isinstance(value, int) else f"`{value}`"


def _load(path: str) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(read_text(REPO_ROOT / path))
    return data


# What the stage map cannot tell a reader yet: (title, text, phase of docs/ALIGNMENT_PLAN.md).
OPEN_ITEMS = (
    (
        "Use inside Frama-C",
        "No measurement exists per operation. The patches and adapters name extracted modules, which shows where calls "
        "were added. It does not show that a call runs, or on what data.",
        "Phase 2",
    ),
    (
        "Defect evidence",
        "Catalog rows and issue labels are this project's own classification. Whether each defect reproduces from a C file "
        "on stock Frama-C, and under which options it is reachable, is not recorded.",
        "Phase 3",
    ),
    (
        "Upstream regression suites",
        "No committed aggregate of the per-layer comparison reports exists, and the classification of changed test oracles "
        "comes from hand-written lists.",
        "Phase 3",
    ),
    (
        "Model fidelity",
        "How closely each Rocq model follows the upstream OCaml it stands for is not measured. Stages range from "
        "transcriptions of an upstream function to small models of a much larger component.",
        "Phases 4 and 5",
    ),
    (
        "Specification strength",
        "Whether every exported operation has a soundness theorem, and whether those theorems would reject a wrong "
        "implementation, is not checked.",
        "Phase 5",
    ),
    (
        "Assumption audits",
        "The Print Assumptions figures are relayed from stage reports. The ledger does not run Rocq, and some reports "
        "do not match the committed sources.",
        "Phase 6",
    ),
)


def render_dashboard(
    registry: list[dict[str, Any]], stages: dict[str, dict[str, Any]], summary: dict[str, Any], fig: Figures
) -> str:
    """The data element of docs/verification_map.html: strict JSON, built only from registered figures."""

    def value(key: str) -> Any:
        return fig.entries[key]["value"]

    by_pillar: dict[str, list[dict[str, Any]]] = {}
    for s in registry:
        st = stages[s["dir"]]
        kinds = st["statements"]["by_kind"]
        entry = {
            "number": s["number"],
            "core": s["core"],
            "scope": s["scope"],
            "roots": st["operations"]["roots"],
            "upstream_models": st["operations"]["upstream_model_roots"],
            "theorems": kinds.get("Theorem", 0),
            "lemmas": kinds.get("Lemma", 0),
            "other_kinds": st["statements"]["total"] - kinds.get("Theorem", 0) - kinds.get("Lemma", 0),
            "catalog_rows": summary["catalog"]["rows_by_core"].get(s["core"], 0),
            "named_by_dropin": bool(st["dropin"]["files_naming_a_module"]),
            "dropin_layers": len(st["dropin"]["layers"]),
            "report_matches_sources": not st["relayed_audit"]["files_differing_from_sources"],
            "readme": f"../{s['dir']}/README.md",
            "audit": f"../{st['audit_document']}",
        }
        fig.entries[f"dashboard.stage.{s['dir']}"] = {
            "value": {k: v for k, v in entry.items() if isinstance(v, int) and not isinstance(v, bool)},
            "source": f"ledger/stages/{s['dir']}.json and ledger/summary.json",
            "formula": "operations, statements.by_kind, catalog.rows_by_core, dropin.layers",
            "kind": "computed",
        }
        by_pillar.setdefault(s["pillar"], []).append(entry)
    pillars = [
        {"name": name, "stages": entries}
        for name, entries in sorted(by_pillar.items(), key=lambda kv: min(e["number"] for e in kv[1]))
    ]

    github = None
    if summary["github_issues"]["present"]:
        github = {
            "issues": value("github.issues"),
            "soundness_label": value("github.label.soundness"),
            "snapshot_date": value("github.snapshot_date"),
        }
    data = {
        "context": "Frama-C `35.0~~dev`, Rocq `9.2`",
        "summary": {
            "stages": value("stages"),
            "roots": value("operations.roots"),
            "stage_operations": value("operations.stage_operation_roots"),
            "upstream_models": value("operations.upstream_model_roots"),
            "statements": value("statements.total"),
            "theorems": value("statements.theorems"),
            "lemmas": value("statements.lemmas"),
            "other_kinds": value("statements.other_kinds"),
            "no_quantifier_or_binder": value("statements.no_quantifier_or_binder"),
            "admitted": value("statements.admitted"),
            "axiom_like": value("statements.axiom_like"),
            "hypothesis_commands": value("statements.hypothesis_commands"),
            "variable_commands": value("statements.variable_commands"),
            "context_commands": value("statements.context_commands"),
            "catalog_rows": value("catalog.rows"),
            "catalog_rows_citing_no_issue": value("catalog.rows_citing_no_issue"),
            "github": github,
            "patch_layers": value("integration.patch_layers"),
            "patch_files": value("integration.patch_files"),
            "stages_named_by_dropin_sources": value("integration.stages_named_by_dropin_sources"),
        },
        "pillars": pillars,
        "open": [{"title": title, "text": text, "plan": plan} for title, text, plan in OPEN_ITEMS],
        "withdrawn": [{"claim": claim, "reason": reason} for claim, reason in WITHDRAWN],
    }
    payload = json.dumps(data, indent=1, ensure_ascii=True).replace("<", "\\u003c")
    return f'<script type="application/json" id="ledger-data">\n{payload}\n</script>'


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
    named = fig.add(
        "integration.stages_named_by_dropin_sources",
        integ["stages_named_by_dropin_sources"],
        "dropin-integration/",
        "stages with an extracted module named in an added patch line or in a tracked .ml/.mli file, tests excluded",
    )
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
            f"In [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork), {layers} patch layers add calls to the "
            "extracted code to Frama-C; which operations then run on live data is not measured yet. "
            "Every figure in this block is recomputed from files committed in this repository by "
            "[`./tools/ledger/render_docs.py`](./tools/ledger/render_docs.py); a figure that no committed file reproduces is not printed.",
            "",
            "| Metric | Value | Computed from |",
            "| :--- | :--- | :--- |",
            f"| **Verified stages** | {n_stages} | [`./ledger/stages.toml`](./ledger/stages.toml) ([index](#verified-stages-{summary['stages']})) |",
            f"| **Exported operations** | {roots} extraction roots: {own} stage operations + {upstream} models of upstream behaviour (name contains `upstream` or `buggy`) | `Extraction` command of each stage's `rocq/Extract.v` |",
            f"| **Use inside Frama-C** | Not measured per operation yet. {layers} patch layers ({patches} patch files) add calls to extracted code, and the drop-in sources name an extracted module of {named} of the {n_stages} stages; which operations run on live data is unknown until coverage is measured | [Drop-In Integration](./dropin-integration/README.md) and the [Verified Fork](https://github.com/Harvester57/Frama-C-verified-fork) |",
            f"| **Proved statements** | {total} in the stage directories: {theorems} Theorems + {lemmas} Lemmas + {others} Corollaries, Examples and Remarks. {closed} ({closed_pct}) have no quantifier or binder in their statement | Stage `.v` sources ([TCB](./docs/TCB_AND_BRIDGES.md)) |",
            f"| **Proof hygiene** | {admitted} `Admitted` and {axioms} `Axiom`/`Parameter`/`Conjecture` commands in {v_lines} lines of `.v`. "
            f"{hyps} `Hypothesis`, {variables} `Variable` and {contexts} `Context` commands introduce section-scoped assumptions, which become premises of the theorems that use them; they are not reviewed yet | Stage `.v` sources |",
            f"| **Defect reports** | {rows} catalog rows citing {issues_cited} distinct issues; {gh_headline}. Classes are this project's own labels; evidence per defect is not computed yet | [Defect Catalog](./docs/DEFECT_CATALOG.md) |",
            "| **Upstream regression suites** | No committed aggregate. Per-layer comparison reports are in `dropin-integration/` | [Drop-In Integration](./dropin-integration/README.md) |",
            "",
            f"Claims printed at tag `{BASELINE_TAG}` and withdrawn here until a committed file reproduces them: "
            + "; ".join(f'"{claim}"' for claim, _ in WITHDRAWN)
            + ". The plan that restores or retires each one is [`./docs/ALIGNMENT_PLAN.md`](./docs/ALIGNMENT_PLAN.md).",
        ]
    )

    pillars = sorted(
        {s["pillar"] for s in registry}, key=lambda p: min(s["number"] for s in registry if s["pillar"] == p)
    )
    index: list[str] = [
        f"## Verified Stages ({summary['stages']})",
        "",
        "| Pillar | Stages | Cores |",
        "| :--- | ---: | :--- |",
        *(
            "| **{p}** | {n} | {cores} |".format(
                p=pillar,
                n=fig.add(
                    f"pillar.{pillar}",
                    sum(1 for s in registry if s["pillar"] == pillar),
                    "ledger/stages.toml",
                    "stages registered under this pillar",
                ),
                cores=", ".join(f"`{s['core']}`" for s in registry if s["pillar"] == pillar),
            )
            for pillar in pillars
        ),
        "",
        "<details>",
        f"<summary>Full index of the {summary['stages']} stages (operations, proved statements, catalog rows and per-stage documents)</summary>",
        "",
        "Ops: extraction roots, with models of upstream behaviour in parentheses. Statements: Theorems + Lemmas (+ other kinds). "
        "Catalog rows: rows of the defect catalog that name the core. Whether an operation runs inside Frama-C is not measured yet for any stage.",
        "",
    ]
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
                "kind": "computed",
            }
        index.append("")
    index.append("</details>")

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
            "See [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md) for the complete catalog and [`./docs/verification_map.html`](./docs/verification_map.html) for an interactive map of the stages.",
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

    # ---- docs/TCB_AND_BRIDGES.md: assumption audits (relayed from the stage reports) and shims (computed)
    ra = summary["relayed_audit"]
    relayed_formula = "copied from the report written by the stage's verify.sh; not recomputed by the ledger"
    most_shared = {g["name"]: g["sha256"] for g in reversed(summary["shims"])}

    def relayed_cell(value: int | None) -> str:
        return "n/r" if value is None else f"{value:,}"

    audit_rows: list[str] = []
    for s in registry:
        st = stages[s["dir"]]
        a = st["relayed_audit"]
        shim_lines = sum(sh["lines"] for sh in st["shims"])
        own_shims = [
            sh["path"].rsplit("/", 1)[-1]
            for sh in st["shims"]
            if most_shared[sh["path"].rsplit("/", 1)[-1]] != sh["sha256"]
        ]
        differing = a["files_differing_from_sources"]
        fresh = "same" if not differing else f"differs in {differing} file{'s' if differing > 1 else ''}"
        cells = [
            relayed_cell(a[k])
            for k in (
                "theorems_reported",
                "audited",
                "closed",
                "stdlib_reals_only",
                "stdlib_reals_and_compcert",
                "unexpected",
            )
        ]
        shim_cell = f"{shim_lines:,}" + (f" (own `{'`, `'.join(own_shims)}`)" if own_shims else "")
        doc = st["audit_document"]
        audit_rows.append(
            f"| {s['number']} | **`{s['core']}`** | [`../{doc}`](../{doc}) | {' | '.join(cells)} | {fresh} | {shim_cell} |"
        )
        fig.entries[f"audit.{s['dir']}"] = {
            "value": {
                "theorems": cells[0],
                "audited": cells[1],
                "closed": cells[2],
                "reals_only": cells[3],
                "reals_and_compcert": cells[4],
                "unexpected": cells[5],
            },
            "source": a["path"],
            "formula": relayed_formula,
            "kind": "relayed",
        }
        fig.entries[f"audit_check.{s['dir']}"] = {
            "value": {"files_differing": differing, "shim_lines": f"{shim_lines:,}"},
            "source": f"{s['dir']}/**/*.v, {a['path']} and {s['dir']}/rocq/*shim*",
            "formula": "files whose Theorem or Lemma count in the report is not the scanner's; lines of the tracked shim files",
            "kind": "computed",
        }
    totals = [
        fig.add(f"audit.total.{k}", ra[k], "*/rocq/rocq_report.json", "sum of the relayed column", kind="relayed")
        for k in (
            "theorems_reported",
            "audited",
            "closed",
            "stdlib_reals_only",
            "stdlib_reals_and_compcert",
            "unexpected",
        )
    ]
    n_differ = fig.add(
        "audit.reports_differing_from_sources",
        len(ra["stages_whose_report_differs_from_sources"]),
        src_sum,
        "stages with at least one file whose reported Theorem or Lemma count is not the scanner's",
    )
    audited_below = fig.add(
        "audit.stages_auditing_fewer_than_reported",
        sum(1 for d in stages.values() if d["relayed_audit"]["audited"] < d["relayed_audit"]["theorems_reported"]),
        "ledger/stages/*.json",
        "stages whose relayed `audited` is below their relayed theorem count",
    )
    audited_above = fig.add(
        "audit.stages_auditing_more_than_reported",
        sum(1 for d in stages.values() if d["relayed_audit"]["audited"] > d["relayed_audit"]["theorems_reported"]),
        "ledger/stages/*.json",
        "stages whose relayed `audited` is above their relayed theorem count",
    )
    not_summing = fig.add(
        "audit.stages_whose_classes_do_not_sum",
        len(ra["stages_whose_classes_do_not_sum"]),
        src_sum,
        "stages where closed + Reals only + Reals and CompCert is not the audited count",
    )
    listing = [s for s in registry if stages[s["dir"]]["relayed_audit"]["allowed_axioms"] is not None]
    n_listing = fig.add(
        "audit.reports_listing_allowed_axioms",
        len(listing),
        "*/rocq/rocq_report.json",
        "reports with an `allowed_stdlib_reals_axioms` list",
        kind="relayed",
    )
    n_not_listing = fig.add(
        "audit.reports_listing_no_allowed_axioms",
        len(registry) - len(listing),
        "*/rocq/rocq_report.json",
        "reports without that list",
        kind="relayed",
    )
    axiom_lines: list[str] = []
    for name, count in sorted(ra["allowed_axioms"].items(), key=lambda kv: (-kv[1], kv[0])):
        who = [s["core"] for s in listing if name in stages[s["dir"]]["relayed_audit"]["allowed_axioms"]]
        who_text = f": {', '.join(f'`{c}`' for c in who)}" if len(who) <= 5 else ""
        shown = fig.add(
            f"audit.allowed_axiom.{name}",
            count,
            "*/rocq/rocq_report.json",
            "reports listing this axiom",
            kind="relayed",
        )
        axiom_lines.append(f"- `{name}`: {shown} reports{who_text}")
    shim_rows = [
        "| `{name}` | {lines} | `{digest}` | {count} |".format(
            name=g["name"],
            lines=fig.add(
                f"shim.{g['name']}.{g['sha256'][:12]}.lines", g["lines"], "*/rocq/*shim*", "lines of the file"
            ),
            digest=g["sha256"][:12],
            count=fig.add(
                f"shim.{g['name']}.{g['sha256'][:12]}.stages",
                g["stages"],
                "*/rocq/*shim*",
                "stages holding a file of this name with this SHA-256 digest (line endings normalised)",
            ),
        )
        for g in summary["shims"]
    ]
    cameleer_lines = [
        f"- [`../{path}`](../{path}) declares {fig.add('cameleer_axioms.' + path, count, path, 'lines matching `(*@ axiom <name>`')} "
        "axioms. They belong to the Cameleer/Why3 track of that stage (Track A) and no Rocq report lists them."
        for path, count in sorted(summary["cameleer_axioms"].items())
    ]
    not_named = ", ".join(f"`{core}`" for core in integ["stages_not_named_by_dropin_sources"])
    integration = (
        "- **Drop-In Integration and Verified Fork** ([`./dropin-integration/README.md`](./dropin-integration/README.md)): "
        f"{layers} patch layers ({patches} patch files) add calls to extracted code to Frama-C `35.0~~dev`. The patches and the hand-written "
        f"adapters name an extracted module of {named} of the {n_stages} stages"
        + (f" (all but {not_named})" if not_named else "")
        + ". That is a fact about their text: which operations run on live data, and which tracked issues that fixes, is not measured yet. "
        "The patched tree is published as a directly compilable fork with Docker images at "
        "[Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork)."
    )
    extra_axioms = sorted(
        name for name, count in ra["allowed_axioms"].items() if count < max(ra["allowed_axioms"].values())
    )
    tcb_summary = (
        f"- **Axiom discipline:** {admitted} `Admitted` and {axioms} `Axiom`/`Parameter`/`Conjecture` commands in the stage sources (computed). "
        f"The stages' own `Print Assumptions` reports, relayed here and not recomputed, class {totals[2]} of {totals[1]} audited statements as closed "
        f"under the global context, {totals[3]} as resting on `Stdlib.Reals` axioms only and {totals[4]} as resting on those axioms and CompCert "
        f"`Events` parameters, with {totals[5]} unexpected axioms. {n_differ} of the {n_stages} reports do not match the committed sources"
        + (f", and some stages also accept {', '.join(f'`{name}`' for name in extra_axioms)}" if extra_axioms else "")
        + ". The per-stage table is in [`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md)."
    )
    stage_audits = "\n".join(
        [
            "## 1. Per-Stage TCB Audits and Technical Reports",
            "",
            "Each row links a stage's audit document and gives its `Print Assumptions` audit. The six columns headed *Relayed* are copied from the "
            "stage's committed `rocq/rocq_report.json`, which its `verify.sh` wrote when it last ran in the proof image. The ledger does not run Rocq, "
            "so it has not recomputed them. The last two columns are computed by [`../tools/ledger/build_ledger.py`](../tools/ledger/build_ledger.py): "
            "*Report vs sources* compares the report's per-file `Theorem` and `Lemma` counts with the committed `.v` files, and *Shim lines* counts "
            "the hand-written files linked with the extracted code. `n/r` means the report does not state the figure.",
            "",
            "| # | Core | Audit document | Relayed: theorems | Relayed: audited | Relayed: closed | Relayed: `Stdlib.Reals` axioms only | Relayed: `Stdlib.Reals` + CompCert `Events` | Relayed: unexpected axioms | Report vs sources | Shim lines |",
            "| :-: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- | :--- |",
            *audit_rows,
            f"| | **Sum** | | {' | '.join(totals)} | {n_differ} reports differ | |",
            "",
            "How to read the relayed columns:",
            "",
            f"- *Audited* is the number of statements the stage passed to `Print Assumptions`. It is below the stage's theorem count in {audited_below} "
            f"of the stages and above it in {audited_above}, so an audit does not cover exactly the statements introduced by `Theorem`.",
            f"- *Closed*, *`Stdlib.Reals` axioms only* and *`Stdlib.Reals` + CompCert `Events`* partition the audited statements; they fail to add up to "
            f"*Audited* in {not_summing} stages.",
            "- A report that differs from the sources was written for an earlier state of the `.v` files, or counts theorems by another rule than the "
            "ledger's scanner. Either way its relayed figures do not describe the committed files exactly.",
            "",
            f"Axioms the audits accept (relayed). {n_listing} reports list them and {n_not_listing} list none:",
            "",
            *axiom_lines,
            "",
            "Axioms outside the Rocq audits (computed):",
            "",
            *cameleer_lines,
            "",
            "Shim files (computed). A stage links the files of this name found in its `rocq/` directory:",
            "",
            "| Shim file | Lines | SHA-256, first hex digits | Stages |",
            "| :--- | ---: | :--- | ---: |",
            *shim_rows,
        ]
    )

    dashboard = render_dashboard(registry, stages, summary, fig)

    inventory = {
        "status": "partial: the root README.md, docs/ and the stage map are inventoried; the surfaces listed last are not",
        "generated_figures": dict(sorted(fig.entries.items())),
        "withdrawn_baseline_claims": [{"claim": c, "status": "unsupported", "reason": r} for c, r in WITHDRAWN],
        "markdown_not_treated_as_claims": [{"path": path, "reason": reason} for path, reason in claims.EXCLUDED],
        "surfaces_not_inventoried": list(PENDING_SURFACES),
    }
    blocks = {
        "README.md": {
            "headline": headline,
            "integration": integration,
            "stage-index": "\n".join(index),
            "defects": defects,
            "tcb-summary": tcb_summary,
        },
        "docs/DEFECT_CATALOG.md": {"catalog-header": catalog_header},
        "docs/TCB_AND_BRIDGES.md": {"stage-audits": stage_audits},
        "docs/verification_map.html": {"dashboard-data": dashboard},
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
    # Scanned after rendering, so the line numbers are those of the documents as they will be written.
    inventory["hand_written_surfaces"] = claims.scan_surfaces(REPO_ROOT, out)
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
