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
import ratchet
import render_defects
import render_liveness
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
        "replaced by the measured class of each operation (row Use inside Frama-C); no issue-to-fix list; Phase 3",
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

# Surfaces whose claims are not inventoried yet (the Phase 0 gate is not met while this list is non-empty).
# Every tracked Markdown file of this repository and the stage map are inventoried: see
# `hand_written_surfaces`. The three surfaces outside the repository (the fork README, the GitHub issues,
# the upstream report packages) are inventoried from a dated snapshot: see `EXTERNAL_SURFACES`.
PENDING_SURFACES: tuple[str, ...] = ()
EXTERNAL_SURFACES = "ledger/snapshots/external_surfaces.json"
SCOPE_REGISTRY = "ledger/scope.toml"
FORK_README_GENERATED = (
    "its figures sit in blocks generated from the fork's manifest and assessment lists by "
    "`verified/scripts/render_readme.py`, which the fork CI checks; the text outside them carries no figure"
)
EXTERNAL_NOTES = {
    "fork_readme": "hand-written; no figure in it is recomputed, and Phase 1 replaces its headline during the next fork sync",
    "github_issues": "labels and bodies are written by hand when an issue is filed; no label is computed before Phase 3",
    "upstream_packages": "report texts prepared for upstream Frama-C; severity and evidence are stated by hand until "
    "the Phase 3 triage",
}


_TYPE_WORDS = {"inductive": ("inductive type", "constructor"), "record": ("record", "field")}


def render_ratchet_row(fig: Figures) -> str:
    """The Class A ratchet row of the README headline, including any active waivers."""
    status = ratchet.render_summary(REPO_ROOT)
    sources = f"[`./{ratchet.BASELINE}`](./{ratchet.BASELINE}), [`./{ratchet.WAIVERS}`](./{ratchet.WAIVERS})"
    if not status.get("configured"):
        return f"| **Class A ratchet** | Not configured (`{ratchet.BASELINE}` absent) | {sources} |"
    curr_a = fig.add(
        "ratchet.class_a_current",
        status["current_class_a"],
        ratchet.BASELINE,
        "current Class A (`A1` + `A2`) operations compared against the committed ratchet watermark",
    )
    base_a = fig.add(
        "ratchet.class_a_baseline",
        status["baseline_class_a"],
        ratchet.BASELINE,
        "field `class_a_total` of the committed Class A ratchet watermark",
        kind="recorded",
    )
    active_ops = status["active_operation_waivers"]
    active_cnt = status["active_count_waivers"]
    n_active = fig.add(
        "ratchet.active_waivers",
        len(active_ops) + len(active_cnt),
        ratchet.WAIVERS,
        "active reviewed waivers applied by `tools/ledger/ratchet.py`",
        kind="recorded",
    )
    waiver_details: list[str] = []
    for w in active_ops:
        waiver_details.append(
            f"`{w['stage']}::{w['operation']}` (`{w['from_class']}` -> `{w['to_class']}`, "
            f"approved by `{w['approved_by']}` on `{w['date']}`: {w['reason']})"
        )
    for w in active_cnt:
        drop_fig = fig.add(
            f"ratchet.waiver.{w['id']}.max_drop",
            int(w["max_drop"]),
            ratchet.WAIVERS,
            f"field `max_drop` of count waiver `{w['id']}`",
            kind="recorded",
        )
        waiver_details.append(
            f"`{w['id']}` (max drop {drop_fig}, approved by `{w['approved_by']}` on `{w['date']}`: {w['reason']})"
        )
    waiver_clause = (
        f"; active waivers ({n_active}): " + "; ".join(waiver_details)
        if waiver_details
        else f"; {n_active} active waivers"
    )
    verdict = "passing" if status["passed"] else "failing"
    return (
        f"| **Class A ratchet** | Status `{verdict}`: {curr_a} Class A (`A1` + `A2`) operations against watermark "
        f"{base_a} (zero unwaived `A1`/`A2` -> `B`/`C`/`D` regressions; raw extraction roots are not ratcheted)"
        f"{waiver_clause} | {sources} |"
    )


def _source_link(path: str) -> str:
    """A link from a stage README to a Rocq source of that stage or of a sibling stage."""
    target = path if path.startswith("../") else f"./{path}"
    return f"[`{path.rsplit('/', 1)[-1]}`]({target})"


def render_scope(stage: dict[str, Any], st: dict[str, Any], live: dict[str, Any], fig: Figures) -> str:
    """The scope box of one stage README: what the Rocq model contains and what it leaves out.

    `live` is the summary of the measurements of the verified fork (`summary["liveness"]`)."""
    directory, facts, ops = stage["dir"], st["scope"], st["operations"]
    types = []
    for t in facts["types"]:
        link = _source_link(t["file"])
        if t["kind"] == "definition":
            types.append(f"`{t['name']}` (definition, {link})")
            continue
        word, part = _TYPE_WORDS[t["kind"]]
        count = fig.add(
            f"scope.{directory}.{t['file']}.{t['name']}",
            t["count"],
            f"{directory}/{t['file']}",
            f"{part}s of the declaration `{t['name']}`",
        )
        types.append(f"`{t['name']}` ({word}, {count} {part}{'' if t['count'] == 1 else 's'}, {link})")
    fig.record(
        f"scope.{directory}.sentences",
        {"statements": len(facts["bounds"]) + 1},
        SCOPE_REGISTRY,
        "the description and the statements of what the model leaves out, written by hand; the ledger checks that each "
        "declaration they name exists",
        kind="recorded",
    )
    own = fig.add(
        f"scope.{directory}.operations",
        ops["roots"] - ops["upstream_model_roots"],
        f"{directory}/rocq/Extract.v",
        "identifiers named in the `Extraction` command, minus those whose name contains `upstream` or `buggy`",
    )
    operations = f"{own} identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v)"
    if ops["upstream_model_roots"]:
        models = fig.add(
            f"scope.{directory}.upstream_models",
            ops["upstream_model_roots"],
            f"{directory}/rocq/Extract.v",
            "identifiers named in the `Extraction` command whose name contains `upstream` or `buggy`",
        )
        operations += f", and {models} more that model upstream logic (their names contain `upstream` or `buggy`)"
    lines = [
        f"> **Scope of the Rocq model.** {facts['model']}",
        ">",
        f"> **Central types:** {'; '.join(types)}.",
    ]
    if facts["bounds"]:
        lines += [">", "> **Limits of the model:**", ">"]
        for bound in facts["bounds"]:
            where = (
                f"`{bound['at']}` in {_source_link(bound['file'])}" if "at" in bound else _source_link(bound["file"])
            )
            lines.append(f"> - {bound['text']} ({where})")
    lines += [
        ">",
        f"> **Operations:** {operations}. " + render_liveness.scope_sentence(directory, ops["liveness"], live, fig),
        ">",
        f"> **Last offline replay:** {_scope_replay(directory, st.get('replay', {}), fig)} The text below this box was "
        "written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may "
        "describe an earlier run.",
        ">",
        "> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description "
        "written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name "
        "exists, not that they describe it fairly.",
    ]
    return "\n".join(lines)


def _scope_replay(directory: str, replay: dict[str, Any], fig: Figures) -> str:
    """One sentence per kind of script, from the stage's entries of the replay record."""
    src = "ledger/replay.json"
    parts = []
    for kind, name in (("proof", "the proof script"), ("differential", "the differential script")):
        entry = replay.get(kind)
        if entry is None:
            parts.append(f"{name} has no entry in [`replay.json`](../{src}).")
            continue
        key = f"scope.{directory}.replay.{kind}"
        day = fig.add(f"{key}.day", entry["taken_on"], src, "field `taken_on` of the stage's entry", kind="relayed")
        if not entry["inputs_unchanged_since"]:
            parts.append(f"the inputs of {name} changed after its replay of {day}, which therefore says nothing here.")
            continue
        version = entry.get("frama_c")
        against = (
            " against stock Frama-C "
            + fig.add(f"{key}.frama_c", version, src, "what `frama-c -version` printed in the image", kind="relayed")
            if version
            else ""
        )
        if entry["status"] == "passed":
            parts.append(f"{name} passed on {day}{against}.")
        else:
            status = fig.add(
                f"{key}.status", entry["status"], src, "field `status` of the stage's entry", kind="relayed"
            )
            parts.append(
                f"{name} did not pass on {day}{against} (status {status}); its committed report is from an earlier run "
                f"([details](../docs/TCB_AND_BRIDGES.md#replay-of-the-stage-scripts))."
            )
    return " ".join(part[0].upper() + part[1:] for part in parts)


def external_surfaces() -> dict[str, Any]:
    """The snapshot of the surfaces outside this repository, without its per-issue rows."""
    snapshot = _load(EXTERNAL_SURFACES)
    out: dict[str, Any] = {"snapshot": EXTERNAL_SURFACES, "taken_on": snapshot["taken_on"], "recorded": "counted"}
    for name, note in EXTERNAL_NOTES.items():
        surface = {key: value for key, value in snapshot[name].items() if key != "rows"}
        out[name] = dict(surface, status="unsupported", note=note)
    readme = out["fork_readme"]
    # `claims.scan` leaves generated blocks out, so these are the figures and wording typed by hand.
    if not (readme["figures"] or readme["flagged_wording"] or readme["uncommitted_changes"]):
        readme.update(status="generated blocks only", note=FORK_README_GENERATED)
    return out


class Figures:
    """Every number that enters a generated block, with where it comes from."""

    def __init__(self) -> None:
        self.entries: dict[str, dict[str, Any]] = {}

    def add(self, key: str, value: int | str, source: str, formula: str, kind: str = "computed") -> str:
        """`kind` says what stands behind the figure:
        "computed": recomputed from committed sources by the ledger on every build;
        "relayed":  copied from the committed report of a tool run that the ledger does not redo (a stage's
                    `verify.sh`, a companion's harness, the realization probe);
        "recorded": copied from a hand-written review record under `ledger/`, which the ledger checks
                    against the tree but does not derive."""
        self.entries[key] = {"value": value, "source": source, "formula": formula, "kind": kind}
        return f"`{value:,}`" if isinstance(value, int) else f"`{value}`"

    def record(self, key: str, value: dict[str, Any], source: str, formula: str, kind: str = "computed") -> None:
        """Registers the cells of one table row, which are printed without code marks."""
        self.entries[key] = {"value": value, "source": source, "formula": formula, "kind": kind}


# The reports a figure may be relayed from: the stage proof reports, the realization probe, the two
# measurements of the verified fork, and the companion reports registered in `ledgerlib.COMPANION_REPORTS`.
RELAYED_SOURCES = (
    render_liveness.COVERAGE,
    render_liveness.AUDIT,
    "*/rocq/rocq_report.json",
    "*-verified/diff/rocq_report.json",
    "ledger/extraction_probe.json",
    "ledger/replay.json",
    # The runs of the defect reproducers: the version the image's `frama-c` printed and the days of the runs.
    "ledger/reproducer_runs.json",
    *(path for reports in ledgerlib.COMPANION_REPORTS.values() for path in reports),
)

# Companion directories: (directory, title, description without figures, [(report, wording)]). A wording
# names fields of that report between braces; every registered field must be used by exactly one wording.
COMPANIONS: tuple[tuple[str, str, str, tuple[tuple[str, str], ...]], ...] = (
    (
        "cil-clight-bridge",
        "CompCert `3.18` Translation Validator (`fc-certc`)",
        "connects `frama-c-verified` to stock CompCert `3.18` (`x86_64`, `aarch64`, `riscv64`) through `CilClightBridge_core`: a "
        "`Clight -> CFG` lowering proved in Rocq (`CertifiedEvaLower*.v`) and composed with `CertifiedEvaRelChecker`, a "
        "cross-translation-unit identifier bijection, a typed extern-specification table, and fail-closed OCaml glue "
        "(`export_cil_sexp.ml`, `parse_clight.ml`, `cil_clight_validator.ml`).",
        (
            (
                "cil-clight-bridge/reports/certc_report.json",
                "status {status}; modules passed: showcase {showcase_passed} of {showcase_total}, real-world {realworld_passed} of "
                "{realworld_total}, multi-translation-unit {multitu_passed} of {multitu_total}; cross-architecture matrix "
                "{cross_arch_matrix_passed} of {cross_arch_matrix_total}; adversarial cases passed {adversarial_passed} of "
                "{adversarial_total}; functions counted as `certified_eva_functions` out of `total_functions_validated`: showcase "
                "{certified_eva_summary.certified_eva_functions} of {certified_eva_summary.total_functions_validated}, real-world "
                "{realworld_certified_eva_summary.certified_eva_functions} of {realworld_certified_eva_summary.total_functions_validated}, "
                "multi-translation-unit {multitu_certified_eva_summary.certified_eva_functions} of "
                "{multitu_certified_eva_summary.total_functions_validated}",
            ),
            (
                "cil-clight-bridge/reports/certc_corpus_rate.json",
                "corpus certification rate: overall {certified} of {total_files} ({certification_rate_pct}%, "
                "{certified_eva_certified} CertifiedEva); upstream `ptests` {ptests.certified} of {ptests.total_files} "
                "({ptests.certification_rate_pct}%, preprocess-clean denominator {ptests.preprocess_clean_total} at "
                "{ptests.preprocess_clean_rate_pct}%, {ptests.certified_eva_certified} CertifiedEva); `realworld-benchmark` "
                "{realworld_benchmark.certified} of {realworld_benchmark.total_files} targets "
                "({realworld_benchmark.total_translation_units} translation units, "
                "{realworld_benchmark.certification_rate_pct}%, {realworld_benchmark.timeouts} timeouts); "
                "CompCert-compilable real-world suite {realworld_benchmark.compcert_suite.certified} of "
                "{realworld_benchmark.compcert_suite.suite_targets_total} "
                "({realworld_benchmark.compcert_suite.certification_rate_pct_of_realworld_19}% of "
                "{realworld_benchmark.compcert_suite.denominator_total_realworld_targets}); "
                "per-TU `--compile-only` {realworld_benchmark.compcert_eligible_tus.certified_all_tus} of "
                "{realworld_benchmark.compcert_eligible_tus.compcert_eligible_total} CompCert-eligible TUs "
                "({realworld_benchmark.compcert_eligible_tus.certified_upstream_library_tus} of "
                "{realworld_benchmark.compcert_eligible_tus.upstream_library_compcert_eligible} upstream library TUs)",
            ),
        ),
    ),
    (
        "wp-why3-proofcheck",
        "Proof-Checked WP / Why3 Certification (`wp-why3-proofcheck`)",
        "Rocq realizations of the `frama_c_wp/*.mlw` Why3 background theories, a digest and AST drift gate on those theories, and "
        "replay of WP benchmark verification conditions either in Rocq or through checked CVC5 and Z3 proofs.",
        (
            (
                "wp-why3-proofcheck/rocq/rocq_report.json",
                "status {status}; `.mlw` theories covered {mlw_files_covered} of {mlw_files_total}; Why3 obligations "
                "{why3_obligations.total}; statements audited with `Print Assumptions` {audited_theorems_total}, of which "
                "{closed_under_global_context} closed under the global context and {stdlib_reals_only} resting on `Stdlib.Reals` "
                "axioms only; `Admitted` {admitted_count}",
            ),
            (
                "wp-why3-proofcheck/reports/wp_proofcheck_report.json",
                "status {status}; benchmarks certified {summary.benchmarks_certified} of {summary.benchmarks_total}; verification "
                "conditions emitted {summary.vcs_emitted_total}, replayed in Rocq {summary.vcs_rocq_replayed}, checked through an SMT "
                "proof {summary.vcs_smt_proof_checked}, uncertified {summary.vcs_uncertified}; negative cases rejected "
                "{summary.negative_cases_rejected} of {summary.negative_cases_total}",
            ),
        ),
    ),
    (
        "realworld-benchmark",
        "Real-World C Benchmark",
        "offline comparison of vanilla and verified Frama-C on open-source C codebases, per analysis profile. A ratio is the "
        "verified figure divided by the vanilla one. A property flip in the *soundness direction* is a property or alarm that only "
        "the verified build emits, or a weaker status on the verified build; the *reverse direction* is the opposite. The report "
        "counts flips and does not classify them.",
        (
            (
                "realworld-benchmark/reports/realworld_bench_v5_stagec_report.json",
                "targets {metadata.target_count}; paired runs {metadata.paired_runs_count}, skipped {metadata.skipped_runs_count}; pairs "
                "with a flip in the soundness direction, more alarms or more reachable statements on the verified build "
                "{axis1_soundness.soundness_direction_pairs} ({axis1_soundness.total_soundness_property_flips} flips); pairs with a "
                "reverse flip, fewer alarms or fewer reachable statements {axis1_soundness.reverse_direction_pairs} "
                "({axis1_soundness.total_reverse_property_flips} flips); runs ending with a "
                "non-zero exit code: vanilla {axis2_stability.vanilla_failures}, verified {axis2_stability.verified_failures}, of which "
                "{axis2_stability.verified_new_crashes} where the vanilla run succeeded; median wall-time and memory ratios over "
                "completed pairs: `core-eva-rte` {axis3_scaling.by_profile.core-eva-rte.wall_ratio_median} and "
                "{axis3_scaling.by_profile.core-eva-rte.rss_ratio_median} ({axis3_scaling.by_profile.core-eva-rte.completed_pairs} "
                "pairs), `full-domains-eva` {axis3_scaling.by_profile.full-domains-eva.wall_ratio_median} and "
                "{axis3_scaling.by_profile.full-domains-eva.rss_ratio_median} "
                "({axis3_scaling.by_profile.full-domains-eva.completed_pairs} pairs), `full-domains-eva-no-multidim` "
                "{axis3_scaling.by_profile.full-domains-eva-no-multidim.wall_ratio_median} and "
                "{axis3_scaling.by_profile.full-domains-eva-no-multidim.rss_ratio_median} "
                "({axis3_scaling.by_profile.full-domains-eva-no-multidim.completed_pairs} pairs), `wp-and-slicing` "
                "{axis3_scaling.by_profile.wp-and-slicing.wall_ratio_median} and "
                "{axis3_scaling.by_profile.wp-and-slicing.rss_ratio_median} "
                "({axis3_scaling.by_profile.wp-and-slicing.completed_pairs} pairs)",
            ),
        ),
    ),
    (
        "aes128-case-study",
        "AES-128 Case Study (`aes128-case-study`)",
        "replicates and extends TrustInSoft's AES-128 case study from the same pinned NSA Foundation `spark-v1.0` commit: Rocq "
        "theorems about the cipher's algebra, Frama-C WP and RTE goals on the verified fork and on upstream Frama-C, adversarial "
        "mutants, known-answer builds with CompCert `3.18`, GCC and Clang, and `fc-certc` certificates.",
        (
            (
                "aes128-case-study/reports/aes128_case_study_report.json",
                "status {status}; Rocq theorems audited {pillars.rocq.theorems_audited}, `Admitted` {pillars.rocq.admitted_count}; WP "
                "goals valid {pillars.wp_replay.goals_valid_json} of {pillars.wp_replay.goals_total_json} in the JSON report and "
                "{pillars.wp_replay.log_proved} of {pillars.wp_replay.log_total} in the log; mutants {pillars.mutants.mutants_total}, "
                "rejected by WP {pillars.mutants.wp_rejected_count} and by the known-answer tests {pillars.mutants.kat_rejected_count}; "
                "known-answer builds passed {pillars.compcert_cert.kat_matrix_passed} of {pillars.compcert_cert.kat_matrix_total}; "
                "`fc-certc` runs passed {pillars.compcert_cert.fc_certc_passed} of {pillars.compcert_cert.fc_certc_total}",
            ),
            (
                "aes128-case-study/reports/wp_upstream_cross_replay_report.json",
                "replay on upstream Frama-C: status {status}; WP goals valid {goals_valid_json} of {goals_total_json}",
            ),
        ),
    ),
    (
        "p384-case-study",
        "P-384 ECDSA Case Study (`p384-case-study`)",
        "an ISO C implementation of NIST P-384 arithmetic and pre-hashed ECDSA signing and verification, with "
        "parameters, routines and test vectors traced to a pinned commit of NSA's Foundation Cryptol specification: Rocq "
        "theorems about the field, the group law and ECDSA, Frama-C WP and RTE goals on the verified fork and on upstream "
        "Frama-C, adversarial mutants, known-answer builds with CompCert `3.18` and GCC on three architectures and Clang on "
        "one, and `fc-certc` certificates.",
        (
            (
                "p384-case-study/reports/p384_case_study_report.json",
                "status {status}; Rocq theorems audited {pillars.rocq.theorems_audited}, `Admitted` {pillars.rocq.admitted_count}; WP "
                "goals valid {pillars.wp_replay.goals_valid_json} of {pillars.wp_replay.goals_total_json} in the JSON report and "
                "{pillars.wp_replay.log_proved} of {pillars.wp_replay.log_total} in the log; mutants {pillars.mutants.mutants_total}, "
                "rejected by WP {pillars.mutants.wp_rejected_count} and by the known-answer tests {pillars.mutants.kat_rejected_count}; "
                "known-answer builds passed {pillars.compcert_cert.kat_matrix_passed} of {pillars.compcert_cert.kat_matrix_total}; "
                "`fc-certc` runs passed {pillars.compcert_cert.fc_certc_passed} of {pillars.compcert_cert.fc_certc_total}",
            ),
            (
                "p384-case-study/reports/wp_upstream_cross_replay_report.json",
                "replay on upstream Frama-C: status {status}; WP goals valid {goals_valid_json} of {goals_total_json}",
            ),
        ),
    ),
    (
        "sha3-kdf-case-study",
        "SHA-3 / SHAKE, SHA-384, HMAC & HKDF Case Study (`sha3-kdf-case-study`)",
        "an ISO C implementation of SHA-3, SHAKE, SHA-384, HMAC-SHA-384 and HKDF-SHA-384, anchored to a pinned commit "
        "of NSA's Foundation Cryptol specification and NIST/RFC test vectors: Rocq theorems about the sponge, "
        "compression, MAC and KDF layers, Frama-C WP and RTE goals on the verified fork and on upstream Frama-C, "
        "adversarial mutants, known-answer builds with CompCert `3.18`, GCC and Clang, and `fc-certc` certificates.",
        (
            (
                "sha3-kdf-case-study/reports/sha3_kdf_case_study_report.json",
                "status {status}; Rocq theorems audited {pillars.rocq.theorems_audited}, `Admitted` {pillars.rocq.admitted_count}; WP "
                "goals valid {pillars.wp_replay.goals_valid_json} of {pillars.wp_replay.goals_total_json} in the JSON report and "
                "{pillars.wp_replay.log_proved} of {pillars.wp_replay.log_total} in the log; mutants {pillars.mutants.mutants_total}, "
                "rejected by WP {pillars.mutants.wp_rejected_count} and by the known-answer tests {pillars.mutants.kat_rejected_count}; "
                "known-answer builds passed {pillars.compcert_cert.kat_matrix_passed} of {pillars.compcert_cert.kat_matrix_total}; "
                "`fc-certc` runs passed {pillars.compcert_cert.fc_certc_passed} of {pillars.compcert_cert.fc_certc_total}",
            ),
            (
                "sha3-kdf-case-study/reports/wp_upstream_cross_replay_report.json",
                "replay on upstream Frama-C: status {status}; WP goals valid {goals_valid_json} of {goals_total_json}",
            ),
        ),
    ),
    (
        "mlkem1024-case-study",
        "ML-KEM-1024 Case Study (`mlkem1024-case-study`)",
        "an ISO C implementation of NIST ML-KEM-1024 composing the SHA-3/SHAKE sponge from `sha3-kdf-case-study`, "
        "anchored to pinned NIST ACVP test vectors: Rocq theorems about the NTT, compression, codecs and KEM layers, "
        "Frama-C WP and RTE goals on the verified fork and on upstream Frama-C, adversarial mutants, known-answer builds "
        "with CompCert `3.18`, GCC and Clang, and `fc-certc` certificates.",
        (
            (
                "mlkem1024-case-study/reports/mlkem1024_case_study_report.json",
                "status {status}; Rocq theorems audited {pillars.rocq.theorems_audited}, `Admitted` {pillars.rocq.admitted_count}; WP "
                "goals valid {pillars.wp_replay.goals_valid_json} of {pillars.wp_replay.goals_total_json} in the JSON report and "
                "{pillars.wp_replay.log_proved} of {pillars.wp_replay.log_total} in the log; mutants {pillars.mutants.mutants_total}, "
                "rejected by WP {pillars.mutants.wp_rejected_count} and by the known-answer tests {pillars.mutants.kat_rejected_count}; "
                "known-answer builds passed {pillars.compcert_cert.kat_matrix_passed} of {pillars.compcert_cert.kat_matrix_total}; "
                "`fc-certc` runs passed {pillars.compcert_cert.fc_certc_passed} of {pillars.compcert_cert.fc_certc_total}",
            ),
            (
                "mlkem1024-case-study/reports/wp_upstream_cross_replay_report.json",
                "replay on upstream Frama-C: status {status}; WP goals valid {goals_valid_json} of {goals_total_json}",
            ),
        ),
    ),
    (
        "ecgdsa-case-study",
        "BrainpoolP256r1 ECGDSA Case Study (`ecgdsa-case-study`)",
        "an ISO C implementation of BSI ECGDSA over the `brainpoolP256r1` elliptic curve: Rocq theorems about the "
        "prime fields, general-`a` elliptic curve group law and ECGDSA signing and verification, Frama-C WP and RTE "
        "goals on the verified fork and on upstream Frama-C, adversarial mutants, known-answer builds with CompCert "
        "`3.18`, GCC and Clang, and `fc-certc` certificates.",
        (
            (
                "ecgdsa-case-study/reports/ecgdsa_case_study_report.json",
                "status {status}; Rocq theorems audited {pillars.rocq.theorems_audited}, `Admitted` {pillars.rocq.admitted_count}; WP "
                "goals valid {pillars.wp_replay.goals_valid_json} of {pillars.wp_replay.goals_total_json} in the JSON report and "
                "{pillars.wp_replay.log_proved} of {pillars.wp_replay.log_total} in the log; mutants {pillars.mutants.mutants_total}, "
                "rejected by WP {pillars.mutants.wp_rejected_count} and by the known-answer tests {pillars.mutants.kat_rejected_count}; "
                "known-answer builds passed {pillars.compcert_cert.kat_matrix_passed} of {pillars.compcert_cert.kat_matrix_total}; "
                "`fc-certc` runs passed {pillars.compcert_cert.fc_certc_passed} of {pillars.compcert_cert.fc_certc_total}",
            ),
            (
                "ecgdsa-case-study/reports/wp_upstream_cross_replay_report.json",
                "replay on upstream Frama-C: status {status}; WP goals valid {goals_valid_json} of {goals_total_json}",
            ),
        ),
    ),
)

_FIELD = re.compile(r"\{([\w.\-]+)\}")


def render_companions(summary: dict[str, Any], fig: Figures) -> str:
    """One bullet per companion directory: what it is, then the fields of its committed reports, relayed."""
    bullets = []
    for directory, title, description, reports in COMPANIONS:
        relayed = summary["companions"][directory]
        if set(relayed) != {path for path, _ in reports}:
            raise SystemExit(f"{directory}: the reports worded here are not the reports registered in ledgerlib")
        parts = []
        for path, wording in reports:
            values = relayed[path]
            named = _FIELD.findall(wording)
            if sorted(named) != sorted(values):
                raise SystemExit(f"{path}: every registered field must be worded exactly once")

            def shown(match: re.Match[str], path: str = path, values: dict[str, Any] = values) -> str:
                field = match.group(1)
                return fig.add(f"companion.{path}:{field}", values[field], path, f"field `{field}`", kind="relayed")

            parts.append(f"[`./{path}`](./{path}): {_FIELD.sub(shown, wording)}")
        bullets.append(
            f"- **{title}** ([`./{directory}/README.md`](./{directory}/README.md)): {description} "
            "Relayed from the committed report named, not recomputed by the ledger: " + ". ".join(parts) + "."
        )
    return "\n".join(bullets)


def _code(text: str) -> str:
    """Inline code inside a table cell."""
    return "`" + text.replace("|", "\\|") + "`"


def render_extraction(ex: dict[str, Any], registry: list[dict[str, Any]], fig: Figures) -> tuple[str, str]:
    """The realization review as a section of docs/TCB_AND_BRIDGES.md, and its one-line summary."""
    src = "ledger/extraction_realizations.json"
    allow = "ledger/extraction_allowlist.toml"
    probe = ex["probe"]
    files = fig.add(
        "extraction.files", ex["extraction_files"], "**/*.v", "tracked Rocq files holding an extraction directive"
    )
    directives = fig.add(
        "extraction.directives",
        ex["directives"],
        "**/*.v",
        "`Extract Constant`, `Extract Inlined Constant` and `Extract Inductive` commands outside comments",
    )
    distinct = fig.add(
        "extraction.distinct",
        len(ex["realizations"]),
        src,
        "distinct pairs of a Rocq definition and an OCaml text; an inductive type gives one pair per constructor and one for its match function",
    )
    meanings = (
        (
            "checked",
            "relayed",
            probe["file"],
            "A standard-library function over `positive`, `N`, `Z` or `nat`. The probe compared the realization with Rocq's own "
            "evaluation on a fixed grid of arguments and found no difference. A grid is not a proof.",
        ),
        (
            "differs",
            "relayed",
            probe["file"],
            "The same comparison found arguments on which the realization and Rocq disagree.",
        ),
        (
            "trusted",
            "recorded",
            allow,
            "Reviewed by hand: a floating-point or bit-level primitive of a shim. No tool compares it with the Rocq definition.",
        ),
        (
            "mapping",
            "recorded",
            allow,
            "Reviewed by hand: a constructor or the match function of a datatype mapped by `Extract Inductive`.",
        ),
        (
            "placeholder",
            "recorded",
            allow,
            "Reviewed by hand: does not compute the Rocq definition. It stands for a definition the extracted code is expected not to use.",
        ),
    )
    unknown = set(ex["verdicts"]) - {m[0] for m in meanings}
    if unknown:
        raise SystemExit(f"verdicts with no wording: {sorted(unknown)}")
    verdict_rows = [
        f"| `{verdict}` | {fig.add('extraction.verdict.' + verdict, ex['verdicts'].get(verdict, 0), source, 'distinct realizations with this verdict', kind=kind)} | {meaning} |"
        for verdict, kind, source, meaning in meanings
    ]
    core_of = {s["dir"]: s["core"] for s in registry}

    order = ("applied", "value", "generic", "shared", "absent")
    wording = {
        "applied": "applied in",
        "value": "passed as a value in",
        "generic": "passed as a value (a text any identity function extracts to) in",
        "shared": "text shared in",
        "absent": "absent from",
    }
    rows = []
    not_accepted = [e for e in ex["realizations"] if "use" in e]
    for n, e in enumerate(
        sorted(
            not_accepted,
            key=lambda e: (-len(e["use"].get("applied", [])), -len(e["use"].get("shared", [])), e["rocq"], e["ocaml"]),
        )
    ):
        unknown_use = set(e["use"]) - set(order)
        if unknown_use:
            raise SystemExit(f"uses with no wording: {sorted(unknown_use)}")
        use = "; ".join(f"{wording[how]} {len(e['use'][how])}" for how in order if how in e["use"])
        name = e["rocq"] + (f" ({e['part']})" if e.get("part") else "")
        evidence = e["detail"] if e["verdict"] == "differs" else "hand review"
        fig.record(
            f"extraction.realization.{n}",
            {"rocq": name, "ocaml": e["ocaml"], "declared_in": e["declared_in"], "use": use, "evidence": evidence},
            probe["file"] if e["verdict"] == "differs" else allow,
            f"one realization whose verdict is `differs` or `placeholder`; the files declaring it and the use of its text are computed in {src}",
            kind="relayed" if e["verdict"] == "differs" else "recorded",
        )
        rows.append(f"| `{name}` | {_code(e['ocaml'])} | `{e['verdict']}` | {e['declared_in']} | {use} | {evidence} |")

    finding_rows = []
    for n, f in enumerate(ex["findings"]):
        if f["how"] == "applied":
            basis = f"occurrences of the realization text applied to an argument in the extracted OCaml, where it realizes nothing else: {f['applied']} (computed)"
        else:
            basis = "quotations checked against the tree: " + "; ".join(
                f"[`../{item['source']}`](../{item['source']}) contains {_code(item['contains'])}"
                for item in f["evidence"]
            )
        fig.record(
            f"extraction.finding.{n}",
            {"basis": basis, "sites": f["sites"], "note": f["note"], "rocq": f["rocq"]},
            allow,
            f"checked against the tree in {src}: one recorded use of a realization that does not compute its Rocq definition; `sites` and `note` are the reviewer's reading",
            kind="recorded",
        )
        sites, note = (f[k].replace("|", "\\|") for k in ("sites", "note"))
        finding_rows.append(f"| `{core_of.get(f['stage'], f['stage'])}` | `{f['rocq']}` | {sites} | {basis} | {note} |")
    n_findings = fig.add("extraction.findings", len(ex["findings"]), allow, "recorded uses", kind="recorded")
    n_finding_stages = fig.add(
        "extraction.finding_stages",
        len({f["stage"] for f in ex["findings"]}),
        allow,
        "distinct stages among the recorded uses",
        kind="recorded",
    )
    n_finding_defs = fig.add(
        "extraction.finding_definitions",
        len({f["rocq"] for f in ex["findings"]}),
        allow,
        "distinct Rocq definitions among the recorded uses",
        kind="recorded",
    )
    unattributable = ("shared", "generic")
    shared_pairs = sum(len(e["use"].get(how, [])) for e in not_accepted for how in unattributable)
    settled = sum(1 for f in ex["findings"] if f["how"] in unattributable)
    n_shared = fig.add(
        "extraction.shared_text_pairs",
        shared_pairs,
        src,
        "pairs of a not-accepted realization and an extraction file whose OCaml uses its text, where an accepted realization has the same text",
    )
    if len(ex["unsettled"]) != shared_pairs - settled:
        raise SystemExit("extraction realizations: the unsettled list and the shared-text counts disagree")
    n_unsettled = fig.add(
        "extraction.shared_text_pairs_unsettled",
        len(ex["unsettled"]),
        allow,
        f"shared-text pairs ({src}) with no recorded use; each is pinned under [[unsettled]]",
        kind="recorded",
    )
    library_parts = []
    for lib in ex["libraries"]:
        required_by = fig.add(
            "extraction.library." + lib["name"], lib["files"], src, "extraction files that require this library"
        )
        library_parts.append(f"`{lib['name']}` (required by {required_by})")
    n_libraries = fig.add(
        "extraction.libraries", len(ex["libraries"]), src, "distinct extraction libraries the extraction files require"
    )
    library_line = (
        f"Directives that are not counted above. The extraction files require {n_libraries} extraction libraries of the Rocq distribution: "
        + ", ".join(library_parts)
        + ". Each brings directives of its own (for `bool`, `list`, `prod`, `option`, characters and strings), which the gate does not parse. "
        "They are accepted by name, as part of the Rocq distribution, after one reading of the files shipped in the proof image; the reasons are in "
        f"[`../{allow}`](../{allow}). A library that is not on that list fails the gate: several libraries of the distribution map `nat` or `Z` to "
        "machine integers, which overflow."
    )
    n_not_accepted = fig.add(
        "extraction.not_accepted",
        len(not_accepted),
        src,
        "distinct realizations whose verdict is `differs` or `placeholder`",
    )
    probe_line = (
        f"The probe run is recorded in [`../{probe['file']}`](../{probe['file']}): image `{probe['image']}`, "
        f"{fig.add('extraction.probe.rocq', probe['rocq'], probe['file'], 'field `rocq`', kind='relayed')}, OCaml "
        f"{fig.add('extraction.probe.ocaml', probe['ocaml'], probe['file'], 'field `ocaml`', kind='relayed')}, "
        f"{fig.add('extraction.probe.cases', probe['cases'], probe['file'], 'recorded cases: one per (Rocq function, OCaml text, integer shim variant)', kind='relayed')} cases. "
        "The ledger does not rerun it. The gate fails when a probed directive has no record for the integer shim of its file, so a changed "
        "realization or shim needs a new run ([`../tools/ledger/realization_probe.py`](../tools/ledger/realization_probe.py), offline in the proof image)."
    )
    if ex["findings"]:
        uses_part = [
            f"Recorded uses. {n_findings} uses of {n_finding_defs} of these definitions, in {n_finding_stages} stages, reach committed extracted OCaml. "
            "On the arguments where the realization and Rocq disagree, the proofs of those stages do not describe what the extracted code computes. "
            "A recorded use stays until the realization is replaced by a text that computes the Rocq definition and the stage is re-extracted. "
            "*Sites* and *Note* are the reviewer's reading of the code.",
            "",
            "| Core | Rocq definition | Sites | Established by | Note |",
            "| :--- | :--- | :--- | :--- | :--- |",
            *finding_rows,
        ]
    else:
        uses_part = [
            f"Recorded uses. {n_findings} uses of these definitions reach committed extracted OCaml ({n_finding_defs} definitions, {n_finding_stages} stages)."
        ]
    if shared_pairs:
        unsettled_part = [
            f"Not settled. In {n_shared} cases the extracted OCaml of a file uses the text of a not-accepted realization, and the text alone does not show "
            "which Rocq definition it stands for: an accepted realization of that file has the same text (or the text is one any identity function extracts to, passed as a value); "
            f"for {n_unsettled} of them no use is recorded, and whether the stage uses the not-accepted definition there has not been established. "
            "For those cases the gate does not decide whether a not-accepted realization is used. They are pinned in the allowlist, so a new one fails the gate. "
            "Re-extracting the stage with a distinct marker text per definition settles such a case."
        ]
    else:
        unsettled_part = [
            f"Not settled. {n_shared} cases: no extracted OCaml uses a text that a not-accepted realization shares with an accepted one "
            f"({n_unsettled} pinned in the allowlist)."
        ]
    passes_because = (
        "It passes today because the uses above are recorded and the unsettled cases are pinned, not because they are accepted."
        if ex["findings"] or shared_pairs
        else "It passes today with no recorded use and no pinned case."
    )
    section = "\n".join(
        [
            "### Extraction realizations",
            "",
            "An `Extract Constant`, `Extract Inlined Constant` or `Extract Inductive` command replaces a Rocq definition by OCaml text. Rocq does not "
            "check that text, so a theorem about the Rocq definition says nothing about extracted code that runs a realization computing something else. "
            f"[`../tools/ledger/extraction.py`](../tools/ledger/extraction.py) reads the {directives} directives of the {files} extraction files (the stages and "
            f"`cil-clight-bridge`) and gives each of the {distinct} distinct realizations one verdict:",
            "",
            "| Verdict | Realizations | Meaning |",
            "| :--- | ---: | :--- |",
            *verdict_rows,
            "",
            probe_line,
            "",
            library_line,
            "",
            f"The {n_not_accepted} realizations that are not accepted (`differs` or `placeholder`). *Declared in* counts extraction files. *Use* reads "
            "the committed extracted OCaml of those files: *applied* means the text is applied to an argument and realizes nothing else in that file; "
            "*text shared* means the text occurs, but an accepted realization of the same file has the same text, so the OCaml alone does not show "
            "which Rocq definition an occurrence stands for; *absent* means the text is never applied or passed as a value.",
            "",
            "| Rocq definition | Realized by | Verdict | Declared in | Use in the extracted OCaml | Evidence |",
            "| :--- | :--- | :--- | ---: | :--- | :--- |",
            *rows,
            "",
            *uses_part,
            "",
            *unsettled_part,
            "",
            "[`../tools/ledger/check_extraction.py`](../tools/ledger/check_extraction.py) runs in CI on every push. It fails when a directive has no verdict, "
            "when a probed directive has no probe record, when a directive names a shim function the shim does not define, when an extraction file requires "
            "an extraction library that is not on the reviewed list or uses `Extraction Implicit`, when the extracted OCaml applies "
            "a not-accepted realization that is not in the table of recorded uses, when a shared-text case appears that is neither recorded nor pinned, "
            "and when a recorded use, one of its quotations or a pinned case is no longer in the tree. "
            + passes_because,
        ]
    )
    summary_line = (
        f"- **Extraction realizations:** {directives} extraction directives replace Rocq definitions by unchecked OCaml text. Of {distinct} distinct "
        f"realizations, {n_not_accepted} do not compute their Rocq definition on every argument; {n_findings} uses of them reach committed "
        f"extracted OCaml (stages concerned: {n_finding_stages}), and {n_unsettled} further cases are not settled. See "
        "[`./docs/TCB_AND_BRIDGES.md`](./docs/TCB_AND_BRIDGES.md#extraction-realizations)."
    )
    return section, summary_line


def render_replay(replay: dict[str, Any], registry: list[dict[str, Any]], fig: Figures) -> tuple[str, str]:
    """The headline row and the TCB section about the last offline replay of the stage scripts."""
    src = replay["path"]
    core_of = {s["dir"]: s["core"] for s in registry}
    names = {"proof": "Proof script (`rocq/verify.sh`)", "differential": "Differential script (`diff/run_diff.sh`)"}
    rows, failing, parts = [], [], []
    for kind, label in names.items():
        k = replay["kinds"][kind]

        def n(key: str, value: int, what: str, kind: str = kind) -> str:
            return fig.add(f"replay.{kind}.{key}", value, src, what, kind="relayed")

        scripts = fig.add(
            f"replay.{kind}.scripts",
            k["stages_with_a_script"],
            "stage directories",
            "stages that have a script of this kind",
        )
        passed = n("passed", k["passed"], "entries with status `passed` whose inputs are unchanged since the replay")
        not_passed = n("not_passed", len(k["not_passed"]), "entries with another status whose inputs are unchanged")
        changed = fig.add(
            f"replay.{kind}.changed",
            len(k["inputs_changed_since_the_replay"]),
            src,
            "entries whose recorded input digest differs from the digest of the tree",
        )
        missing = fig.add(
            f"replay.{kind}.not_replayed", len(k["not_replayed"]), src, "stages with a script and no entry"
        )
        days = ", ".join(
            fig.add(f"replay.{kind}.day.{i}", d, src, "field `taken_on`", kind="relayed")
            for i, d in enumerate(k["days"])
        )
        images = "; ".join(
            f"`{name}` ({', '.join(fig.add(f'replay.{kind}.image.{name}.{i}', image_id.split(':')[-1][:12], src, 'image id (first characters)', kind='relayed') for i, image_id in enumerate(ids))})"
            for name, ids in k["images"].items()
        )
        versions = ", ".join(
            fig.add(
                f"replay.{kind}.frama_c.{i}", v, src, "what `frama-c -version` printed in the image", kind="relayed"
            )
            for i, v in enumerate(k["frama_c"])
        )
        rows.append(
            f"| {label} | {scripts} | {passed} | {not_passed} | {changed} | {missing} | {days or '-'} | {images or '-'} | {versions or '-'} |"
        )
        for item in k["not_passed"]:
            line = item["last_line"].replace("|", "\\|")
            fig.record(
                f"replay.{kind}.failing.{item['stage']}",
                {"status": item["status"], "last_line": item["last_line"]},
                src,
                "one entry whose script did not pass",
                kind="relayed",
            )
            failing.append(
                f"| `{core_of[item['stage']]}` | {kind} | {item['status']} | {_code(line) if line else '-'} |"
            )
        parts.append(
            (kind, scripts, passed, [core_of[i["stage"]] for i in k["not_passed"]], changed, missing, versions)
        )
    section = "\n".join(
        [
            "### Replay of the stage scripts",
            "",
            "Each stage has a proof script (Rocq build, `Print Assumptions` audit, extraction, OCaml compilation) and a differential script "
            "(the extracted code against stock Frama-C and C compilers). The reports committed in the stage directories were written when each "
            "stage was built. [`../tools/ledger/replay_stage.py`](../tools/ledger/replay_stage.py) runs the scripts again in offline containers and "
            f"records the status of each in [`../{src}`](../{src}), with the day, the image ids and a digest of the script's inputs. The ledger "
            "runs nothing: it recomputes the digests and counts an entry only while the inputs it names are unchanged.",
            "",
            "| Script | Stages that have one | Passed | Did not pass | Inputs changed since the replay | Not replayed | Day | Images (id) | Stock Frama-C |",
            "| :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- | :--- |",
            *rows,
            "",
            "A proof script also checks that a fresh extraction equals the committed one; the replay tool reports a difference as `stale` for the "
            "scripts that do not. A differential script that does not pass leaves the stage's committed `diff_report.json` as it was: that report "
            "comes from an earlier run, on the Frama-C version it names, and the tree and image of the replay do not reproduce it. The digest covers "
            "the stage's own files only, not the sibling theories it builds on or the image.",
            "",
            *(
                [
                    "Scripts that did not pass:",
                    "",
                    "| Core | Script | Status | Last line of the log |",
                    "| :--- | :--- | :--- | :--- |",
                    *failing,
                ]
                if failing
                else ["No entry of the record has a status other than `passed`."]
            ),
        ]
    )
    sentences = []
    for kind, scripts, passed, bad, changed, missing, versions in parts:
        what = "proof scripts" if kind == "proof" else "differential scripts"
        against = f" against stock Frama-C {versions}" if versions else ""
        tail = f"; not passing: {', '.join(f'`{c}`' for c in bad)}" if bad else ""
        sentences.append(
            f"{passed} of {scripts} {what} passed{against}{tail} ({changed} changed since, {missing} not replayed)"
        )
    row = (
        "| **Replay of the stage scripts** | Last offline replay: "
        + "; ".join(sentences)
        + f" | [`./{src}`](./{src}) ([details](./docs/TCB_AND_BRIDGES.md#replay-of-the-stage-scripts)) |"
    )
    return section, row


def render_hooks(summary: dict[str, Any], fig: Figures) -> tuple[str, dict[str, dict[str, str]]]:
    """The section on the hook tables, and the tables themselves as blocks of the layer documents."""
    import hooks

    data = hooks.load(REPO_ROOT)
    blocks: dict[str, dict[str, str]] = {}
    for table in data["tables"]:
        blocks.setdefault(table["document"], {})[table["id"]] = hooks.render_table(table)
        fig.record(
            f"hooks.{table['document']}.{table['id']}",
            {"rows": len(table["rows"]), "columns": len(table["columns"])},
            hooks.HOOKS,
            "a hook table written by hand and rendered cell for cell; a row says what its author intended",
            kind="recorded",
        )
    facts, src = summary["hook_tables"], summary["hook_tables"]["path"]
    totals = facts["totals"]

    def add(key: str, how: str) -> str:
        return fig.add(f"hooks.{key}", totals[key], src, how)

    missing = facts["not_declared"]
    lines = [
        "### Hook tables of the drop-in layers",
        "",
        "The audit document of a drop-in layer lists, row by row, which upstream function is routed to which extracted "
        f"function. Those tables are now data: [`../{src}`](../{src}) holds their cells, and "
        f"{fig.add('hooks.documents', len(facts['documents']), src, 'layer documents that have a hook table')} layer "
        "documents render them from it. The rows were written by hand when each layer was built. They say what the "
        "author of the patch intended, not what runs: whether a named function is called on live data is measured "
        "by the coverage run and the wiring audit of Phase 2, and no class is derived from these tables. Their wording "
        "and figures stay counted as hand-written in the claims inventory.",
        "",
        "| Tables | Rows | Rows naming an extracted function | Functions named | Declared by one extracted interface | "
        "Declared by several, attributed to none | Not declared | Stages with an attributed function |",
        "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        f"| {add('tables', 'tables of `ledger/hooks.json`')} | {add('rows', 'their rows')} "
        f"| {add('rows_naming_a_function', 'rows whose symbol column names a lower-case OCaml value in code markup')} "
        f"| {add('functions_named', 'such names, counted once per row')} "
        f"| {add('declared', 'names that exactly one tracked `rocq/extracted/*.mli` declares as a top-level `val`, or that the row or its header qualifies with the module that declares them')} "
        f"| {add('declared_by_several_modules', 'unqualified names that several extracted interfaces declare; the row does not say which one it means')} "
        f"| {fig.add('hooks.not_declared', len(missing), src, 'names that no tracked extracted interface declares')} "
        f"| {fig.add('hooks.stages_named', facts['stages_named'], src, 'stage directories to which at least one named function is attributed')} |",
    ]
    if missing:
        lines += [
            "",
            "Names that no extracted interface of this repository declares (a table that no longer matches the code, a "
            "name of hand-written code, or a module extracted elsewhere):",
            "",
            "| Layer document | Table | Row | Name | Status |",
            "| :--- | :--- | ---: | :--- | :--- |",
        ]
        for entry in missing:
            name = f"{entry['module']}.{entry['name']}" if "module" in entry else entry["name"]
            key = f"hooks.not_declared.{entry['document']}.{entry['table']}.{entry['row']}.{name}"
            row = fig.add(key, entry["row"], src, "row of the table, counted from one")
            lines.append(
                f"| [`{entry['document'].split('/')[1]}`](../{entry['document']}) | `{entry['table']}` | {row} "
                f"| `{name}` | {entry['status']} |"
            )
    return "\n".join(lines), blocks


def render_attribution(fig: Figures) -> dict[str, str]:
    """The blocks of docs/TEST_ORACLE_ATTRIBUTION.md, from the two ablation records."""
    import attribution

    t1, t2 = attribution.load(REPO_ROOT)
    data = attribution.compute(t1, t2, attribution.impacts_by_issue(REPO_ROOT))
    s1, s2 = attribution.TIER1, attribution.TIER2

    def n1(key: str, value: int, how: str) -> str:
        return fig.add(f"attribution.{key}", value, s1, how)

    def n2(key: str, value: int, how: str) -> str:
        return fig.add(f"attribution.{key}", value, s2, how)

    def link(layer: str) -> str:
        return f"[`{layer}`](../dropin-integration/{layer}/ptests_classification.json)"

    image, c0 = t1["image"], t1["step0_control"]
    excluded = "; ".join(f"`{s}` ({why})" for s, why in t1["excluded_suites"].items())
    run = [
        f"Taken on {fig.add('attribution.tier1.taken_on', t1['taken_on'], s1, 'date of the Tier 1 run')} in `{image['name']}` (`{image['id'][:19]}`, Frama-C `{image['commit'][:10]}`). "
        f"The fork's `{t1['target']}` (`{t1['target_commit'][:10]}`) was rebuilt on its upstream base "
        f"`{t1['upstream_base'][:10]}` one layer at a time, with the layer files of this repository at "
        f"`{t1['source_commit'][:10]}`, and "
        f"{n1('tier1.suites', len(t1['suites']), 'upstream test suites run at every step')} upstream test suites "
        f"ran at every step. Left out: {excluded}.",
        "",
        "Step 0, the upstream base, is checked against its own oracles: "
        f"{n1('tier1.step0.logs', c0['logs'], 'result logs of step 0')} result logs, "
        f"{n1('tier1.step0.logs_differ', len(c0['differ']), 'step 0 logs that differ from their oracles')} differing, "
        f"and {n1('tier1.step0.generated', c0['generated'], 'generated outputs of step 0 compared')} generated outputs, "
        f"{n1('tier1.step0.generated_differ', len(c0['generated_differ']), 'step 0 generated outputs that differ')} "
        "differing ("
        f"{n1('tier1.step0.generated_absent', len(c0['generated_absent']), 'oracle-directory files step 0 did not write')} "
        "files of the oracle directories are not written by the run).",
        "",
        "| Step | Layer | Status | Plug-ins installed | Build (s) | ptests (s) | Oracles ptests reports | Failed commands |",
        "| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for st in t1["steps"]:
        k, name = st["step"], st["name"]

        def cell(field: str, value: Any, how: str, k: int = k) -> str:
            return n1(f"tier1.step{k}.{field}", value, how) if value is not None else ""

        run.append(
            f"| {k} | `{name}` | {st.get('status', '')} "
            f"| {cell('installed_plugins', st.get('installed_plugins'), 'plug-ins dune installed at the step')} "
            f"| {cell('build_seconds', st.get('build_seconds'), 'wall time of the build in this run')} "
            f"| {cell('ptests_seconds', st.get('ptests_seconds'), 'wall time of ptests in this run')} "
            f"| {cell('ptests_reported', st.get('ptests_reported', len(c0['ptests_reported']) if k == 0 else None), 'oracles ptests reports as differing')} "
            f"| {cell('return_codes', len(st.get('return_codes', [])), 'cases whose command ptests reports as failed')} |"
        )
    run += [
        "",
        "The times are those of this one run. The steps share one dune build directory, so a test whose inputs a step "
        "leaves unchanged is not run again: a time does not measure a layer.",
    ]

    layer_rows = [
        "| Step | Layer | Cases changed here | Former list: this layer | Only another layer | None "
        "| Former entries with no change here | Generated outputs with no case |",
        "| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    steps_of = {layer["layer"]: layer["step"] for layer in t1["layers"]}
    for name in data["order"] + list(attribution.NO_STEP):
        layer = data["layers"].get(name)
        if layer is None:
            continue
        entries = layer["classifications"]
        former = len(layer["former_entries_without_a_change_here"]) if layer["former_list"] else None
        label = link(name) if (REPO_ROOT / "dropin-integration" / name).is_dir() else f"`{name}`"
        if not layer["former_list"]:
            label += " (no former list)"
        att = [e["attribution"] for e in entries.values()]
        step = steps_of.get(name)

        def lc(field: str, value: int | None, how: str, name: str = name) -> str:
            return n1(f"tier1.layer.{name}.{field}", value, how) if value is not None else ""

        layer_rows.append(
            f"| {step if step is not None else ''} | {label} "
            f"| {lc('changed', len(entries) if step is not None else None, 'cases or cram tests with an output that changes at the step')} "
            f"| {lc('this_layer', att.count('this layer') if step is not None else None, "of those, named by this layer's former list")} "
            f"| {lc('another_layer', att.count('another layer') if step is not None else None, "named only by other layers' former lists")} "
            f"| {lc('none', att.count('none') if step is not None else None, 'named by no former list')} "
            f"| {lc('former_without_change', former, 'keys of the former list with no output that changes at the step')} "
            f"| {lc('no_case', len(data['no_case'].get(name, [])) if step is not None else None, 'generated outputs changed at the step whose name gives no case')} |"
        )
    final = t1["final"]
    logs, gen, cram = final["by_key"], final["generated"]["by_key"], final["cram"]["by_key"]
    layers_text = [
        "Each row counts the entries of the layer's classification file (linked), which list every case with an output "
        "that changes at the layer's step. `engine_patch` had no former list: its harness keeps its own expectations in "
        "`reproducers/expect.json`, which is not changed. `eva_domains` has no directory here. `unified_patch` has no "
        "step: its patch is the union of the layers up to `v4_patch`, and its file lists only its former entries.",
        "",
        *layer_rows,
        "",
        "With every layer applied, "
        f"{n1('final.logs', len(logs), 'cases whose result logs differ from the upstream base at the last step')} cases "
        "have result logs that differ from the upstream base; "
        f"{n1('final.logs_credited', sum(1 for v in logs.values() if v['credited_in']), 'of those, named by at least one former list')} "
        "of them are named by a former list and "
        f"{n1('final.logs_unattributed', len(final['credited_in_no_file']), 'of those, named by no former list')} by none. "
        f"{n1('final.generated', len(gen), 'generated outputs that differ at the last step')} generated outputs differ: "
        f"{n1('final.generated_credited', sum(1 for v in gen.values() if v['credited_in']), 'generated outputs whose case a former list names')} "
        "belong to a case that a former list names, "
        f"{n1('final.generated_unattributed', len(final['generated']['credited_in_no_file']), 'generated outputs whose case no former list names')} "
        "to a case that none names, and "
        f"{n1('final.generated_no_case', len(final['generated']['no_case']), 'generated outputs whose name gives no case')} "
        "to no case. "
        f"{n1('final.cram', len(cram), 'cram tests whose output differs at the last step')} cram test differs, named by "
        f"{n1('final.cram_credited', sum(1 for v in cram.values() if v['credited_in']), 'cram tests a former list names')} "
        "former list.",
    ]

    t2rows = [
        "| Issue | Credited cases | Status | Hunks reverted | Back | Kept | Other | Collateral | With |",
        "| :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: | :--- |",
    ]
    for e in t2["issues"]:
        n = e["issue"]
        hunks = sum(len(h) for h in e.get("hunks", {}).values()) if e["status"] == "run" else None
        with_ = ", ".join(f"#{o}" for o in e.get("entangled_with", []))
        if e.get("added_files_not_reverted"):
            with_ = (
                (with_ + "; " if with_ else "")
                + "kept, added by a layer: "
                + ", ".join(f"`{p}`" for p in e["added_files_not_reverted"])
            )

        def tc(field: str, value: int | None, how: str, n: int = n) -> str:
            return n2(f"tier2.{n}.{field}", value, how) if value is not None else ""

        ran = e["status"] == "run"
        t2rows.append(
            f"| #{n} | {tc('credited', len(e['credited_cases']), 'cases credited to the issue that differ at the last step')} "
            f"| {e['status']} | {tc('hunks', hunks, 'hunks of the issue reverted')} "
            f"| {tc('back', e.get('back') if ran else None, 'credited cases back to the upstream output')} "
            f"| {tc('kept', e.get('kept') if ran else None, 'credited cases that keep the last step output')} "
            f"| {tc('other', e.get('other') if ran else None, 'credited cases with another output')} "
            f"| {tc('collateral', len(e.get('collateral', [])) + len(e.get('collateral_cram', [])) if ran else None, 'other outputs of the suites run that change')} "
            f"| {with_} |"
        )
    ctl = t2["control"]
    tier2_text = [
        f"Taken on {fig.add('attribution.tier2.taken_on', t2['taken_on'], s2, 'date of the Tier 2 run')} in the same image, on the last Tier 1 step (tree `{t2['final_tree'][:10]}`). An "
        f"issue is selected when its former entries credit it with at least "
        f"{n2('tier2.threshold', t2['threshold'], 'credited cases needed to select an issue')} cases that differ at the "
        "last step. Its hunks are found through the rows of [`../ledger/hooks.json`](../ledger/hooks.json), and it is "
        "run only when no other issue's row claims one of them; the rules are in the record.",
        "",
        "The control run of the last step's tree, on the union of the suites run, installed "
        f"{n2('tier2.control.plugins', ctl['installed_plugins'], 'plug-ins installed by the control run')} plug-ins; "
        f"{n2('tier2.control.differ', len(ctl['differ_from_tier1_last_step']), 'control outputs that differ from Tier 1 last step')} "
        f"of its {n2('tier2.control.outputs', ctl['outputs'], 'outputs compared by the control run')} outputs differ from "
        "those of Tier 1's last step.",
        "",
        *t2rows,
    ]

    back = data["revert_back"]
    uncredited = [
        *final["credited_in_no_file"],
        *final["generated"]["credited_in_no_file"],
        *final["generated"]["no_case"],
        *final["cram"]["credited_in_no_file"],
    ]
    reverted = [k for k in uncredited if k in back]
    unat = [
        "Of these outputs, "
        f"{n2('final.uncredited_back_under_revert', len(reverted), 'outputs credited by no former list that a Tier 2 revert brings back to the upstream output')} "
        "go back to the upstream output when one issue's hunks are reverted in Tier 2; they are attributed by that "
        "revert and listed first. The others are unattributed.",
        "",
        "#### Uncredited outputs that a Tier 2 revert brings back",
        "",
        "| Output | Issue reverted |",
        "| :--- | :--- |",
        *[f"| `{k}` | {', '.join(f'#{n}' for n in back[k])} |" for k in reverted],
        "",
        "#### Result logs that no former list credits",
        "",
        "| Case | Changed at |",
        "| :--- | :--- |",
        *[
            f"| `{k}` | {', '.join(f'`{x}`' for x in logs[k]['changed_at'])} |"
            for k in final["credited_in_no_file"]
            if k not in back
        ],
        "",
        "#### Generated outputs whose case no former list credits",
        "",
        "| Output | Case | Case's logs differ | Changed at |",
        "| :--- | :--- | :--- | :--- |",
        *[
            f"| `{k}` | `{gen[k]['case']}` | {'yes' if gen[k]['case_logs_changed'] else 'no'} "
            f"| {', '.join(f'`{x}`' for x in gen[k]['changed_at'])} |"
            for k in final["generated"]["credited_in_no_file"]
            if k not in back
        ],
        "",
        "#### Generated outputs whose name gives no case",
        "",
        "| Output | Changed at |",
        "| :--- | :--- |",
        *[
            f"| `{k}` | {', '.join(f'`{x}`' for x in gen[k]['changed_at'])} |"
            for k in final["generated"]["no_case"]
            if k not in back
        ],
        "",
        "#### Cram tests that no former list credits",
        "",
        "| Test | Changed at |",
        "| :--- | :--- |",
        *[
            f"| `{k}` | {', '.join(f'`{x}`' for x in cram[k]['changed_at'])} |"
            for k in final["cram"]["credited_in_no_file"]
        ],
        "",
        "#### Credited cases that a Tier 2 revert did not bring back",
        "",
        "| Issue | Case | Result |",
        "| :--- | :--- | :--- |",
        *[
            f"| #{e['issue']} | `{case}` | {result} |"
            for e in t2["issues"]
            if e["status"] == "run"
            for case, result in sorted(e["cases"].items())
            if result != "back"
        ],
    ]

    elsewhere = [
        "| Layer | Case | Outputs changed there | Named by |",
        "| :--- | :--- | :--- | :--- |",
    ]
    nowhere = ["| Layer | Case | Issues |", "| :--- | :--- | :--- |"]
    carried = wrong_step = 0
    named_by = data["credited_in"]
    for name in data["order"] + list(attribution.NO_STEP):
        entries = (data["layers"].get(name) or {}).get("classifications", {})
        for key, e in entries.items():
            if e["attribution"] == "another layer":
                outs = ", ".join("log" if o == "log" else "cram" if o == "cram" else f"`{o}`" for o in e["outputs"])
                elsewhere.append(f"| `{name}` | `{key}` | {outs} | {', '.join(f'`{x}`' for x in e['credited_in'])} |")
        for key, f in ((data["layers"].get(name) or {}).get("former_entries_without_a_change_here") or {}).items():
            issues = ", ".join(f"#{n}" for n in f["issues"])
            if not f["changed_at"]:
                nowhere.append(f"| `{name}` | `{key}` | {issues} |")
            elif any(name_at in named_by.get(key, []) for name_at in f["changed_at"]):
                carried += 1
            else:
                wrong_step += 1
    mismatch = [
        "#### Cases changed at a step whose own layer's list does not name them",
        "",
        "Another layer's former list names each of these cases; the step that changes it is the one listed first.",
        "",
        *elsewhere,
        "",
        "#### Former entries whose case no step changes",
        "",
        *nowhere,
        "",
        "Of the other former entries with no change at their own step, "
        f"{n1('mismatch.carried', carried, 'former entries with no change at their step whose case changes at a step whose list names it')} "
        "name a case that changes at a step whose list also names it (a list that repeats earlier layers' entries), and "
        f"{n1('mismatch.wrong_step', wrong_step, 'former entries with no change at their step whose case changes only at steps whose lists do not name it')} "
        "name a case that changes only at steps whose lists do not name it; each such case is in the first table.",
    ]

    first_failed: dict[str, str] = {}
    for st in t1["steps"]:
        for case in st.get("return_codes", []):
            first_failed.setdefault(case, st["name"])
    last = t1["steps"][-1]
    written: dict[str, str] = {}
    for step_name, paths in t1["files_written_by_the_build"].items():
        for p in paths:
            written.setdefault(p, step_name)
    follow = [
        "| Recorded at the last step | Since |",
        "| :--- | :--- |",
        *[f"| command of `{c}` fails | `{first_failed[c]}` |" for c in last.get("return_codes", [])],
        *[f"| `{c}` differs | `{cram[c]['changed_at'][0]}` |" for c in cram],
        *[f"| the build writes `{p}` | `{s}` |" for p, s in sorted(written.items())],
    ]
    blocks = {
        "oracle-run": "\n".join(run),
        "oracle-layers": "\n".join(layers_text),
        "oracle-tier2": "\n".join(tier2_text),
        "oracle-unattributed": "\n".join(unat),
        "oracle-mismatch": "\n".join(mismatch),
        "oracle-follow-up": "\n".join(follow),
    }
    # The digits of identifiers (case keys, outputs, layer names, issue numbers, commits) are not figures. A code
    # span or issue number of a block is registered only when the records hold it: a string of either record (a
    # commit may be shortened), or an issue number of a former list or of a Tier 2 entry. Any other number in a
    # block stays unregistered, and the inventory test rejects it.
    record_strings: set[str] = set()
    issue_refs: set[str] = set()

    def walk(obj: Any, key: str = "") -> None:
        if isinstance(obj, dict):
            for k, v in obj.items():
                record_strings.add(str(k))
                walk(v, str(k))
        elif isinstance(obj, list):
            for v in obj:
                walk(v, key)
        elif isinstance(obj, str):
            record_strings.add(obj)
            issue_refs.update(re.findall(r"#\d+", obj))
        elif (
            isinstance(obj, int)
            and not isinstance(obj, bool)
            and key in ("issue", "entangled_with", "credited_issue_refs")
        ):
            issue_refs.add(f"#{obj}")

    walk(t1)
    walk(t2)
    for per_layer in t1.get("file_issue_refs", {}).values():
        issue_refs.update(f"#{n}" for ns in per_layer.values() for n in ns)
    long = [x for x in record_strings if re.fullmatch(r"[0-9a-f]{12,}", x)]

    def held(span: str) -> bool:
        if span in record_strings or span in issue_refs:
            return True
        return bool(re.fullmatch(r"[0-9a-f]{7,}", span)) and any(x.startswith(span) for x in long)

    for block_id, text in blocks.items():
        found = set(re.findall(r"`([^`\n]*[A-Za-z_/:][^`\n]*)`", text)) | set(re.findall(r"#\d+", text))
        spans = {x for x in found if held(x)}
        fig.record(
            f"attribution.identifiers.{block_id}",
            {"identifiers": " ".join(sorted(spans))},
            f"{s1}, {s2}",
            "identifiers the block copies from the records: case keys, outputs, layer names, issue numbers, commits",
        )
    return blocks


def _load(path: str) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(read_text(REPO_ROOT / path))
    return data


# What the stage map cannot tell a reader yet: (title, text, phase of docs/ALIGNMENT_PLAN.md).
OPEN_ITEMS = (
    (
        "Use inside Frama-C",
        "The class of an operation is measured over the fork's own assessment and the upstream test suites only. "
        "The two best classes say that no branch of the calling function bypasses the extracted code, not that no "
        "hand-written logic surrounds it; most operations are in the class that no analysis of those suites calls.",
        "Phase 4",
    ),
    (
        "Defect evidence",
        "Catalog rows and issue labels are this project's own classification. Whether each defect reproduces from a C file "
        "on stock Frama-C, and under which options it is reachable, is recorded only for the issues whose package cases "
        "have run (ledger/package_runs.json).",
        "Phase 3",
    ),
    (
        "Upstream regression suites",
        "The per-layer comparison reports are not aggregated. The step that changes each upstream test output is "
        "measured (docs/TEST_ORACLE_ATTRIBUTION.md); which issue explains a change is still the credit of the former "
        "hand-written lists, except for the cases of the issues whose hunks an issue-level run reverted.",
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
        "Extraction realizations",
        "Extraction directives replace Rocq definitions by OCaml text that no proof covers. Some of that text does not compute "
        "its Rocq definition, and committed extracted code uses some of it. The uses found are recorded and none is corrected; "
        "where a text is shared with a faithful realization, the use is not settled.",
        "Phase 1",  # the plan puts this gate, and "zero unallowlisted realizations", in the Phase 1 exit gate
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
            # Stage operations per class in the verified fork; None when no class is computed.
            "classes": st["operations"]["liveness"]["classes"] if summary["liveness"]["measured"] else None,
            "in_the_fork": st["operations"]["liveness"]["in_the_fork"],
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
            "classes": summary["liveness"]["classes"] if summary["liveness"]["measured"] else None,
            "classes_taken_on": summary["liveness"].get("taken_on", {}).get("coverage"),
            "classes_unclassified": (
                render_liveness.unclassified(summary["liveness"]["reasons"].get("unmeasured", {}))
                if summary["liveness"]["measured"]
                else None
            ),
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

    self_differing = [s for s in registry if stages[s["dir"]]["differences_from_self_report"]]
    n_self_differ = fig.add(
        "self_report.stages_differing",
        len(self_differing),
        "ledger/stages/*.json",
        "stages whose report states an operation or Theorem count other than the computed one, or states no operation count",
    )
    audited_total = fig.add(
        "audit.total.audited",
        summary["relayed_audit"]["audited"],
        "*/rocq/rocq_report.json",
        "sum of the relayed column",
        kind="relayed",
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

    replay_section, replay_row = render_replay(summary["replay"], registry, fig)
    hooks_section, hook_blocks = render_hooks(summary, fig)
    attribution_blocks = render_attribution(fig)
    import attribution

    t1_final = attribution.load(REPO_ROOT)[0]["final"]
    live = summary["liveness"]
    liveness_section = render_liveness.section(live, registry, stages, summary["replay"], fig)
    headline = "\n".join(
        [
            f"Rocq `9.2` models of [Frama-C](https://frama-c.com/) (`34.0` / `35.0~~dev`) components in **{summary['stages']} staged theories**: "
            "proved against their own specifications, extracted to OCaml and compared with live Frama-C by differential tests. "
            f"In [Harvester57/Frama-C-verified-fork](https://github.com/Harvester57/Frama-C-verified-fork), {layers} patch layers add calls to the "
            f"extracted code to Frama-C; {render_liveness.headline_clause(live)}. "
            "Every figure in this block is recomputed from files committed in this repository by "
            "[`./tools/ledger/render_docs.py`](./tools/ledger/render_docs.py); a figure that no committed file reproduces is not printed.",
            "",
            "| Metric | Value | Computed from |",
            "| :--- | :--- | :--- |",
            f"| **Verified stages** | {n_stages} | [`./ledger/stages.toml`](./ledger/stages.toml) ([index](#verified-stages-{summary['stages']})) |",
            f"| **Exported operations** | {roots} extraction roots: {own} stage operations + {upstream} models of upstream behaviour (name contains `upstream` or `buggy`). "
            f"The stages' own reports state other counts in {n_self_differ} stages ([list](./docs/TCB_AND_BRIDGES.md#counts-stated-by-the-stage-reports)) | `Extraction` command of each stage's `rocq/Extract.v` |",
            render_liveness.readme_row(live, own, fig),
            render_ratchet_row(fig),
            f"| **Proved statements** | {total} in the stage directories: {theorems} Theorems + {lemmas} Lemmas + {others} Corollaries, Examples and Remarks. {closed} ({closed_pct}) have no quantifier or binder in their statement; that is a text heuristic, which does not see assumptions taken from an enclosing section. "
            f"Separately, the stages' own reports say they passed {audited_total} statements to `Print Assumptions` (relayed, not recomputed) | Stage `.v` sources; `rocq_report.json` of each stage ([TCB](./docs/TCB_AND_BRIDGES.md)) |",
            f"| **Proof hygiene** | {admitted} `Admitted` and {axioms} `Axiom`/`Parameter`/`Conjecture` commands in {v_lines} lines of `.v`. "
            f"{hyps} `Hypothesis`, {variables} `Variable` and {contexts} `Context` commands introduce section-scoped assumptions, which become premises of the theorems that use them; they are not reviewed yet | Stage `.v` sources |",
            f"| **Defect reports** | {rows} catalog rows citing {issues_cited} distinct issues; {gh_headline}. Classes are this project's own labels. {render_defects.readme_clause(summary['defects'], fig)} | [Defect Catalog](./docs/DEFECT_CATALOG.md) |",
            replay_row,
            "| **Upstream regression suites** | The fork rebuilt one layer at a time on its upstream base: "
            f"{fig.add('attribution.final.logs', len(t1_final['by_key']), attribution.TIER1, 'cases whose result logs differ from the upstream base at the last step')} "
            "cases have result logs that differ from upstream at the last step, and the step that changes each is measured; "
            f"{fig.add('attribution.final.logs_unattributed', len(t1_final['credited_in_no_file']), attribution.TIER1, 'of those, named by no former list')} "
            "of them are credited by no layer's list. The per-layer comparison reports are not aggregated "
            "| [Test-oracle attribution](./docs/TEST_ORACLE_ATTRIBUTION.md), [`./ledger/ablation.json`](./ledger/ablation.json) |",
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
        "Ops: extraction roots, with models of upstream behaviour in parentheses. Classes: stage operations of class "
        "A1 / A2 / B / C in the verified fork, as defined in the row *Use inside Frama-C* (`-` where no class is computed). "
        "Statements: Theorems + Lemmas (+ other kinds). Catalog rows: rows of the defect catalog that name the core.",
        "",
    ]
    for pillar in pillars:
        index += [
            f"### {pillar}",
            "",
            "| # | Core | Scope | Ops | Classes | Statements | Catalog rows | Links |",
            "| :-: | :--- | :--- | ---: | :-: | ---: | ---: | :--- |",
        ]
        for s in (s for s in registry if s["pillar"] == pillar):
            st = stages[s["dir"]]
            o, k = st["operations"], st["statements"]["by_kind"]
            ops_cell = f"{o['roots']} ({o['upstream_model_roots']})" if o["upstream_model_roots"] else f"{o['roots']}"
            rest = st["statements"]["total"] - k.get("Theorem", 0) - k.get("Lemma", 0)
            stm_cell = f"{k.get('Theorem', 0)} + {k.get('Lemma', 0)}" + (f" + {rest}" if rest else "")
            class_cell = render_liveness.index_cell(o["liveness"], live)
            index.append(
                f"| {s['number']} | **`{s['core']}`** | {s['scope']} | {ops_cell} | {class_cell} | {stm_cell} | {cat['rows_by_core'].get(s['core'], 0)} | {s['links']} |"
            )
            fig.entries[f"stage.{s['dir']}"] = {
                "value": {"ops": ops_cell, "classes": class_cell, "statements": stm_cell},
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
            "The failure class is the label this project gave each row. `upstream-filed` records that a report was packaged or filed upstream and says "
            "nothing about its acceptance.",
            "",
            *render_defects.readme_table(summary["defects"], fig),
            "",
            "| Catalog label | Rows |",
            "| :--- | ---: |",
            *label_rows,
            "",
            "See [`./docs/DEFECT_CATALOG.md`](./docs/DEFECT_CATALOG.md) for the complete catalog and [`./docs/verification_map.html`](./docs/verification_map.html) for an interactive map of the stages.",
        ]
    )

    ledger_files = {
        path: _load(path)
        for path in (f"ledger/defects/{s['dir']}.json" for s in registry)
        if (REPO_ROOT / path).exists()
    }
    catalog_tables, rows_quoting, rows_by_issue, rows_classed = render_defects.catalog_rows(
        ledgerlib.catalog_body(REPO_ROOT), ledger_files, fig
    )
    catalog_header = "\n".join(
        [
            "# Frama-C Defect Catalog",
            "",
            "Back to [repository overview](../README.md).",
            "",
            "This document is generated by [`../tools/ledger/render_docs.py`](../tools/ledger/render_docs.py); edit nothing in it. "
            f"Its tables hold {rows} rows, {rows_issue} citing a GitHub issue ({issues_cited} distinct issues), covering the fifty stages, drop-in integration "
            "([`../dropin-integration/`](../dropin-integration/README.md)) and `wp-why3-proofcheck` ([`../wp-why3-proofcheck/`](../wp-why3-proofcheck/README.md)).",
            "",
            "Every column of the tables but the last two is written by hand, in [`../ledger/catalog_rows.md`](../ledger/catalog_rows.md); its "
            '"Class written by hand" is this project\'s own label, not a computed class. The last two columns are computed. "Ledger rows" names the '
            f"rows of the defect ledger whose identifier the hand row quotes ({rows_quoting} rows quote one) or, when it quotes none, the rows that "
            f'carry the one issue it cites ({rows_by_issue} more rows). "Computed class" is the impact, with its reachability, that those ledger '
            "rows carry when all of them carry the same; the package runs ([`../ledger/package_runs.json`](../ledger/package_runs.json)) compute it "
            f"({rows_classed} rows have one). Every other row shows none. What the ledger has on record for its own rows is in "
            "[Evidence on record](#evidence-on-record).",
        ]
    )
    # Rendered here and not in the table of blocks below: its figures must be in the inventory.
    catalog_evidence = render_defects.section(summary["defects"], ledger_files, registry, fig)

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
        + ". That is a fact about their text. What the fork does with each operation is measured (row *Use inside Frama-C* "
        "above); which tracked issues the patches fix is not. "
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

    self_rows = []
    for s in self_differing:
        st = stages[s["dir"]]
        report = st["self_report"]
        computed_cells = {"roots": st["operations"]["roots"], "theorems": st["statements"]["by_kind"].get("Theorem", 0)}
        relayed_cells = {
            "operations": report.get("exported_operations_count", "not stated"),
            "theorems": report.get("theorem_count", "not stated"),
        }
        fig.record(
            f"self_report.computed.{s['dir']}",
            computed_cells,
            f"{s['dir']}/rocq/Extract.v and {s['dir']}/**/*.v",
            "extraction roots and statements introduced by `Theorem`",
        )
        fig.record(
            f"self_report.relayed.{s['dir']}",
            relayed_cells,
            report["path"],
            "fields `exported_operations_count` and `theorem_count`",
            kind="relayed",
        )
        self_rows.append(
            f"| {s['number']} | **`{s['core']}`** | {computed_cells['roots']} | {relayed_cells['operations']} | "
            f"{computed_cells['theorems']} | {relayed_cells['theorems']} |"
        )
    reported = ops["self_reported_exported_operations"]
    n_reporting = fig.add(
        "self_report.stages_stating_operations",
        reported["stages_reporting"],
        "*/rocq/rocq_report.json",
        "reports with an `exported_operations_count` field",
        kind="relayed",
    )
    reported_sum = fig.add(
        "self_report.operations_sum",
        reported["sum"],
        "*/rocq/rocq_report.json",
        "sum of `exported_operations_count` over the reports that state it",
        kind="relayed",
    )
    self_reports = "\n".join(
        [
            "### Counts stated by the stage reports",
            "",
            "The operation and statement counts printed in this repository are computed from the sources: the identifiers named in the `Extraction` "
            "command of `rocq/Extract.v`, and a keyword census of the `.v` files. Each stage's `rocq_report.json` also states counts of its own, written "
            f"by its `verify.sh`. {n_reporting} of the {n_stages} reports state an operation count, and those sum to {reported_sum} against {roots} "
            f"extraction roots. The {n_self_differ} stages below state an operation or `Theorem` count other than the computed one, or state no operation "
            "count. The ledger does not say which of two differing counts is right: a report may count by another rule, or may describe an earlier "
            "state of the sources.",
            "",
            "| # | Core | Extraction roots (computed) | Report: `exported_operations_count` | `Theorem` statements (computed) | Report: `theorem_count` |",
            "| :-: | :--- | ---: | ---: | ---: | ---: |",
            *self_rows,
        ]
    )
    extraction_section, extraction_line = render_extraction(_load("ledger/extraction_realizations.json"), registry, fig)
    tcb_summary += "\n" + extraction_line
    companions = render_companions(summary, fig)

    dashboard = render_dashboard(registry, stages, summary, fig)
    scope_boxes = {f"{s['dir']}/README.md": {"scope": render_scope(s, stages[s["dir"]], live, fig)} for s in registry}

    inventory = {
        "status": "every surface is listed: the Markdown of this repository and the stage map from the tree (stage, "
        "companion and drop-in documents by totals only), and the three surfaces outside the repository from the dated "
        "snapshot under `external_surfaces`. Listed does not mean supported: a hand-written surface stays unsupported "
        "until the ledger computes its figures",
        "generated_figures": dict(sorted(fig.entries.items())),
        "withdrawn_baseline_claims": [{"claim": c, "status": "unsupported", "reason": r} for c, r in WITHDRAWN],
        "markdown_not_treated_as_claims": [{"path": path, "reason": reason} for path, reason in claims.EXCLUDED],
        "surfaces_not_inventoried": list(PENDING_SURFACES),
        "external_surfaces": external_surfaces(),
    }
    blocks = {
        "README.md": {
            "headline": headline,
            "integration": integration,
            "companions": companions,
            "stage-index": "\n".join(index),
            "defects": defects,
            "tcb-summary": tcb_summary,
        },
        "docs/DEFECT_CATALOG.md": {
            "catalog-header": catalog_header,
            "catalog-evidence": catalog_evidence,
            "catalog-rows": catalog_tables,
        },
        "docs/TCB_AND_BRIDGES.md": {
            "stage-audits": stage_audits,
            "self-reports": self_reports,
            "replay": replay_section,
            "hook-tables": hooks_section,
            "liveness": liveness_section,
            "extraction-realizations": extraction_section,
        },
        "docs/verification_map.html": {"dashboard-data": dashboard},
        "docs/TEST_ORACLE_ATTRIBUTION.md": attribution_blocks,
        **scope_boxes,
        **hook_blocks,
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
    import attribution

    out.update(attribution.classification_files(REPO_ROOT))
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
