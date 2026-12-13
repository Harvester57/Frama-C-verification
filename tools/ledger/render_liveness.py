"""The wording of the measured classes in the generated documents.

`render_docs.py` calls these functions with the ledger's `liveness` records and its figure
registry. Every number printed here is registered as relayed from one of the two committed
measurements of the verified fork: the ledger computes the classes from them on every build, and
does not redo the measurements.
"""

from __future__ import annotations

from typing import Any

import live_coverage
import liveness
import wiring

COVERAGE, AUDIT = live_coverage.RECORD, wiring.REPORT
TITLE = "Use of the extracted code inside the verified fork"
ANCHOR = "use-of-the-extracted-code-inside-the-verified-fork"
FORK = "[verified fork](https://github.com/Harvester57/Frama-C-verified-fork)"
SHOWN = ("A1", "A2", "B", "C", "D")

RULE = {
    "A1": "An analysis that asks for no verified domain calls it, from hand-written code outside the opt-in domains. "
    "No call site is flagged, and every result of the calling functions derives from an extracted call.",
    "A2": "The same, where every calling function belongs to the opt-in verified domains "
    "(`plugins/verified_eva_domains/`), or only analyses that ask for a verified domain call it.",
    "B": "An analysis calls it, and a call site is flagged, or a calling function has a result that does not derive "
    "from an extracted call, or the operation is only passed on as a function, or the audit finds no call site in "
    "hand-written code.",
    "C": "No analysis calls it across its module's interface, or every call site passes constants or made-up data or "
    "drops the result, or the fork holds no module of the stage. The stage has a differential report.",
    "D": "The same, in a stage that has no differential report.",
}
SUITES = {
    "harness": "The fork's assessment",
    "ptests": "The upstream test suites",
    "fc_certc": "fc-certc on the `cil-clight-bridge` showcase",
}
KIND_COLUMNS = (
    ("analysis_default", "Analyses asking for no verified domain"),
    ("analysis_verified_domain", "Analyses asking for a verified domain"),
    ("analysis_test_module", "Analyses driven by an upstream test module"),
    ("loaded_code", "Processes loading other OCaml code (probes)"),
    ("other", "Other processes"),
)
CLASS_FORMULA = (
    "stage operations of this class under the rule of `tools/ledger/liveness.py`, computed from this record and "
    f"`{AUDIT}`"
)


# Why an operation has no class, by the reason code `liveness.py` gives it.
UNCLASSIFIED = {
    "constant": "constants, which a call counter cannot see",
    "not_in_the_interface": "operations that are no top-level function of the measured interface",
    "not_measured": "operations of a stage whose extracted files are not those measured",
    "no_record": "operations for which no measurement exists",
}


def unclassified(reasons: dict[str, int]) -> str:
    """In words, why the operations counted by `reasons` (reason code -> count) have no class."""
    return "; ".join(UNCLASSIFIED[code] for code in UNCLASSIFIED if reasons.get(code)) or "no reason recorded"


def _stage_unclassified(stage_live: dict[str, Any]) -> dict[str, int]:
    found: dict[str, int] = {}
    for operation in stage_live.get("operations", {}).values():
        if operation["class"] == "unmeasured":
            found[operation["reason"]] = found.get(operation["reason"], 0) + 1
    return found


def _plural(count: int, noun: str) -> str:
    return noun if count == 1 else f"{noun}s"


def class_figures(live: dict[str, Any], fig: Any) -> dict[str, str]:
    """The class totals as printed figures (the same strings serve the README and the section)."""
    return {
        name: fig.add(f"liveness.class.{name}", live["classes"][name], COVERAGE, CLASS_FORMULA, kind="relayed")
        for name in liveness.CLASSES
    }


def checkout(live: dict[str, Any]) -> tuple[str, dict[str, Any] | None]:
    """Whether the measured tree is the fork's published branch, as the two records state it.

    `published`: both records read the same commit, no tracked file differed from it, and it was
    `origin/verified-main` in the measuring checkout. `local`: they name a commit, and not that.
    `unrecorded`: a record names no commit (taken before the field existed)."""
    found = live.get("fork_checkout") or {}
    coverage, wiring_ = found.get("coverage"), found.get("wiring")
    if not coverage or not wiring_:
        return "unrecorded", None
    if (
        coverage == wiring_
        and coverage["tracked_changes"] == 0
        and coverage["commit"] == coverage["origin_verified_main"]
    ):
        return "published", coverage
    return "local", coverage


def readme_row(live: dict[str, Any], own: str, fig: Any) -> str:
    """The row `Use inside Frama-C` of the README headline. `own` is the printed count of stage operations."""
    records = f"[`./{COVERAGE}`](./{COVERAGE}), [`./{AUDIT}`](./{AUDIT})"
    if not live["measured"]:
        return f"| **Use inside Frama-C** | No class is computed: {live['why_not']} | {records} |"
    figures = class_figures(live, fig)
    taken = fig.add("liveness.taken_on", live["taken_on"]["coverage"], COVERAGE, "`taken_on` field", kind="relayed")
    state, read = checkout(live)
    if state == "published" and read:
        commit = fig.add(
            "liveness.fork_commit", read["commit"][:10], COVERAGE, "`fork_checkout.commit`", kind="relayed"
        )
        where = (
            f"on commit {commit} of the {FORK}, the head of its published branch `verified-main` in the checkout "
            "that was measured"
        )
    elif state == "local":
        where = f"in a local checkout of the {FORK} that is not its published branch (see the method)"
    else:
        where = (
            f"in the working tree of a local checkout of the {FORK}, which the records identify by a content digest "
            "and by no commit (so not necessarily the fork's published branch)"
        )
    return (
        f"| **Use inside Frama-C** | Measured on {taken} {where}, "
        f"while its own assessment and the upstream test suites ran. Of the {own} stage operations: {figures['A1']} class A1 (called by analyses in the default "
        "configuration, with no hand-written result beside the extracted one in the calling function), "
        f"{figures['A2']} class A2 (the same inside a verified Eva domain that an analysis must ask for), "
        f"{figures['B']} class B (called by analyses, next to hand-written logic or from a flagged call site), "
        f"{figures['C']} class C (not called by any analysis across their module's interface, or only with constants; "
        f"their stage has a differential report) and {figures['D']} class D. {figures['unmeasured']} have no class: "
        f"{unclassified(live['reasons'].get('unmeasured', {}))}. The classes describe what those suites exercise "
        f"([method, limits and per-stage table](./docs/TCB_AND_BRIDGES.md#{ANCHOR})) | {records} |"
    )


def headline_clause(live: dict[str, Any]) -> str:
    return (
        "the row *Use inside Frama-C* says what a measurement of the fork found of their use"
        if live["measured"]
        else "what the fork does with them is not measured"
    )


def index_cell(stage_live: dict[str, Any], live: dict[str, Any]) -> str:
    """`A1 / A2 / B / C` of one stage, for the stage index."""
    if not live["measured"] or stage_live["stale"]:
        return "-"
    classes = stage_live["classes"]
    return " / ".join(str(classes[name]) for name in ("A1", "A2", "B", "C"))


def scope_sentence(directory: str, stage_live: dict[str, Any], live: dict[str, Any], fig: Any) -> str:
    """What the scope box of a stage README says of its operations inside the fork."""
    # No fragment in the link: some stage tests resolve every relative link as a file path.
    method = f"method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *{TITLE}*"
    if not live["measured"]:
        return f"No class is computed for them inside the verified fork: {live['why_not']}."
    classes = stage_live["classes"]

    def add(name: str, value: int, formula: str) -> str:
        return str(fig.add(f"scope.{directory}.liveness.{name}", value, COVERAGE, formula, kind="relayed"))

    if not stage_live["in_the_fork"]:
        held = add(classes["C"] and "C" or "D", classes["C"] or classes["D"], CLASS_FORMULA)
        tie = "the stage has a differential report" if classes["C"] else "the stage has no differential report"
        return (
            f"The verified fork holds no module of this stage: its {held} operations are class "
            f"{'C' if classes['C'] else 'D'} ({tie}; {method})."
        )
    if stage_live["stale"]:
        return (
            "The extracted files of this stage changed after the verified fork was measured: no class is computed "
            f"until the measurement is taken again ({method})."
        )
    parts = [f"{add(name, classes[name], CLASS_FORMULA)} class {name}" for name in SHOWN if classes[name]]
    text = "In the verified fork, of these operations: " + ", ".join(parts)
    if classes["unmeasured"]:
        constants = add(
            "unmeasured",
            classes["unmeasured"],
            "stage operations that are constants or that the measurement cannot see",
        )
        text += f"; {constants} not classified ({unclassified(_stage_unclassified(stage_live))})"
    text += f" ({method})."
    if stage_live["single_input"]:
        same = add(
            "single_input",
            stage_live["single_input"],
            "operations of classes A1, A2 and B whose counted calls in analyses all had the same argument hash",
        )
        text += f" {same} of the operations that analyses call received the same arguments in every counted call."
    beside = len(stage_live["called_not_exported"])
    if beside:
        named = add(
            "called_not_exported",
            beside,
            "functions of the stage's extracted modules called in an analysis that are no exported operation",
        )
        text += (
            f" Analyses also call {named} {_plural(beside, 'function')} of the extracted module that the `Extraction` "
            "command does not name."
        )
    return text


def section(
    live: dict[str, Any],
    registry: list[dict[str, Any]],
    stages: dict[str, dict[str, Any]],
    replayed: dict[str, Any],
    fig: Any,
) -> str:
    """The section of docs/TCB_AND_BRIDGES.md: method, classes, limits and the per-stage table.

    `replayed` is the ledger's summary of the last offline replay of the differential scripts."""
    lines = [f"### {TITLE}", ""]
    if not live["measured"]:
        return "\n".join([*lines, f"No class is computed: {live['why_not']}."])
    coverage, audit = live["coverage"], live["wiring"]
    totals, compared = coverage["totals"], coverage["compared_with_the_uninstrumented_build"]

    def cov(key: str, value: int | str, formula: str) -> str:
        return str(fig.add(f"liveness.coverage.{key}", value, COVERAGE, formula, kind="relayed"))

    def aud(key: str, value: int | str, formula: str) -> str:
        return str(fig.add(f"liveness.wiring.{key}", value, AUDIT, formula, kind="relayed"))

    digest = cov("manifest_digest", live["manifest_digest"][:12], "first 12 digits of `manifest_digest`")
    image = cov("image", live["image"]["coverage"][:19], "first digits of `image`")
    state, read = checkout(live)
    compare = "`python3 tools/ledger/coverage_instrument.py digest --root TREE` prints the digest of another tree, to compare."
    if state == "published" and read:
        which = (
            f"That state is commit {cov('fork_commit', read['commit'][:10], '`fork_checkout.commit`')} of the fork "
            "with no tracked file changed, which was the head of `origin/verified-main` in the checkout that was "
            "measured; both records name it."
        )
    elif state == "local" and read:
        which = (
            f"The records name commit {cov('fork_commit', read['commit'][:10], '`fork_checkout.commit`')} of the "
            f"fork with {cov('fork_tracked_changes', read['tracked_changes'], '`fork_checkout.tracked_changes`')} "
            "tracked files changed from it, or two different commits: the measured state is not the fork's "
            f"published branch `verified-main`. {compare}"
        )
    else:
        which = (
            "That state is the working tree of a local checkout of the fork, packed as it stood on disk. The records "
            "identify it only by that digest, computed over the checksums its manifest lists and its patched files, "
            "and name no commit: they do not show that it is the state of the fork's published branch `verified-main`. "
            + compare
        )
    certc = compared.get("fc_certc")
    if totals["functions_not_instrumented"]:
        outside = (
            f"{cov('functions_not_instrumented', totals['functions_not_instrumented'], 'functions of a directory no run instrumented')} "
            "of them, in a directory that the fork does not build with dune (`verified/fc_certc`) and that no run "
            "instrumented, are not counted. "
        )
    elif certc:
        outside = (
            "The fork builds one directory (`verified/fc_certc`) with a script of its own, and neither suite runs its "
            "validator: its calls were counted on a workload of its own, the showcase of `cil-clight-bridge` in this "
            "repository certified by the fork's copy of fc-certc "
            "([`../tools/ledger/coverage_certc.py`](../tools/ledger/coverage_certc.py)), whose report was the same "
            "with and without the wrappers. Its processes are not analyses. "
        )
    else:
        outside = ""
    lines += [
        f"What the {FORK} does with each stage operation was measured on one state of it (manifest content digest "
        f"{digest}, image {image}, Frama-C {cov('frama_c', live['frama_c'], '`frama_c` field')}), in two ways. "
        + which,
        "",
        f"**Calls** ([`../{COVERAGE}`](../{COVERAGE}), taken {cov('taken_on', live['taken_on']['coverage'], '`taken_on` field')} "
        "by [`../tools/ledger/coverage_run.py`](../tools/ledger/coverage_run.py)). A generated wrapper around every "
        "extracted module counted the calls that cross its interface while the fork's assessment and the upstream test "
        f"suites ran. The {cov('modules', totals['modules'], 'extracted interfaces listed by the manifest of the fork')} "
        f"extracted interfaces declare {cov('functions', totals['functions'], 'top-level functions they declare')} "
        f"top-level functions in {cov('directories', totals['directories'], 'directories holding them')} directories. "
        + outside
        + (
            f"The {cov('values_in_nested_modules', totals['values_in_nested_modules'], 'val declarations inside nested modules of the interfaces')} "
            "values declared in nested modules have no entry. "
            if "values_in_nested_modules" in totals
            else "Values declared in nested modules have no entry. "
        )
        + "Processes that wrote counts, by distinct command line:",
        "",
        "| Suite | " + " | ".join(title for _, title in KIND_COLUMNS) + " |",
        "| :--- |" + " ---: |" * len(KIND_COLUMNS),
    ]
    for suite, facts in sorted(coverage["suites"].items()):
        cells = {kind: facts["distinct_command_lines"].get(kind, 0) for kind, _ in KIND_COLUMNS}
        fig.record(
            f"liveness.coverage.suite.{suite}",
            cells,
            COVERAGE,
            "`suites.<name>.distinct_command_lines`: processes by kind, as the collector reads their command line",
            kind="relayed",
        )
        lines.append(
            f"| {SUITES.get(suite, suite)} | " + " | ".join(f"{cells[kind]:,}" for kind, _ in KIND_COLUMNS) + " |"
        )
    different = ", ".join(f"`{name}`" for name in compared["sections_different"])
    cases = compared["upstream_suites"].get("total_cases", 0)
    naming = len(coverage.get("upstream_test_files_naming_extracted_code", []))
    lines += [
        "",
        "Only the first three kinds count as an analysis: `frama-c` given a C source. A probe that loads its own OCaml "
        "code and calls an extracted function directly is not one. An analysis that an upstream test module drives "
        "counts: the collector found "
        f"{cov('upstream_tests_naming_extracted_code', naming, 'OCaml and dune files of the upstream test directories that name an extracted module or core library')} "
        "files of the upstream test directories that name an extracted module (a record with any is refused), so such "
        "a module reaches extracted code only through Frama-C's own functions. "
        f"{cov('only_with_a_test_module', totals['functions_called_in_an_analysis_only_with_a_test_module'], 'functions called in an analysis only when an upstream test module drives it')} "
        "functions are called in an analysis only when such a module drives it. Before the wrappers were generated, the "
        "same tree was built and assessed as it is; the instrumented build then gave the same tallies in "
        f"{cov('sections_identical', compared['sections_identical'], 'sections of the fork assessment whose tallies equal those of the uninstrumented build')} "
        f"sections of the assessment and on each of the {cov('upstream_cases', cases, 'cases of the upstream suites, compared one by one with the uninstrumented build')} "
        f"cases of the upstream suites. It differed in {different or 'none'}"
        + (", the audit that rejects an instrumented tree by design." if different else ".")
        + _second_run(coverage.get("second_run"), cov),
        "",
        f"**Call sites** ([`../{AUDIT}`](../{AUDIT}), taken {aud('taken_on', live['taken_on']['wiring'], '`taken_on` field')} "
        "by [`../tools/ledger/wiring_audit.py`](../tools/ledger/wiring_audit.py)). The typed trees of a build of the "
        f"fork ({aud('typed_trees', audit['inputs']['typed_trees_read'], 'typed trees (.cmt) read')}) were read for "
        f"what {aud('sources', audit['inputs']['hand_written_sources'], 'hand-written sources of the build')} hand-written "
        f"sources do with extracted functions: {aud('call_sites', audit['totals']['call_sites'], 'applications of an extracted function')} "
        f"applications of {aud('applied', audit['totals']['extracted_functions_applied'], 'extracted functions applied at least once')} "
        f"functions, {aud('flagged', audit['totals']['flagged_sites'], 'sites flagged by a rule')} flagged sites (constant "
        "or made-up arguments, a dropped result, a binding over an earlier definition of the same name, a record built "
        "partly from constants), and "
        f"{aud('native', audit['totals']['values_with_a_native_result'], 'calling functions with a result that derives from no extracted call')} "
        f"of {aud('callers', audit['totals']['values_calling_an_extracted_function'], 'functions that call an extracted function')} "
        "calling functions with a result that derives from no extracted call. The audit is static: a call it accepts "
        "may never run.",
        "",
        "The class of a stage operation is computed from both records by "
        "[`../tools/ledger/liveness.py`](../tools/ledger/liveness.py). A module that the fork holds in two libraries is "
        "measured in each, and the better class is counted.",
        "",
        "| Class | Stage operations | Rule |",
        "| :-: | ---: | :--- |",
    ]
    figures = class_figures(live, fig)
    lines += [f"| {name} | {figures[name]} | {RULE[name]} |" for name in SHOWN]
    lines.append(
        f"| - | {figures['unmeasured']} | Not classified: {unclassified(live['reasons'].get('unmeasured', {}))}. |"
    )
    reasons = live["reasons"].get("C", {})

    def reason(key: str, formula: str) -> str:
        return str(fig.add(f"liveness.reason.C.{key}", reasons.get(key, 0), COVERAGE, formula, kind="relayed"))

    absent = sum(1 for s in registry if not stages[s["dir"]]["operations"]["liveness"]["in_the_fork"])
    differential = replayed["kinds"]["differential"]
    unsettled = {
        entry["stage"] if isinstance(entry, dict) else entry
        for key in ("not_passed", "inputs_changed_since_the_replay", "not_replayed")
        for entry in differential[key]
    }
    with_c = [s for s in registry if stages[s["dir"]]["operations"]["liveness"]["classes"]["C"]]
    failing = [s for s in with_c if s["dir"] in unsettled]
    lines += [
        "",
        f"Of the class C operations, {reason('not_called', 'class C operations that no analysis calls across their interface')} "
        "are not called by any analysis across their module's interface, "
        f"{reason('every_application_not_live', 'class C operations whose every application is flagged as not carrying the data of the program')} "
        "are called by analyses but only from call sites that pass constants or made-up data or drop the result, and "
        f"{reason('absent', 'operations of the stages of which the fork holds no module')} belong to the "
        f"{fig.add('liveness.stages_absent', absent, COVERAGE, 'stages of which the manifest of the fork lists no module', kind='relayed')} "
        "stages of which the fork holds no module.",
        "",
        "Class C says that the stage has a differential report, not that the report tests the operation. Of the "
        f"{fig.add('liveness.stages_with_class_c', len(with_c), COVERAGE, 'stages with at least one class C operation', kind='relayed')} "
        "stages with class C operations, the differential script of "
        f"{fig.add('liveness.stages_with_class_c_not_replayed', len(failing), replayed['path'], 'of those, stages whose differential script has no passed replay on its current inputs', kind='relayed')} "
        "has no passed offline replay on its current inputs ([Replay of the stage scripts](#replay-of-the-stage-scripts))"
        + (": " + ", ".join(f"`{s['core']}`" for s in failing) + "." if failing else "."),
        "",
        "What the classes do not say:",
        "",
        "- They describe what the fork's assessment and the upstream test suites exercise, not every program.",
        "- Only calls that cross the interface of an extracted module are counted. An operation that runs only as a "
        "helper of another function of its module reads as not called, and so does one whose work another module's "
        "copy of the same definition does at run time.",
        "- A1 and A2 say that no branch of a calling function bypasses the extracted code. A hand-written function "
        "applied to an extracted result still derives from it: they do not say that no hand-written logic surrounds "
        "the call.",
        "- The audit reads each call site on its own. A value built from constants under a name and then passed to "
        "an operation is not recognised as a constant. "
        f"{fig.add('liveness.single_input', live['single_input'], COVERAGE, 'operations of classes A1, A2 and B whose counted calls in analyses all had the same argument hash', kind='relayed')} "
        "operations of classes A1, A2 and B received the same arguments in every counted call (a process keeps at "
        f"most {cov('cap', coverage_cap(live), '`distinct_inputs_cap_per_process` field')} distinct argument hashes "
        "per function).",
        "- Models of upstream behaviour (extraction roots whose name contains `upstream` or `buggy`) are not "
        "classified; "
        f"{fig.add('liveness.upstream_models_called', live['upstream_models_called'], COVERAGE, 'models of upstream behaviour called in an analysis', kind='relayed')} "
        "of them are called by an analysis.",
        "",
        f"{fig.add('liveness.counted_under_another_name', live['counted_under_another_name'], COVERAGE, 'operations that extraction defines as another top-level function of their module, counted under that name', kind='relayed')} "
        "operations were counted under another name of the same function: extraction defines `api_f` as `f`, and the "
        "fork calls `f`. Analyses also call "
        f"{fig.add('liveness.called_not_exported', live['called_not_exported'], COVERAGE, 'functions of the extracted modules called in an analysis that are no exported operation of their stage', kind='relayed')} "
        "functions of the extracted modules that no `Extraction` command names; they are listed per stage in "
        "`ledger/stages/*.json` (`operations.liveness.called_not_exported`) and have no class.",
        "",
        "| # | Core | Stage operations | A1 | A2 | B | C | D | Not classified | Same arguments in every call | Called, not exported |",
        "| :-: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for s in registry:
        stage_live = stages[s["dir"]]["operations"]["liveness"]
        classes = stage_live["classes"]
        cells = {
            "operations": sum(classes.values()),
            **classes,
            "single_input": stage_live["single_input"],
            "called_not_exported": len(stage_live["called_not_exported"]),
        }
        fig.record(f"liveness.stage.{s['dir']}", cells, COVERAGE, CLASS_FORMULA, kind="relayed")
        note = "" if stage_live["in_the_fork"] else " (not in the fork)"
        note = " (files changed since the measurement)" if stage_live["stale"] else note
        lines.append(
            f"| {s['number']} | `{s['core']}`{note} | {cells['operations']} | "
            + " | ".join(str(classes[name]) for name in SHOWN)
            + f" | {classes['unmeasured']} | {cells['single_input']} | {cells['called_not_exported']} |"
        )
    return "\n".join(lines)


def _second_run(second: dict[str, Any] | None, cov: Any) -> str:
    if not second:
        return " No second run was compared with this one."
    differing = cov(
        "second_run.call_counts_differing",
        second["call_counts_differing"],
        "functions whose raw call counts differ between the two runs",
    )
    compared = cov(
        "second_run.functions_compared", second["functions_compared"], "functions compared between the two runs"
    )
    return (
        f" A second run on the same tree agreed, for each of the {compared} counted functions, on which kinds of "
        f"process call it and on whether an analysis gave it one argument tuple only; the raw call counts of {differing} "
        "functions differed."
    )


def coverage_cap(live: dict[str, Any]) -> int:
    return int(live["coverage"]["distinct_inputs_cap_per_process"])
