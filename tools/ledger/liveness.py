"""The class of every exported operation, computed from the two measurements of the verified fork.

Inputs, both committed records produced on a machine that has the fork and its image:

  * `ledger/live_coverage.json`: which extracted functions are called across their module's
    interface while the fork's assessment and the upstream test suites run (`live_coverage.py`);
  * `ledger/wiring_audit.json`: how hand-written code of the fork calls extracted functions, read
    from the typed trees of a build (`wiring.py`).

The classes are those of docs/ALIGNMENT_PLAN.md. What each one means here is exactly the rule
below, no more.

  unmeasured  the operation is a constant (nothing calls a constant), or is not a top-level function
              of the measured interface, or the stage's extracted files are no longer those measured,
              or the two records describe different states of the fork
  D           no analysis calls it across its module's interface, and the stage has no differential
              report
  C           no analysis calls it across its module's interface, or every application of it passes
              constants or made-up data or drops the result; the stage has a differential report
  B           an analysis calls it, and at least one of: an application is flagged by the audit, a
              value that calls it has a result that does not derive from an extracted call, the
              calling value is bound over an earlier definition of the same name, it is only passed
              on as a function, or the audit found no call site in hand-written code
  A2          an analysis calls it, none of the above, and either every value that calls it belongs
              to the opt-in verified domains or only analyses that ask for a verified domain call it
  A1          the same, with a calling value outside the opt-in verified domains and a call in an
              analysis that asks for no verified domain

Two conventions:

  * An operation that extraction defined as another top-level function of its module
    (`let api_f = f`) is that function: calls and call sites under either name are its own.
  * A module that the fork holds in two libraries is measured in each. An operation gets the class
    of each copy, and the stage counts the better one; `copies` keeps both.

Limits, which the rendered documents repeat:

  * "An analysis" is a `frama-c` process of the fork's assessment or of the upstream test suites
    that is given a C source and loads no OCaml code from its command line, other than a test
    module of upstream Frama-C: a probe that calls an extracted function directly does not count.
    The classes describe what those suites exercise.
  * Only calls that cross the interface of an extracted module are counted. An operation that runs
    only as a helper of another function of its own module is reported as not called (C or D), and
    so is one whose work another module's copy of the same definition does at run time.
  * "Derives from an extracted call" is data flow inside one value: a hand-written function applied
    to an extracted result still derives from it. `A1` and `A2` therefore say that no branch of a
    calling value bypasses the extracted code, not that no hand-written logic surrounds it.
  * The audit reads each application on its own. A value built from constants under a name and then
    passed to the operation is not recognised as a constant; `single_input` marks the operations
    whose every counted call had the same arguments.
"""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path
from typing import Any

import ledgerlib
import live_coverage
import wiring

CLASSES = ("A1", "A2", "B", "C", "D", "unmeasured")
RANK = {name: position for position, name in enumerate(CLASSES)}
ANALYSES = live_coverage.ANALYSES
DEFAULT = live_coverage.DEFAULT
# Rules of the audit under which a call site does not carry the program's data through the core.
BLOCKING = (
    *wiring.NOT_LIVE_RULES,
    "identical_arms",
    "shadowed_binding",
    "partly_synthetic_arguments",
    "partly_constant_record",
)
# Where the fork keeps the Eva domains that an analysis must ask for (`-eva-domains verified-*`).
OPT_IN = ("plugins/verified_eva_domains/",)


def _merge(found: list[dict[str, Any]]) -> dict[str, Any]:
    """The audit entries of the names of one function, as one."""
    flagged: Counter[str] = Counter()
    callers: list[dict[str, Any]] = []
    for item in found:
        flagged.update(item["flagged"])
        callers.extend(item["callers"])
    return {
        "call_sites": sum(item["call_sites"] for item in found),
        "references": sum(item["references"] for item in found),
        "flagged": flagged,
        "callers": callers,
        "not_live_applications": sum(item["not_live_applications"] for item in found),
    }


def static_index(record: dict[str, Any] | None) -> dict[tuple[str, str, str], dict[str, Any]]:
    """(library, module file stem, function) -> what the audit found for that copy of the function."""
    index = {}
    for function in (record or {}).get("functions", []):
        parts = function["callee"].split(".")
        library = parts[0][:1].lower() + parts[0][1:] if len(parts) > 2 else ""
        index[(library, parts[-2][:1].lower() + parts[-2][1:], parts[-1])] = function
    return index


def classify(measured: dict[str, Any] | None, static: dict[str, Any] | None, has_differential: bool) -> dict[str, Any]:
    """Class of one operation in one library. `measured` is its entry of `live_coverage.build`, None when the fork
    lacks the stage; `static` is `_merge` of its audit entries, None when the audit names it nowhere."""
    not_live = "C" if has_differential else "D"
    if measured is None:
        return {"class": not_live, "reason": "absent", "why": "the fork holds no module of this stage"}
    if not measured["measured"]:
        if measured.get("value"):
            return {"class": "unmeasured", "reason": "constant", "why": "a constant: nothing calls it"}
        if measured.get("not_in_the_interface"):
            return {
                "class": "unmeasured",
                "reason": "not_in_the_interface",
                "why": "not a top-level function of the measured interface",
            }
        return {
            "class": "unmeasured",
            "reason": "not_measured",
            "why": "the stage's extracted files are not those measured, or were not built",
        }
    calls = measured["calls"]
    in_analyses = {kind: calls[kind] for kind in ANALYSES if calls.get(kind)}
    if not in_analyses:
        others = sorted(kind for kind in calls if calls[kind])
        why = "no analysis calls it across its module's interface" + (
            f"; called only by {' and '.join(others)} processes" if others else ""
        )
        return {"class": not_live, "reason": "not_called", "why": why}
    out: dict[str, Any] = {"calls": in_analyses}
    if max(measured["distinct_inputs"].get(kind, 0) for kind in ANALYSES) == 1:
        out["single_input"] = True
    if static is None or not static["references"]:
        return {
            "class": "B",
            "reason": "no_call_site",
            # Reached through something the audit does not resolve to this function: an `include`,
            # a functor argument, a first-class module, or another extracted module.
            "why": "called during analyses; the audit found no call site in hand-written code",
            **out,
        }
    if 0 < static["call_sites"] <= static["not_live_applications"]:
        return {
            "class": not_live,
            "reason": "every_application_not_live",
            "why": "every application passes constants or made-up data, or drops the result",
            "flagged": dict(sorted(static["flagged"].items())),
            **out,
        }
    reasons = []
    blocking = {rule: n for rule, n in sorted(static["flagged"].items()) if rule in BLOCKING}
    if blocking:
        reasons.append("applications flagged: " + ", ".join(f"{rule} ({n})" for rule, n in blocking.items()))
    native = sum(1 for caller in static["callers"] if caller.get("results_native", 0) > 0)
    if native:
        reasons.append(f"{native} of {len(static['callers'])} calling values have a result not derived from it")
    passed_on = sum(1 for caller in static["callers"] if "results_core" not in caller or not caller["sites"])
    if passed_on:
        reasons.append(f"passed on as a function by {passed_on} values")
    if reasons:
        return {"class": "B", "reason": "hand_written_beside", "why": "; ".join(reasons), **out}
    opt_in_only = all(caller["file"].startswith(OPT_IN) for caller in static["callers"])
    if any(kind in in_analyses for kind in DEFAULT) and not opt_in_only:
        return {
            "class": "A1",
            "reason": "default",
            "why": "called in analyses that ask for no verified domain; "
            "no branch of a calling value bypasses the extracted code",
            **out,
        }
    return {
        "class": "A2",
        "reason": "opt_in_callers" if opt_in_only else "verified_domain_only",
        "why": (
            "every calling value belongs to the opt-in verified domains"
            if opt_in_only
            else "called only in analyses that ask for a verified domain"
        )
        + "; no branch of a calling value bypasses the extracted code",
        **out,
    }


def _in_a_copy(
    copy: dict[str, Any], name: str, index: dict[tuple[str, str, str], dict[str, Any]], has_differential: bool
) -> dict[str, Any]:
    """Class of one operation in one library's copy of its module."""
    measured = copy["operations"][name]
    same = [name, *measured.get("same_function_as", [])]
    found = [index[(copy["library"], copy["module"], n)] for n in same if (copy["library"], copy["module"], n) in index]
    result = classify(measured, _merge(found) if found else None, has_differential)
    if measured.get("counted_under"):
        result["counted_under"] = measured["counted_under"]
    return result


def load_wiring(root: Path) -> dict[str, Any] | None:
    path = root / wiring.REPORT
    return json.loads(ledgerlib.read_text(path)) if path.exists() else None


def build(root: Path, stages: list[dict[str, Any]]) -> dict[str, Any]:
    """Per stage directory: the class of every exported operation, and the counts per class.

    `stages` are the ledger's stage records (`dir`, `operations`).
    """
    names = {stage["dir"]: stage["operations"]["stage_operations"] for stage in stages}
    covered = live_coverage.build(root, names)
    audit = load_wiring(root)
    state: dict[str, Any] = {
        "coverage_record": covered["path"] if covered["recorded"] else None,
        "wiring_record": wiring.REPORT if audit else None,
    }
    if not covered["recorded"] or audit is None:
        state["measured"] = False
        state["why_not"] = "a record of the fork is missing"
    elif covered["manifest_digest"] != audit["manifest_digest"]:
        state["measured"] = False
        state["why_not"] = "the two records describe different states of the fork (manifest digests differ)"
    else:
        state["measured"] = True
        state["manifest_digest"] = audit["manifest_digest"]
        state["image"] = {"coverage": covered["image"], "wiring": audit["image"]}
        state["taken_on"] = {"coverage": covered["taken_on"], "wiring": audit["taken_on"]}
        state["frama_c"] = covered["frama_c"]
        # Which commit of the fork each record read (absent from records taken before it was recorded).
        state["fork_checkout"] = {"coverage": covered.get("fork_checkout"), "wiring": audit.get("fork_checkout")}
    index = static_index(audit) if state["measured"] else {}
    by_stage: dict[str, Any] = {}
    for stage in stages:
        directory = stage["dir"]
        has_differential = (root / directory / "diff" / "diff_report.json").is_file()
        entry = covered["by_stage"].get(directory) if state["measured"] else None
        copies = entry["copies"] if entry else []
        operations: dict[str, Any] = {}
        for name in names[directory]:
            if not state["measured"]:
                operations[name] = {"class": "unmeasured", "reason": "no_record", "why": state["why_not"]}
            elif entry is None or not entry["in_the_fork"]:
                operations[name] = classify(None, None, has_differential)
            elif not copies:
                operations[name] = classify({"measured": False}, None, has_differential)
            else:
                per_copy = {copy["library"]: _in_a_copy(copy, name, index, has_differential) for copy in copies}
                best = min(per_copy.values(), key=lambda result: RANK[result["class"]])
                operations[name] = (
                    {**best, "copies": {library: result["class"] for library, result in sorted(per_copy.items())}}
                    if len(per_copy) > 1
                    else best
                )
        counts = Counter(operation["class"] for operation in operations.values())
        # Functions of the stage's modules that analyses call although the stage does not export them.
        models = set(stage["operations"].get("upstream_models", []))
        beside = {name for copy in copies for name in copy["called_in_an_analysis_not_exported"]}
        by_stage[directory] = {
            "in_the_fork": bool(entry and entry["in_the_fork"]),
            "stale": bool(entry and entry.get("stale")),
            "has_differential_report": has_differential,
            "modules": entry["modules"] if entry else [],
            "classes": {name: counts.get(name, 0) for name in CLASSES},
            "single_input": sum(1 for operation in operations.values() if operation.get("single_input")),
            "counted_under_another_name": sum(1 for operation in operations.values() if "counted_under" in operation),
            "called_not_exported": sorted(beside - models),
            "upstream_models_called": sorted(beside & models),
            "operations": operations,
        }
    totals: Counter[str] = Counter()
    reasons: dict[str, Counter[str]] = {name: Counter() for name in CLASSES}
    for entry in by_stage.values():
        totals.update(entry["classes"])
        for operation in entry["operations"].values():
            reasons[operation["class"]][operation["reason"]] += 1
    return {
        **state,
        "classes": {name: totals.get(name, 0) for name in CLASSES},
        "reasons": {name: dict(sorted(found.items())) for name, found in reasons.items() if found},
        "single_input": sum(entry["single_input"] for entry in by_stage.values()),
        "counted_under_another_name": sum(entry["counted_under_another_name"] for entry in by_stage.values()),
        "called_not_exported": sum(len(entry["called_not_exported"]) for entry in by_stage.values()),
        "upstream_models_called": sum(len(entry["upstream_models_called"]) for entry in by_stage.values()),
        "stages_in_the_fork": sum(1 for entry in by_stage.values() if entry["in_the_fork"]),
        "stages_stale": sorted(directory for directory, entry in by_stage.items() if entry["stale"]),
        "coverage": {
            key: covered[key]
            for key in (
                "suites",
                "totals",
                "process_kinds",
                "method",
                "distinct_inputs_cap_per_process",
                "upstream_test_files_naming_extracted_code",
                "compared_with_the_uninstrumented_build",
                "second_run",
            )
            if key in covered
        },
        "wiring": {key: audit[key] for key in ("inputs", "totals", "rules", "method")} if audit else {},
        "by_stage": by_stage,
    }
