#!/usr/bin/env python3
"""Which extracted functions the verified fork calls while it analyses programs, as the ledger reads it.

    python tools/ledger/coverage_run.py --fork ../frama-c-verified --image IMAGE --out-dir DIR
    python tools/ledger/live_coverage.py --import DIR [--second OTHER/live_coverage.json]

`coverage_run.py` measures it in a container without network: a generated wrapper around every
extracted module counts the calls that cross its interface while the fork's assessment and the
upstream test suites run (`coverage_instrument.py`). `--import` reduces that run to
`ledger/live_coverage.json`, which is committed here because the ledger build cannot run the fork:
it only reads the record. A run whose instrumented build did not give the tallies of the
uninstrumented one is refused. With `--second`, the report of another run on the same tree is
compared with the imported one: the import is refused unless both agree, for every function, on
which kinds of process call it and on whether an analysis gave it one argument tuple only. Raw call
counts may differ between runs (hash tables keyed by addresses do not iterate in a fixed order) and
are only counted.

A measurement speaks for a stage only while the stage's extracted files are the ones that were
measured. The record carries the SHA-256 of both files of every module, and `build` compares them
with the files of this repository: a module whose files changed is reported as `stale`, and no
call count of it is used.

What a count means, and what it does not, is stated in the record (`method`, `process_kinds`):
only calls that cross a module's interface are counted, and only a process that runs `frama-c` on
a C source counts as an analysis, provided the only OCaml code it loads from its command line is a
test module of upstream Frama-C.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import ledgerlib

RECORD = "ledger/live_coverage.json"
ANALYSES = ("analysis_default", "analysis_verified_domain", "analysis_test_module")
# The analyses that ask for no verified domain.
DEFAULT = ("analysis_default", "analysis_test_module")
COPIED = (
    "manifest_digest",
    "image",
    "frama_c",
    "taken_on",
    "upstream_base_commit",
    "method",
    "process_kinds",
    "distinct_inputs_cap_per_process",
    "suites",
    "totals",
    "upstream_test_directories",
    "upstream_test_files_naming_extracted_code",
)


def agreement(first: dict[str, Any], second: dict[str, Any]) -> dict[str, Any]:
    """Where two runs on one tree differ in what a class is computed from, and in raw counts."""
    if first["manifest_digest"] != second["manifest_digest"] or first["schema"] != second["schema"]:
        raise SystemExit("coverage: the second run is not a run of the same collector on the same tree")

    def rows(report: dict[str, Any]) -> dict[str, dict[str, Any]]:
        return {
            f"{row['directory']}/{row['module']}.{row['function']}": row
            for row in report["functions"]
            if row["instrumented"]
        }

    def one_input(row: dict[str, Any]) -> set[str]:
        return {kind for kind, count in row["distinct_inputs"].items() if count == 1 and kind in ANALYSES}

    a, b = rows(first), rows(second)
    if set(a) != set(b):
        raise SystemExit("coverage: the two runs do not declare the same functions")
    return {
        "functions_compared": len(a),
        "called_by_other_kinds_of_process": sorted(key for key in a if set(a[key]["calls"]) != set(b[key]["calls"])),
        "one_input_marks_differing": sorted(key for key in a if one_input(a[key]) != one_input(b[key])),
        "call_counts_differing": sum(1 for key in a if a[key]["calls"] != b[key]["calls"]),
        "taken_on": second["taken_on"],
    }


def reduce(
    report: dict[str, Any],
    comparison: dict[str, Any],
    second: dict[str, Any] | None = None,
    certc: dict[str, Any] | None = None,
    checkout: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """The run's report with one entry per module: what was called, what never was, what cannot be.

    `comparison` is what `coverage_run.py` found when it compared the instrumented build with the
    uninstrumented one; a run that changed a tally is not a measurement and is refused. `second`
    is the report of another run on the same tree, if one was made: see `agreement`. `certc` is the
    comparison of `coverage_certc.py`, required exactly when the report has the suite `fc_certc`.
    `checkout` is `fork_checkout.json` of `coverage_run.py`: the commit the run read.
    """
    if report.get("schema") != 3:
        raise SystemExit(f"coverage: unknown report schema {report.get('schema')!r}")
    if ("fc_certc" in report["suites"]) != (certc is not None):
        raise SystemExit("coverage: the suite fc_certc and the comparison of coverage_certc.py go together")
    if certc is not None:
        if certc["manifest_digest"] != report["manifest_digest"]:
            raise SystemExit("coverage: coverage_certc.py measured another tree (manifest digests differ)")
        if not certc["reports_identical"]:
            raise SystemExit(
                f"coverage: the wrapped validator changed {certc['differences_count']} entries of the showcase report"
            )
    if comparison["unexpected_differences"] or not comparison["upstream_suites_identical"]:
        raise SystemExit(
            "coverage: the instrumented build did not behave as the uninstrumented one "
            f"(sections {comparison['unexpected_differences']}, "
            f"upstream suites identical: {comparison['upstream_suites_identical']})"
        )
    if report["recorded_but_not_declared"]:
        raise SystemExit(
            f"coverage: the report holds counts of undeclared functions: {report['recorded_but_not_declared'][:3]}"
        )
    if report["upstream_test_files_naming_extracted_code"]:
        # The kind `analysis_test_module` is counted as an analysis on the ground that an upstream
        # test module cannot call extracted code directly. A file that names it removes that ground.
        raise SystemExit(
            "coverage: files of the upstream test directories name extracted code: "
            f"{report['upstream_test_files_naming_extracted_code'][:5]}"
        )
    agreed = agreement(report, second) if second is not None else None
    if agreed and (agreed["called_by_other_kinds_of_process"] or agreed["one_input_marks_differing"]):
        raise SystemExit(
            "coverage: two runs on the same tree disagree on what a class is computed from: "
            f"{(agreed['called_by_other_kinds_of_process'] + agreed['one_input_marks_differing'])[:5]}"
        )
    modules: dict[tuple[str, str], dict[str, Any]] = {}
    for module in report["modules"]:
        modules[(module["directory"], module["module"])] = {
            **module,
            "library": "",
            "instrumented": False,
            "called": {},
            "never_called": [],
            "values": [],
            "not_instrumented": [],
        }
    for row in report["functions"]:
        module = modules[(row["directory"], row["module"])]
        module["library"] = row["library"]
        if row["kind"] == "value":
            module["values"].append(row["function"])
        elif not row["instrumented"]:
            module["not_instrumented"].append(row["function"])
        else:
            module["instrumented"] = True
            if row["calls"]:
                module["called"][row["function"]] = {
                    "calls": row["calls"],
                    "distinct_inputs": row["distinct_inputs"],
                    "lower_bound": [kind for kind, capped in row["distinct_inputs_lower_bound"].items() if capped],
                }
            else:
                module["never_called"].append(row["function"])
    return {
        "schema": 1,
        "source": "tools/ledger/coverage_run.py on a checkout of the fork; reduced by tools/ledger/live_coverage.py",
        **{key: report[key] for key in COPIED},
        # The wrappers must not change what Frama-C computes: every tally of the instrumented build
        # against the same tree built without them.
        "compared_with_the_uninstrumented_build": {
            "baseline": comparison["baseline"],
            "sections_identical": len(comparison["sections_identical"]),
            "sections_different": sorted(comparison["sections_different"]),
            "expected_differences": comparison["expected_differences"],
            "upstream_suites_identical": comparison["upstream_suites_identical"],
            "upstream_suites": comparison["upstream_suites"]["instrumented"],
            # The validator of verified/fc_certc, on its own workload: the same report with and without wrappers.
            "fc_certc": (
                {
                    **{
                        key: certc[key]
                        for key in ("workload", "baseline", "image", "reports_identical", "status", "cases")
                    },
                    # Fields that already differed between two runs without the wrapper, and timings: not compared.
                    "unstable_between_baselines": certc.get("unstable_between_baselines", []),
                    "left_out_as_timings": certc.get("left_out_as_timings", []),
                }
                if certc
                else None
            ),
        },
        # The commit of the fork the run read, and how many tracked files differed from it.
        "fork_checkout": checkout,
        # Another run on the same tree, when one was compared: it agreed on every fact a class is computed from.
        "second_run": (
            {key: agreed[key] for key in ("functions_compared", "call_counts_differing", "taken_on")}
            if agreed
            else None
        ),
        "modules": [modules[key] for key in sorted(modules)],
    }


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest() if path.is_file() else ""


def load(root: Path) -> dict[str, Any] | None:
    path = root / RECORD
    return json.loads(ledgerlib.read_text(path)) if path.exists() else None


def merged(entries: list[dict[str, Any]]) -> dict[str, Any]:
    """The counts of one function over the libraries that hold a copy of its module."""
    calls: dict[str, int] = {}
    inputs: dict[str, int] = {}
    bound: set[str] = set()
    for entry in entries:
        for kind, by_suite in entry["calls"].items():
            calls[kind] = calls.get(kind, 0) + sum(by_suite.values())
        for kind, count in entry["distinct_inputs"].items():
            inputs[kind] = max(inputs.get(kind, 0), count)
        bound.update(entry["lower_bound"])
    return {
        "calls": dict(sorted(calls.items())),
        "distinct_inputs": dict(sorted(inputs.items())),
        "lower_bound": sorted(bound),
    }


_DEFINITION = re.compile(r"(?m)^(?:let(?: rec)?|and) ([a-z_][\w']*)")
_RENAMING = re.compile(r"(?m)^let ([a-z_][\w']*) =\n  ([a-z_][\w']*)\n(?=\n|\Z)")


def renamings(ml: str) -> dict[str, str]:
    """Top-level names that extraction defined as another top-level name, as in

        let api_f =
          f

    Both names then denote one function. A target that the file defines more than once is left
    out: the name alone would not say which definition is meant.
    """
    defined = Counter(_DEFINITION.findall(ml))
    return {name: target for name, target in _RENAMING.findall(ml) if defined[target] == 1}


def _copy(module: dict[str, Any], names: list[str], ml: str) -> dict[str, Any]:
    """What one library's copy of a stage module recorded for each exported operation of the stage."""
    renamed = renamings(ml)
    declared = set(module["called"]) | set(module["never_called"])
    operations: dict[str, Any] = {}
    accounted: set[str] = set()
    for name in names:
        if name in module["values"]:
            operations[name] = {"measured": False, "value": True}
            continue
        same = [name]
        while same[-1] in renamed and renamed[same[-1]] not in same:
            same.append(renamed[same[-1]])
        same = [n for n in same if n in declared]
        if name not in same:
            # The name is a root of the stage but no top-level function of the measured interface.
            operations[name] = {"measured": False, "not_in_the_interface": True}
            continue
        accounted.update(same)
        entry: dict[str, Any] = {
            "measured": True,
            **merged([module["called"][n] for n in same if n in module["called"]]),
        }
        if len(same) > 1:
            # The other names of the same function, and those of them under which calls were counted.
            entry["same_function_as"] = same[1:]
            under = [n for n in same[1:] if n in module["called"]]
            if under:
                entry["counted_under"] = under
        operations[name] = entry
    beside = sorted(
        name
        for name, entry in module["called"].items()
        if name not in accounted and any(kind in entry["calls"] for kind in ANALYSES)
    )
    return {
        "directory": module["directory"],
        "library": module["library"],
        "module": module["module"],
        "operations": operations,
        "called_in_an_analysis_not_exported": beside,
    }


def build(root: Path, stage_operations: dict[str, list[str]]) -> dict[str, Any]:
    """Per stage: the fork modules that hold its extracted files, and what each copy recorded for each operation.

    `stage_operations` maps a stage directory to the names of its exported operations. A module that
    the fork holds in two libraries gives two copies; a copy whose files are not those of this
    repository, or that was not instrumented, gives none.
    """
    record = load(root)
    if record is None:
        return {"path": RECORD, "recorded": False, "by_stage": {}}
    by_stage: dict[str, dict[str, Any]] = {}
    for module in record["modules"]:
        source = module["source"]
        fresh = bool(source) and (
            _sha256(root / source) == module["sha256_ml"]
            and _sha256(root / (source[: -len(".ml")] + ".mli")) == module["sha256_mli"]
        )
        entry = by_stage.setdefault(module["stage"], {"modules": [], "copies": []})
        entry["modules"].append(
            {
                "directory": module["directory"],
                "library": module["library"],
                "module": module["module"],
                "instrumented": module["instrumented"],
                "files_are_those_measured": fresh,
                "functions": len(module["called"]) + len(module["never_called"]) + len(module["not_instrumented"]),
                "functions_called": len(module["called"]),
                "values": len(module["values"]),
            }
        )
        entry["copies"].append((module, fresh))
    out: dict[str, Any] = {}
    for stage, names in stage_operations.items():
        held = by_stage.get(stage)
        if held is None:
            out[stage] = {"in_the_fork": False, "modules": [], "copies": []}
            continue
        out[stage] = {
            "in_the_fork": True,
            "modules": held["modules"],
            "stale": any(not fresh for _, fresh in held["copies"]),
            "instrumented": any(module["instrumented"] for module, _ in held["copies"]),
            "copies": [
                _copy(module, names, ledgerlib.read_text(root / module["source"]))
                for module, fresh in held["copies"]
                if fresh and module["instrumented"]
            ],
        }
    return {
        "path": RECORD,
        "recorded": True,
        **{key: record[key] for key in (*COPIED, "compared_with_the_uninstrumented_build", "second_run")},
        "fork_checkout": record.get("fork_checkout"),
        "stages_in_the_fork": sum(1 for stage in out.values() if stage["in_the_fork"]),
        "modules": len(record["modules"]),
        "by_stage": out,
    }


def main(argv: list[str]) -> int:
    if len(argv) in (2, 4) and argv[0] == "--import" and argv[2:3] in ([], ["--second"]):
        run = Path(argv[1])
        report = json.loads((run / "live_coverage.json").read_text(encoding="utf-8"))
        comparison = json.loads((run / "comparison.json").read_text(encoding="utf-8"))
        second = json.loads(Path(argv[3]).read_text(encoding="utf-8")) if len(argv) == 4 else None
        certc, checkout = (
            json.loads((run / name).read_text(encoding="utf-8")) if (run / name).is_file() else None
            for name in ("certc_comparison.json", "fork_checkout.json")
        )
        reduced = reduce(report, comparison, second, certc, checkout)
        ledgerlib.write_text(ledgerlib.REPO_ROOT / RECORD, ledgerlib.dump_json(reduced))
        print(f"wrote {RECORD}")
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
