#!/usr/bin/env python3
"""Which extracted functions the verified fork calls while it analyses programs, as the ledger reads it.

    python tools/ledger/coverage_run.py --fork ../frama-c-verified --image IMAGE --out-dir DIR
    python tools/ledger/live_coverage.py --import DIR

`coverage_run.py` measures it in a container without network: a generated wrapper around every
extracted module counts the calls that cross its interface while the fork's assessment and the
upstream test suites run (`coverage_instrument.py`). `--import` reduces that run to
`ledger/live_coverage.json`, which is committed here because the ledger build cannot run the fork:
it only reads the record. A run whose instrumented build did not give the tallies of the
uninstrumented one is refused.

A measurement speaks for a stage only while the stage's extracted files are the ones that were
measured. The record carries the SHA-256 of both files of every module, and `build` compares them
with the files of this repository: a module whose files changed is reported as `stale`, and no
call count of it is used.

What a count means, and what it does not, is stated in the record (`method`, `process_kinds`):
only calls that cross a module's interface are counted, and only a process that runs `frama-c` on
a C source without loading OCaml code from its command line counts as an analysis.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any

import ledgerlib

RECORD = "ledger/live_coverage.json"
ANALYSES = ("analysis_default", "analysis_verified_domain")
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
)


def reduce(report: dict[str, Any], comparison: dict[str, Any]) -> dict[str, Any]:
    """The run's report with one entry per module: what was called, what never was, what cannot be.

    `comparison` is what `coverage_run.py` found when it compared the instrumented build with the
    uninstrumented one; a run that changed a tally is not a measurement and is refused.
    """
    if report.get("schema") != 2:
        raise SystemExit(f"coverage: unknown report schema {report.get('schema')!r}")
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
        },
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


def build(root: Path, stage_operations: dict[str, list[str]]) -> dict[str, Any]:
    """Per stage: the fork modules that hold its extracted files, and what was recorded for each operation.

    `stage_operations` maps a stage directory to the names of its exported operations.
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
            out[stage] = {"in_the_fork": False, "modules": [], "operations": {}}
            continue
        usable = [module for module, fresh in held["copies"] if fresh and module["instrumented"]]
        operations: dict[str, Any] = {}
        for name in names:
            if not usable:
                operations[name] = {"measured": False}
                continue
            if any(name in module["values"] for module in usable):
                operations[name] = {"measured": False, "value": True}
                continue
            declared = [m for m in usable if name in m["called"] or name in m["never_called"]]
            if not declared:
                # The name is a root of the stage but no top-level function of the measured interface.
                operations[name] = {"measured": False, "not_in_the_interface": True}
                continue
            operations[name] = {
                "measured": True,
                **merged([m["called"][name] for m in declared if name in m["called"]]),
            }
        out[stage] = {
            "in_the_fork": True,
            "modules": held["modules"],
            "stale": any(not fresh for _, fresh in held["copies"]),
            "instrumented": any(module["instrumented"] for module, _ in held["copies"]),
            "operations": operations,
        }
    return {
        "path": RECORD,
        "recorded": True,
        **{key: record[key] for key in COPIED},
        "stages_in_the_fork": sum(1 for stage in out.values() if stage["in_the_fork"]),
        "modules": len(record["modules"]),
        "by_stage": out,
    }


def main(argv: list[str]) -> int:
    if len(argv) == 2 and argv[0] == "--import":
        run = Path(argv[1])
        report = json.loads((run / "live_coverage.json").read_text(encoding="utf-8"))
        comparison = json.loads((run / "comparison.json").read_text(encoding="utf-8"))
        ledgerlib.write_text(ledgerlib.REPO_ROOT / RECORD, ledgerlib.dump_json(reduce(report, comparison)))
        print(f"wrote {RECORD}")
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
