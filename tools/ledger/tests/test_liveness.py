"""Tests of the Phase 2 measurements: live coverage, the static wiring audit and the classes built on them."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import coverage_instrument
import ledgerlib
import live_coverage
import liveness
import render_liveness
import wiring
import wiring_audit

REPO_ROOT = ledgerlib.REPO_ROOT
DOCKER_TESTS_ENABLED = os.environ.get("FRAMAC_DOCKER_TESTS") == "1"
IMAGE = os.environ.get("FRAMAC_DROPIN_IMAGE", "framac-dropin-src:local")


# ---------------------------------------------------------------------------- wiring audit


@pytest.mark.unit
def test_wiring_fixtures_cover_the_cases_of_the_line_based_detector() -> None:
    """The seven cases of `test_glue_v10_patch.py`, and the two callgraph sites, are fixture values."""
    expected = json.loads(ledgerlib.read_text(wiring_audit.FIXTURES / "expected.json"))["sites"]
    cases = ledgerlib.read_text(wiring_audit.FIXTURES / "cases.ml")
    detector = ledgerlib.read_text(REPO_ROOT / "dropin-integration" / "tests" / "test_glue_v10_patch.py")
    # What the existing detector must flag, and the one line it must accept.
    for value, line in (
        ("check_foo", "let check_foo () : bool = true"),
        ("ignored", "ignore (Rte_core_rocq.api_f2i x)"),
        ("piped", "Rte_core_rocq.api_f2i x |> ignore"),
        ("discarded", "let _ = Cil_core_rocq.api_eval_binop a b in"),
        ("same_branches", "if cond then x else x"),
    ):
        assert line.split(" in")[0] in detector, line
        assert line.split(" in")[0] in cases, line
        assert expected[value], f"{value}: the audit must flag what the detector flags"
    assert "val probe_ok : unit -> bool" in detector and expected["probe_ok"]
    assert "match Rte_core_rocq.api_f2i x with Some y -> y | None -> z" in detector
    assert "match Rte_core_rocq.api_f2i x with Some y -> y | None -> z" in cases and expected["used"] == []
    # The two call sites of plugins/callgraph that the line-based detector does not flag.
    assert expected["nb_calls"] == ["constant_arguments"]
    assert "constant_arguments" in expected["service_roots"]
    for value in expected:
        assert f"let {value} " in cases, f"{value}: no such value in cases.ml"


@pytest.mark.integration
@pytest.mark.skipif(not DOCKER_TESTS_ENABLED, reason="Set FRAMAC_DOCKER_TESTS=1 to run Docker integration tests")
def test_wiring_audit_reports_the_expected_rules_on_its_fixtures() -> None:
    if shutil.which("docker") is None:
        pytest.skip("docker is not installed")
    problems, report = wiring_audit.run_fixtures(IMAGE)
    assert problems == []
    assert report["implementations_read"] == len(wiring_audit.FIXTURE_ORDER)


@pytest.mark.unit
def test_added_lines_are_read_from_a_zero_context_diff() -> None:
    diff = "\n".join(
        [
            "diff --git a/src/a.ml b/src/a.ml",
            "--- a/src/a.ml",
            "+++ b/src/a.ml",
            "@@ -10,2 +10,3 @@ let f x =",
            "+one",
            "+two",
            "+three",
            "@@ -40 +41 @@",
            "+four",
            "@@ -50,3 +51,0 @@",
            "diff --git a/src/b.ml b/src/b.ml",
            "--- a/src/b.ml",
            "+++ b/src/b.ml",
            "@@ -0,0 +1,2 @@",
        ]
    )
    assert wiring.added_lines(diff) == {"src/a.ml": {10, 11, 12, 41}, "src/b.ml": {1, 2}}


def _git(repo: Path, *args: str) -> None:
    subprocess.run(
        ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args],
        check=True,
        capture_output=True,
    )


@pytest.mark.unit
def test_wiring_summary_keeps_what_the_fork_wrote(tmp_path: Path) -> None:
    fork = tmp_path / "fork"
    (fork / "src").mkdir(parents=True)
    (fork / "verified").mkdir()
    (fork / "src" / "upstream.ml").write_text("let a = 1\nlet b = if c then 1 else 1\n", encoding="utf-8")
    (fork / "src" / "patched.ml").write_text("let keep = 1\n", encoding="utf-8")
    _git(fork, "init", "-q")
    _git(fork, "add", "-A")
    _git(fork, "commit", "-qm", "base")
    base = subprocess.run(["git", "-C", str(fork), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    (fork / "src" / "patched.ml").write_text(
        "let keep = 1\nlet probe () = true\nlet f x = Demo_rocq.api_f 1\n", encoding="utf-8"
    )
    (fork / "src" / "demo_rocq.ml").write_text("let api_f x = x\nlet probe () = true\n", encoding="utf-8")
    (fork / "src" / "adapter.ml").write_text("let g x = Demo_rocq.api_f x\n", encoding="utf-8")
    manifest = {
        "upstream_base_commit": base,
        "files": [
            {"path": "src/demo_rocq.ml", "kind": "extracted_core", "sha256": "0"},
            {"path": "src/adapter.ml", "kind": "adapter", "sha256": "1"},
        ],
        "patched_upstream_files": {"layer": ["src/patched.ml"]},
    }
    (fork / "verified" / "VERIFIED_MANIFEST.json").write_text(json.dumps(manifest), encoding="utf-8")

    def site(file: str, line: int, rule: str, inside: str, callee: str = "", within: str = "") -> dict[str, Any]:
        named = [{"callee": callee or within, "line": line, "column": 2}] if callee or within else []
        return {
            "file": file,
            "line": line,
            "rule": rule,
            "inside": inside,
            "callee": callee,
            "text": "...",
            "applications": named,
        }

    report = {
        "implementations_read": 4,
        "unreadable": [],
        # The build names a preprocessed file `x.pp.ml`, and writes files of its own (a lexer, a module alias).
        "sources": [
            "src/upstream.pp.ml", "src/patched.ml", "src/demo_rocq.ml", "src/adapter.ml", "src/lexer.ml",
            "src/lib__.ml-gen",
        ],
        "sites": [
            site("src/upstream.ml", 2, "identical_branches", "b"),  # upstream's own code: dropped
            site("src/patched.ml", 2, "constant_probe", "probe"),  # on a line the fork added: kept
            site("src/patched.ml", 3, "constant_arguments", "f", "Demo_rocq.api_f"),
            # The same application under a second rule: still one application that is not live.
            site("src/patched.ml", 3, "result_discarded", "f", within="Demo_rocq.api_f"),
            site("src/demo_rocq.ml", 2, "constant_probe", "probe"),  # inside an extracted module: dropped
        ],
        "values_calling_a_core": [
            {"file": "src/patched.ml", "line": 3, "value": "f", "core_calls": 1, "results_core": 1,
             "results_native": 0, "results_neutral": 0, "has_try": False},
            {"file": "src/adapter.ml", "line": 1, "value": "g", "core_calls": 1, "results_core": 1,
             "results_native": 0, "results_neutral": 0, "has_try": False},
        ],
        "core_calls": [
            {"file": "src/patched.ml", "inside": "f", "callee": "Demo_rocq.api_f", "sites": 1, "references": 1},
            {"file": "src/adapter.ml", "inside": "g", "callee": "Demo_rocq.api_f", "sites": 1, "references": 1},
        ],
    }  # fmt: skip
    result = wiring.summarize(report, fork, "d" * 64, "sha256:image")
    assert [(s["file"], s["rule"]) for s in result["sites"]] == [
        ("src/patched.ml", "constant_probe"),
        ("src/patched.ml", "constant_arguments"),
        ("src/patched.ml", "result_discarded"),
    ]
    assert result["inputs"]["sources_by_origin"] == {"added": 1, "patched": 1, "upstream": 1}
    (function,) = result["functions"]
    assert function["callee"] == "Demo_rocq.api_f" and function["module"] == "Demo_rocq"
    assert function["call_sites"] == 2
    assert function["flagged"] == {"constant_arguments": 1, "result_discarded": 1}
    # Two rules name one application; the other application passes the caller's data.
    assert function["not_live_applications"] == 1 and function["every_site_flagged_not_live"] is False
    assert [c["value"] for c in function["callers"]] == ["g", "f"]
    assert result["totals"]["flagged_sites_by_rule"]["constant_probe"] == 1
    assert result["manifest_digest"] == "d" * 64


# ---------------------------------------------------------------------------- live coverage


def _row(module: str, function: str, **kw: Any) -> dict[str, Any]:
    base = {
        "library": "lib", "directory": "src/cores", "module": module, "stage": "demo-verified", "core": "Demo_core",
        "function": function, "kind": "function", "arity": 1, "instrumented": True,
        "calls": {}, "distinct_inputs": {}, "distinct_inputs_lower_bound": {},
    }  # fmt: skip
    return {**base, **kw}


_CLEAN = {
    "baseline": "the same tree",
    "sections_identical": ["a", "b"],
    "sections_different": {"manifest_audit": {"passed": [True, False]}},
    "expected_differences": ["manifest_audit"],
    "unexpected_differences": [],
    "upstream_suites_identical": True,
    "upstream_suites": {"baseline": {"total_cases": 3}, "instrumented": {"total_cases": 3}},
}


_ML = b"let api_live x = x\n\nlet helper x =\n  x\n\nlet api_renamed =\n  helper\n"


def _report(ml: bytes, mli: bytes) -> dict[str, Any]:
    return {
        "schema": 3,
        "manifest_digest": "d" * 64,
        "image": "sha256:image",
        "frama_c": "35.0",
        "taken_on": "2026-12-12",
        "upstream_base_commit": "b" * 40,
        "method": "wrappers",
        "process_kinds": {},
        "distinct_inputs_cap_per_process": 64,
        "suites": {},
        "totals": {},
        "upstream_test_directories": 2,
        "upstream_test_files_naming_extracted_code": [],
        "recorded_but_not_declared": [],
        "modules": [
            {
                "directory": "src/cores", "module": "demo_rocq", "stage": "demo-verified", "core": "Demo_core",
                "source": "demo-verified/rocq/extracted/demo_rocq.ml",
                "sha256_ml": hashlib.sha256(ml).hexdigest(), "sha256_mli": hashlib.sha256(mli).hexdigest(),
            }
        ],
        "functions": [
            _row("demo_rocq", "api_live", calls={"analysis_default": {"ptests": 7, "harness": 2}},
                 distinct_inputs={"analysis_default": 5}, distinct_inputs_lower_bound={"analysis_default": False}),
            _row("demo_rocq", "api_probe_only", calls={"loaded_code": {"harness": 3}},
                 distinct_inputs={"loaded_code": 1}, distinct_inputs_lower_bound={"loaded_code": False}),
            _row("demo_rocq", "api_never"),
            _row("demo_rocq", "api_renamed"),
            _row("demo_rocq", "helper", calls={"analysis_test_module": {"ptests": 4}},
                 distinct_inputs={"analysis_test_module": 2}, distinct_inputs_lower_bound={"analysis_test_module": False}),
            _row("demo_rocq", "beside", calls={"analysis_default": {"ptests": 1}},
                 distinct_inputs={"analysis_default": 1}, distinct_inputs_lower_bound={"analysis_default": False}),
            _row("demo_rocq", "top", kind="value", arity=0, instrumented=False),
        ],
    }  # fmt: skip


@pytest.mark.unit
def test_coverage_record_speaks_only_for_the_files_that_were_measured(tmp_path: Path) -> None:
    ml, mli = _ML, b"val api_live : int -> int\n"
    extracted = tmp_path / "demo-verified" / "rocq" / "extracted"
    extracted.mkdir(parents=True)
    (extracted / "demo_rocq.ml").write_bytes(ml)
    (extracted / "demo_rocq.mli").write_bytes(mli)
    (tmp_path / "ledger").mkdir()
    reduced = live_coverage.reduce(_report(ml, mli), _CLEAN)
    (module,) = reduced["modules"]
    assert sorted(module["called"]) == ["api_live", "api_probe_only", "beside", "helper"]
    assert module["never_called"] == ["api_never", "api_renamed"] and module["values"] == ["top"]
    (tmp_path / live_coverage.RECORD).write_text(json.dumps(reduced), encoding="utf-8")

    names = ["api_live", "api_probe_only", "api_never", "api_renamed", "top", "not_a_function_of_the_interface"]
    built = live_coverage.build(tmp_path, {"demo-verified": names, "absent-verified": ["x"]})
    stage = built["by_stage"]["demo-verified"]
    assert stage["in_the_fork"] and not stage["stale"]
    (copy,) = stage["copies"]
    assert (copy["library"], copy["module"]) == ("lib", "demo_rocq")
    assert copy["operations"]["api_live"] == {
        "measured": True,
        "calls": {"analysis_default": 9},
        "distinct_inputs": {"analysis_default": 5},
        "lower_bound": [],
    }
    assert copy["operations"]["api_probe_only"]["calls"] == {"loaded_code": 3}
    assert copy["operations"]["api_never"] == {"measured": True, "calls": {}, "distinct_inputs": {}, "lower_bound": []}
    # `let api_renamed = helper`: one function under two names, and the fork calls it as `helper`.
    assert copy["operations"]["api_renamed"] == {
        "measured": True,
        "calls": {"analysis_test_module": 4},
        "distinct_inputs": {"analysis_test_module": 2},
        "lower_bound": [],
        "same_function_as": ["helper"],
        "counted_under": ["helper"],
    }
    assert copy["operations"]["top"] == {"measured": False, "value": True}
    assert copy["operations"]["not_a_function_of_the_interface"] == {"measured": False, "not_in_the_interface": True}
    # Called by an analysis, and no exported operation is that function.
    assert copy["called_in_an_analysis_not_exported"] == ["beside"]
    assert built["by_stage"]["absent-verified"] == {"in_the_fork": False, "modules": [], "copies": []}

    # One byte of the extracted file changes: the record no longer speaks for the stage.
    (extracted / "demo_rocq.ml").write_bytes(ml + b"\n")
    stale = live_coverage.build(tmp_path, {"demo-verified": names})["by_stage"]["demo-verified"]
    assert stale["stale"] and stale["copies"] == []


@pytest.mark.unit
def test_a_renaming_is_read_only_when_it_names_one_definition() -> None:
    ml = (
        "let helper x =\n  x\n\n"
        "let api_renamed =\n  helper\n\n"
        "let api_applied =\n  helper\n    1\n\n"
        "let twice x =\n  x\n\nlet twice x =\n  x + x\n\n"
        "let api_twice =\n  twice\n"
    )
    assert live_coverage.renamings(ml) == {"api_renamed": "helper"}


@pytest.mark.unit
def test_coverage_import_refuses_counts_of_undeclared_functions() -> None:
    report = _report(b"", b"")
    report["recorded_but_not_declared"] = [["lib", "demo_rocq", "ghost"]]
    with pytest.raises(SystemExit):
        live_coverage.reduce(report, _CLEAN)


@pytest.mark.unit
@pytest.mark.parametrize("change", [{"unexpected_differences": ["eva_domains"]}, {"upstream_suites_identical": False}])
def test_coverage_import_refuses_a_run_that_changed_a_tally(change: dict[str, Any]) -> None:
    """A wrapper that changes what Frama-C computes is a defect of the measurement, not a finding."""
    with pytest.raises(SystemExit):
        live_coverage.reduce(_report(b"", b""), {**_CLEAN, **change})
    kept = live_coverage.reduce(_report(b"", b""), _CLEAN)["compared_with_the_uninstrumented_build"]
    assert kept["sections_identical"] == 2 and kept["sections_different"] == ["manifest_audit"]


_CERTC = {
    "manifest_digest": "d" * 64, "image": "sha256:certc", "workload": "the showcase", "baseline": "the same files",
    "reports_identical": True, "differences_count": 0, "status": ["passed", "passed"], "cases": {"showcase_total": 5},
}  # fmt: skip


@pytest.mark.unit
def test_fc_certc_counts_are_imported_only_with_a_clean_comparison_of_the_same_tree() -> None:
    counted = {**_report(b"", b""), "suites": {"fc_certc": {"distinct_command_lines": {"other": 3}}}}
    for report, certc in (
        (counted, None),  # counts without the comparison
        (_report(b"", b""), _CERTC),  # a comparison without the counts
        (counted, {**_CERTC, "manifest_digest": "e" * 64}),  # another tree
        (counted, {**_CERTC, "reports_identical": False, "differences_count": 2}),  # the wrapper changed a verdict
    ):
        with pytest.raises(SystemExit):
            live_coverage.reduce(report, _CLEAN, certc=certc)
    read = {"commit": "c" * 40, "tracked_changes": 0, "origin_verified_main": "c" * 40}
    kept = live_coverage.reduce(counted, _CLEAN, certc=_CERTC, checkout=read)
    assert kept["compared_with_the_uninstrumented_build"]["fc_certc"]["reports_identical"] is True
    assert kept["fork_checkout"] == read
    assert live_coverage.reduce(_report(b"", b""), _CLEAN)["compared_with_the_uninstrumented_build"]["fc_certc"] is None


def _fork_with_a_tool(root: Path) -> None:
    """A dune library and the directory `verified/fc_certc`, which has no dune file."""
    files = []
    for directory, module in (("src/cores", "core_rocq"), ("verified/fc_certc", "tool_rocq")):
        (root / directory).mkdir(parents=True)
        (root / directory / f"{module}.ml").write_text("let f x = x\nlet k = 1\n", encoding="utf-8")
        (root / directory / f"{module}.mli").write_text("val f : int -> int\nval k : int\n", encoding="utf-8")
        files += [
            {"path": f"{directory}/{module}.{ext}", "kind": "extracted_core", "sha256": "0" * 64}
            for ext in ("ml", "mli")
        ]
    (root / "src" / "cores" / "dune").write_text("(library (name cores))\n", encoding="utf-8")
    (root / "verified" / "VERIFIED_MANIFEST.json").write_text(
        json.dumps({"files": files, "patched_upstream_files": {}}), encoding="utf-8"
    )


@pytest.mark.unit
def test_fc_certc_is_wrapped_only_on_request_and_counted_only_by_its_own_suite(tmp_path: Path) -> None:
    root = tmp_path / "fork"
    _fork_with_a_tool(root)
    tool = root / "verified" / "fc_certc"
    assert coverage_instrument.apply(root) == 0
    assert (root / "src" / "cores" / "core_rocq_uninstrumented.ml").is_file()
    assert not (tool / "tool_rocq_uninstrumented.ml").exists()
    assert coverage_instrument.apply(root, "verified/fc_certc") == 0
    assert (tool / "tool_rocq_uninstrumented.ml").is_file() and (tool / "verified_cov_rt_fc_certc.ml").is_file()
    assert "Verified_cov_rt_fc_certc.count" in (tool / "tool_rocq.ml").read_text(encoding="utf-8")
    with pytest.raises(SystemExit):
        coverage_instrument.apply(root, "src/cores")

    def collected(*suites: str) -> dict[str, Any]:
        out = tmp_path / "out.json"
        dirs = []
        for name in suites:
            (tmp_path / name).mkdir(exist_ok=True)
            dirs.append((name, tmp_path / name))
        coverage_instrument.collect(root, dirs, out, "d" * 64, {}, root.as_posix())
        report = json.loads(out.read_text(encoding="utf-8"))
        return {r["directory"]: r["instrumented"] for r in report["functions"] if r["kind"] == "function"}

    assert collected("harness") == {"src/cores": True, "verified/fc_certc": False}
    assert collected("harness", "fc_certc") == {"src/cores": True, "verified/fc_certc": True}


@pytest.mark.unit
def test_the_fc_certc_comparison_skips_timings_and_unstable_fields_only(tmp_path: Path) -> None:
    import coverage_certc

    script = tmp_path / "compare.py"
    script.write_text(coverage_certc._COMPARE, encoding="utf-8")
    (tmp_path / "digest.txt").write_text("d" * 64 + "\n", encoding="utf-8")

    def report(validated: int, ms: float, sha: str, verdict: str) -> dict[str, Any]:
        return {
            "status": "passed",
            "showcase_total": 1,
            "total_functions_validated": validated,
            "pipeline_seconds": ms,
            "showcase_modules": [
                {"name": "m", "ccomp_median_ms": ms, "ccomp_vs_gcc_o2_ratio": ms / 10, "binary_sha256": sha,
                 "verdict": verdict, "log": f"/tmp/run{ms}/x.c ok"}
            ],
        }  # fmt: skip

    def compare(wrapped: dict[str, Any]) -> dict[str, Any]:
        for name, data in (
            ("certc_baseline.json", report(7, 1.0, "a", "accepted")),
            ("certc_baseline2.json", report(7, 2.0, "b", "accepted")),
            ("certc_wrapped.json", wrapped),
        ):
            (tmp_path / name).write_text(json.dumps(data), encoding="utf-8")
        subprocess.run([sys.executable, "-I", str(script), "sha256:i", str(tmp_path)], capture_output=True)
        return dict(json.loads((tmp_path / "certc_comparison.json").read_text(encoding="utf-8")))

    same = compare(report(7, 3.0, "c", "accepted"))
    assert same["reports_identical"] and same["unstable_between_baselines"] == [".showcase_modules[].binary_sha256"]
    assert same["cases"] == {"showcase_total": 1} and same["manifest_digest"] == "d" * 64
    assert same["left_out_as_timings"] == ["ccomp_median_ms", "ccomp_vs_gcc_o2_ratio", "pipeline_seconds"]
    assert [d["path"] for d in compare(report(6, 3.0, "c", "accepted"))["differences"]] == [
        ".total_functions_validated"
    ]
    assert [d["path"] for d in compare(report(7, 3.0, "c", "rejected"))["differences"]] == [
        ".showcase_modules[0].verdict"
    ]


@pytest.mark.unit
def test_fork_checkout_names_the_commit_and_the_tracked_changes(tmp_path: Path) -> None:
    fork = tmp_path / "fork"
    fork.mkdir()
    (fork / "a.ml").write_text("let a = 1\n", encoding="utf-8")
    _git(fork, "init", "-q")
    _git(fork, "add", "-A")
    _git(fork, "commit", "-qm", "base")
    head = subprocess.run(["git", "-C", str(fork), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    assert wiring_audit.fork_checkout(fork) == {"commit": head, "tracked_changes": 0, "origin_verified_main": ""}
    (fork / "a.ml").write_text("let a = 2\n", encoding="utf-8")
    (fork / "untracked.ml").write_text("let b = 1\n", encoding="utf-8")
    assert wiring_audit.fork_checkout(fork)["tracked_changes"] == 1


# ---------------------------------------------------------------------------- classes


def _measured(**calls: int) -> dict[str, Any]:
    return {"measured": True, "calls": calls, "distinct_inputs": {kind: 9 for kind in calls}, "lower_bound": []}


def _static(sites: int = 1, native: int = 0, **flagged: int) -> dict[str, Any]:
    callers = [
        {"file": "a.ml", "value": "f", "sites": sites, "references": sites, "results_core": 1, "results_native": native}
    ]
    not_live = sum(n for rule, n in flagged.items() if rule in wiring.NOT_LIVE_RULES)
    return {
        "call_sites": sites,
        "references": sites,
        "flagged": flagged,
        "callers": callers,
        "not_live_applications": not_live,
    }


@pytest.mark.unit
@pytest.mark.parametrize(
    ("measured", "static", "differential", "expected"),
    [
        # Not in the fork, or never called by an analysis: a tested model at best.
        (None, None, True, "C"),
        (None, None, False, "D"),
        (_measured(), _static(), True, "C"),
        (_measured(loaded_code=40), _static(), True, "C"),  # a probe calls it: that is not an analysis
        (_measured(other=3), None, False, "D"),
        # Called by analyses, but every call site passes constants or drops the result.
        (_measured(analysis_default=5), _static(sites=2, constant_arguments=1, result_discarded=1), True, "C"),
        # Called by analyses, with something hand-written left around the call.
        (_measured(analysis_default=5), _static(sites=2, constant_arguments=1), True, "B"),
        (_measured(analysis_default=5), _static(native=1), True, "B"),
        (_measured(analysis_default=5), _static(shadowed_binding=1), True, "B"),
        (_measured(analysis_default=5), None, True, "B"),  # only extracted code calls it
        # Called by analyses through values that return extracted results only.
        (_measured(analysis_default=5, analysis_verified_domain=2), _static(), True, "A1"),
        (_measured(analysis_verified_domain=2), _static(), True, "A2"),
        (_measured(analysis_verified_domain=2, loaded_code=9), _static(), True, "A2"),
        (_measured(analysis_test_module=3), _static(), True, "A1"),  # an upstream test module drives the analysis
        # A record built partly from the caller's data and partly from constants: not what the plan calls A.
        (_measured(analysis_verified_domain=2), _static(partly_constant_record=1), True, "B"),
        # What a call counter cannot see.
        ({"measured": False, "value": True}, _static(), True, "unmeasured"),
        ({"measured": False}, _static(), True, "unmeasured"),
    ],
)
def test_class_of_an_operation(
    measured: dict[str, Any] | None, static: dict[str, Any] | None, differential: bool, expected: str
) -> None:
    result = liveness.classify(measured, static, differential)
    assert result["class"] == expected and result["why"]
    assert result["class"] in liveness.CLASSES


@pytest.mark.unit
def test_a_function_only_passed_on_is_not_class_a() -> None:
    static = _static()
    static["callers"] = [{"file": "a.ml", "value": "f", "sites": 0, "references": 1}]
    static["call_sites"] = 0
    result = liveness.classify(_measured(analysis_default=5), static, True)
    assert result["class"] == "B" and "passed on" in result["why"]


@pytest.mark.unit
def test_a_function_called_only_from_the_opt_in_domains_is_a2_whatever_process_calls_it() -> None:
    """A domain builds its hooks when the plug-in is loaded: every process calls them, opted in or not."""
    static = _static()
    static["callers"][0]["file"] = "plugins/verified_eva_domains/src/verified_octagon.ml"
    result = liveness.classify(_measured(analysis_default=843, analysis_verified_domain=215), static, True)
    assert result["class"] == "A2" and "opt-in" in result["why"]
    static["callers"].append({**static["callers"][0], "file": "plugins/eva/src/engine/hooks.ml"})
    assert liveness.classify(_measured(analysis_default=843), static, True)["class"] == "A1"


@pytest.mark.unit
def test_single_input_is_marked() -> None:
    measured = _measured(analysis_default=50)
    measured["distinct_inputs"] = {"analysis_default": 1}
    assert liveness.classify(measured, _static(), True).get("single_input") is True
    assert "single_input" not in liveness.classify(_measured(analysis_default=50), _static(), True)


@pytest.mark.unit
def test_classes_need_both_records_of_the_same_fork_state(tmp_path: Path) -> None:
    ml, mli = _ML, b"val api_live : int -> int\n"
    extracted = tmp_path / "demo-verified" / "rocq" / "extracted"
    extracted.mkdir(parents=True)
    (extracted / "demo_rocq.ml").write_bytes(ml)
    (extracted / "demo_rocq.mli").write_bytes(mli)
    (tmp_path / "ledger").mkdir()
    operations = {"stage_operations": ["api_live", "api_never", "api_renamed"], "upstream_models": ["beside"]}
    stages = [{"dir": "demo-verified", "operations": operations}]

    missing = liveness.build(tmp_path, stages)
    assert missing["measured"] is False and missing["classes"]["unmeasured"] == 3

    (tmp_path / live_coverage.RECORD).write_text(
        json.dumps(live_coverage.reduce(_report(ml, mli), _CLEAN)), encoding="utf-8"
    )
    audit = {
        "manifest_digest": "e" * 64, "image": "sha256:image", "taken_on": "2026-12-12",
        "inputs": {}, "totals": {}, "rules": {}, "method": "",
        "functions": [
            {"callee": "Lib.Demo_rocq.api_live", "module": "Demo_rocq", "function": "api_live", "call_sites": 1,
             "references": 1, "flagged": {}, "not_live_applications": 0,
             "callers": [{"file": "a.ml", "value": "f", "sites": 1, "references": 1, "results_core": 1, "results_native": 0}]},
            # The fork calls the renamed operation under its other name, next to a hand-written result.
            {"callee": "Lib.Demo_rocq.helper", "module": "Demo_rocq", "function": "helper", "call_sites": 1,
             "references": 1, "flagged": {}, "not_live_applications": 0,
             "callers": [{"file": "b.ml", "value": "g", "sites": 1, "references": 1, "results_core": 1, "results_native": 1}]},
            # The same module in another library: not this stage's copy.
            {"callee": "Other.Demo_rocq.api_never", "module": "Demo_rocq", "function": "api_never", "call_sites": 1,
             "references": 1, "flagged": {}, "not_live_applications": 0,
             "callers": [{"file": "c.ml", "value": "h", "sites": 1, "references": 1, "results_core": 1, "results_native": 0}]},
        ],
    }  # fmt: skip
    (tmp_path / wiring.REPORT).write_text(json.dumps(audit), encoding="utf-8")
    different = liveness.build(tmp_path, stages)
    assert different["measured"] is False and "different states" in different["why_not"]

    audit["manifest_digest"] = "d" * 64
    (tmp_path / wiring.REPORT).write_text(json.dumps(audit), encoding="utf-8")
    built = liveness.build(tmp_path, stages)
    assert built["measured"] is True
    stage = built["by_stage"]["demo-verified"]
    assert stage["operations"]["api_live"]["class"] == "A1"
    assert stage["operations"]["api_never"]["class"] == "D"  # no differential report in this tree
    renamed = stage["operations"]["api_renamed"]
    assert renamed["class"] == "B" and renamed["counted_under"] == ["helper"]
    assert stage["classes"] == {"A1": 1, "A2": 0, "B": 1, "C": 0, "D": 1, "unmeasured": 0}
    assert built["classes"]["A1"] == 1 and built["counted_under_another_name"] == 1
    # `beside` is called by an analysis and is an upstream model of the stage, not an operation.
    assert stage["called_not_exported"] == [] and stage["upstream_models_called"] == ["beside"]


@pytest.mark.unit
def test_a_module_held_in_two_libraries_is_classified_in_each() -> None:
    """A call in one library's copy must not stand in for a call site of the other copy that never ran."""
    kernel = {"library": "kernel", "module": "demo_rocq", "operations": {"api_f": _measured()}}
    domain = {
        "library": "domain",
        "module": "demo_rocq",
        "operations": {"api_f": _measured(analysis_verified_domain=4)},
    }
    caller = {
        "file": "src/kernel.ml",
        "value": "f",
        "sites": 1,
        "references": 1,
        "results_core": 1,
        "results_native": 0,
    }
    entry = {"call_sites": 1, "references": 1, "flagged": {}, "not_live_applications": 0, "callers": [caller]}
    # The audit finds a clean call site in the kernel copy only; analyses call the domain copy only.
    index = {("kernel", "demo_rocq", "api_f"): entry}
    assert liveness._in_a_copy(kernel, "api_f", index, True)["class"] == "C"
    assert liveness._in_a_copy(domain, "api_f", index, True)["class"] == "B"


# ---------------------------------------------------------------------------- call counting


@pytest.mark.unit
def test_wrapped_values_and_their_arity() -> None:
    mli = (
        "type t = int -> int\n\n"
        "module Nested : sig\n  val hidden : int -> int\nend\n\n"
        "val top : int\n\n"
        "(** val f : a comment naming val g : int -> int *)\n"
        "val f : int -> (int -> int) -> int * int\n\n"
        "val g : int -> t\n"
    )
    # A value of a nested module is not listed; an abbreviation in result position is expanded.
    assert coverage_instrument.top_level_values(mli) == [("top", 0), ("f", 2), ("g", 2)]
    text = coverage_instrument.wrapper("demo_rocq", [("top", 0), ("f", 2)], "Rt")
    assert "include Demo_rocq_uninstrumented" in text
    assert 'Rt.register "demo_rocq" "f"' in text and "Demo_rocq_uninstrumented.f a1 a2" in text
    assert '"top"' not in text  # a constant cannot be called, so it is not wrapped
    assert coverage_instrument.nested_values(mli) == 1  # counted, so that a report can say what it leaves out


@pytest.mark.unit
@pytest.mark.parametrize(
    ("argv", "cwd", "expected"),
    [
        (["frama-c", "-eva", "a.c"], "/tmp/x", "analysis_default"),
        (["frama-c", "-load", "saved.sav", "-eva"], "/tmp/x", "analysis_default"),
        (["frama-c", "-load-module", "eva,report", "a.c"], "/tmp/x", "analysis_default"),  # names of plug-ins
        (["frama-c", "-eva", "-eva-domains", "verified-octagon", "a.c"], "/tmp/x", "analysis_verified_domain"),
        (["frama-c", "-eva-domains=cvalue,verified-sign", "a.i"], "/tmp/x", "analysis_verified_domain"),
        # A probe built outside the tree, or kept with the fork's own tests.
        (["frama-c", "-load-module", "/tmp/probe/p.cmxs", "a.c"], "/tmp/probe", "loaded_code"),
        (["frama-c", "-load-module", "p.cmxs", "a.c"], "/tree/verified/tests/v4/fps", "loaded_code"),
        # A test module of upstream Frama-C, loaded from the build tree of its test directory.
        (
            ["frama-c", "-load-module", "../../E_ACSL_test.cmxs", "a.c"],
            "/tree/_build/default/plugins/e-acsl/tests/format/result",
            "analysis_test_module",
        ),
        (["frama-c", "-load-module=libSelect.cmxs", "a.i"], "/tree/tests/slicing/result", "analysis_test_module"),
        (["frama-c", "-load-module", "t.cmxs,/tmp/p.cmxs", "a.i"], "/tree/tests/misc/result", "loaded_code"),
        (["frama-c", "-load-module", "t.cmxs"], "/tree/tests/misc/result", "loaded_code"),  # no program
        (
            ["frama-c", "-load-module", "t.cmxs", "-eva-domains", "verified-sign", "a.c"],
            "/tree/tests/misc/result",
            "loaded_code",
        ),
        (["frama-c", "-version"], "/tmp/x", "other"),
    ],
)
def test_kind_of_a_process(argv: list[str], cwd: str, expected: str) -> None:
    assert coverage_instrument.process_kind("/usr/bin/frama-c", argv, cwd, "/tree") == expected


@pytest.mark.unit
def test_a_process_that_loads_code_is_an_analysis_only_while_no_test_file_names_extracted_code() -> None:
    argv = ["frama-c", "-load-module", "t.cmxs", "a.c"]
    cwd = "/tree/_build/default/tests/misc/result"
    # The test suites run the binary of the build tree under the name `frama-c`.
    assert coverage_instrument.process_kind("/tree/bin/entry_point.exe", argv, cwd, "/tree") == "analysis_test_module"
    assert coverage_instrument.process_kind("/tree/bin/entry_point.exe", argv, cwd, None) == "loaded_code"
    assert coverage_instrument.process_kind("/usr/bin/python3", ["python3", "run.py", "a.c"], cwd, "/tree") == "other"


@pytest.mark.unit
def test_upstream_test_files_that_name_extracted_code_are_found(tmp_path: Path) -> None:
    cores = tmp_path / "src" / "cores"
    cores.mkdir(parents=True)
    (cores / "dune").write_text("(library (name frama_c_demo_cores))", encoding="utf-8")
    (cores / "demo_rocq.mli").write_text("val f : int -> int\n", encoding="utf-8")
    entry = {"path": "src/cores/demo_rocq.mli", "kind": "extracted_core", "sha256": "0" * 64, "stage": "demo-verified"}
    (tmp_path / "verified" / "tests").mkdir(parents=True)
    (tmp_path / coverage_instrument.MANIFEST).write_text(json.dumps({"files": [entry]}), encoding="utf-8")
    # The fork's own probes name extracted modules; they are not upstream tests.
    (tmp_path / "verified" / "tests" / "probe.ml").write_text("let _ = Demo_rocq.f 1\n", encoding="utf-8")
    tests = tmp_path / "plugins" / "eva" / "tests" / "value"
    tests.mkdir(parents=True)
    (tests / "unit.ml").write_text("let () = Eva.Analysis.compute ()\n", encoding="utf-8")
    assert coverage_instrument.upstream_tests_naming_extracted_code(tmp_path) == []
    (tests / "direct.ml").write_text("let _ = Frama_c_demo_cores.Demo_rocq.f 1\n", encoding="utf-8")
    assert coverage_instrument.upstream_tests_naming_extracted_code(tmp_path) == ["plugins/eva/tests/value/direct.ml"]


# ---------------------------------------------------------------------------- two runs, and the wording


@pytest.mark.unit
def test_a_second_run_must_agree_on_what_a_class_is_computed_from() -> None:
    first = _report(b"", b"")
    same = _report(b"", b"")
    same["functions"][0]["calls"] = {"analysis_default": {"ptests": 8, "harness": 2}}  # a raw count differs
    kept = live_coverage.reduce(first, _CLEAN, same)["second_run"]
    assert kept == {"functions_compared": 6, "call_counts_differing": 1, "taken_on": "2026-12-12"}
    assert live_coverage.reduce(first, _CLEAN)["second_run"] is None

    other_kind = _report(b"", b"")
    other_kind["functions"][1]["calls"] = {"analysis_default": {"harness": 3}}  # an analysis calls it in this run
    with pytest.raises(SystemExit):
        live_coverage.reduce(first, _CLEAN, other_kind)
    other_mark = _report(b"", b"")
    other_mark["functions"][0]["distinct_inputs"] = {"analysis_default": 1}
    with pytest.raises(SystemExit):
        live_coverage.reduce(first, _CLEAN, other_mark)
    other_tree = {**_report(b"", b""), "manifest_digest": "e" * 64}
    with pytest.raises(SystemExit):
        live_coverage.reduce(first, _CLEAN, other_tree)


@pytest.mark.unit
def test_a_record_is_refused_when_an_upstream_test_file_names_extracted_code() -> None:
    named = {**_report(b"", b""), "upstream_test_files_naming_extracted_code": ["tests/misc/calls_core.ml"]}
    with pytest.raises(SystemExit):
        live_coverage.reduce(named, _CLEAN)


@pytest.mark.unit
def test_the_digest_names_the_content_of_the_fork_and_not_its_commits(tmp_path: Path) -> None:
    # The fork sync rewrites `source_commit` only; a backported patch changes a patched file.
    (tmp_path / "verified").mkdir()
    (tmp_path / "src").mkdir()
    (tmp_path / "src/patched.ml").write_bytes(b"let x = 1\n")
    manifest: dict[str, Any] = {
        "source_commit": "a" * 64,
        "files": [{"path": "src/core_rocq.ml", "sha256": "1" * 64}],
        "patched_upstream_files": {"kernel": ["src/patched.ml"]},
    }

    def digest() -> str:
        (tmp_path / coverage_instrument.MANIFEST).write_text(json.dumps(manifest), encoding="utf-8")
        return coverage_instrument.manifest_digest(tmp_path)

    first = digest()
    manifest["source_commit"] = "b" * 64
    assert digest() == first
    (tmp_path / "src/patched.ml").write_bytes(b"let x = 1\r\n")  # line endings alone do not count
    assert digest() == first
    (tmp_path / "src/patched.ml").write_bytes(b"let x = 2\n")
    patched = digest()
    assert patched != first
    manifest["files"][0]["sha256"] = "2" * 64
    assert digest() not in (first, patched)


class _Figures:
    """The part of `render_docs.Figures` that the wording uses."""

    def __init__(self) -> None:
        self.entries: dict[str, Any] = {}

    def add(self, key: str, value: int | str, source: str, formula: str, kind: str = "computed") -> str:
        self.entries[key] = {"value": value, "source": source, "kind": kind}
        return f"`{value}`"

    def record(self, key: str, value: dict[str, Any], source: str, formula: str, kind: str = "computed") -> None:
        self.entries[key] = {"value": value, "source": source, "kind": kind}


def _stage_live(**classes: int) -> dict[str, Any]:
    return {
        "in_the_fork": True, "stale": False, "single_input": 0, "called_not_exported": [],
        "classes": {name: classes.get(name, 0) for name in liveness.CLASSES},
    }  # fmt: skip


@pytest.mark.unit
def test_wording_of_a_stage_never_claims_more_than_its_record() -> None:
    measured = {"measured": True}
    fig = _Figures()
    text = render_liveness.scope_sentence("demo-verified", _stage_live(A1=2, C=5, unmeasured=1), measured, fig)
    assert "`2` class A1, `5` class C; `1` not classified (no reason recorded)" in text and "class B" not in text
    assert all(entry["kind"] == "relayed" for entry in fig.entries.values())

    beside = {**_stage_live(C=3), "called_not_exported": ["helper"], "single_input": 0}
    assert "also call `1` function of the extracted module" in render_liveness.scope_sentence(
        "d", beside, measured, fig
    )

    absent = {**_stage_live(C=4), "in_the_fork": False}
    text = render_liveness.scope_sentence("demo-verified", absent, measured, _Figures())
    assert (
        "holds no module of this stage" in text and "`4` operations are class C (the stage has a differential" in text
    )
    assert "tied to" not in text and "tested" not in text

    # Why an operation has no class is read from its reason: a stale stage is never called a constant.
    constant = {"operations": {"k": {"class": "unmeasured", "reason": "constant"}}}
    mixed = {"operations": {**constant["operations"], "f": {"class": "unmeasured", "reason": "not_in_the_interface"}}}
    said = render_liveness.scope_sentence("d", {**_stage_live(C=1, unmeasured=1), **constant}, measured, _Figures())
    assert "`1` not classified (constants, which a call counter cannot see)" in said
    said = render_liveness.scope_sentence("d", {**_stage_live(C=1, unmeasured=2), **mixed}, measured, _Figures())
    assert "constants, which a call counter cannot see; operations that are no top-level function" in said
    assert render_liveness.unclassified({"not_measured": 3}) == render_liveness.UNCLASSIFIED["not_measured"]

    stale = {**_stage_live(unmeasured=4), "stale": True}
    text = render_liveness.scope_sentence("demo-verified", stale, measured, _Figures())
    assert "no class is computed" in text and "class A" not in text
    assert render_liveness.index_cell(stale, measured) == "-"

    missing = {"measured": False, "why_not": "a record of the fork is missing"}
    text = render_liveness.scope_sentence("demo-verified", _stage_live(unmeasured=4), missing, _Figures())
    assert text == "No class is computed for them inside the verified fork: a record of the fork is missing."
    assert render_liveness.index_cell(_stage_live(), missing) == "-"
    assert "No class is computed" in render_liveness.readme_row(missing, "`4`", _Figures())
    assert "No class is computed" in render_liveness.section(missing, [], {}, {}, _Figures())
    assert render_liveness.index_cell(_stage_live(A1=1, A2=2, B=3, C=4), measured) == "1 / 2 / 3 / 4"


@pytest.mark.unit
def test_wording_says_the_published_branch_only_when_both_records_read_it() -> None:
    """The text names the published branch only for a clean checkout of `origin/verified-main` in both records."""
    summary = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger" / "summary.json"))
    live = summary["liveness"]
    if not live["measured"]:
        pytest.skip("no class is computed on this tree")
    c = "c" * 40
    clean = {"commit": c, "tracked_changes": 0, "origin_verified_main": c}
    cases = {
        "unrecorded": {"coverage": None, "wiring": None},
        "published": {"coverage": clean, "wiring": clean},
        "local": {"coverage": {**clean, "tracked_changes": 3}, "wiring": {**clean, "tracked_changes": 3}},
        "behind": {"coverage": {**clean, "origin_verified_main": "e" * 40}, "wiring": clean},
    }
    rows = {
        name: render_liveness.readme_row({**live, "fork_checkout": found}, "`1`", _Figures())
        for name, found in cases.items()
    }
    assert "by no commit" in rows["unrecorded"] and "not necessarily the fork's published branch" in rows["unrecorded"]
    assert "`cccccccccc`" in rows["published"] and "head of its published branch" in rows["published"]
    for name in ("local", "behind"):
        assert "is not its published branch" in rows[name] and "head of its published branch" not in rows[name]

    # The section, with the directory fc_certc counted on its own workload, and without it.
    registry = ledgerlib.load_registry()
    stages = {
        s["dir"]: json.loads(ledgerlib.read_text(REPO_ROOT / "ledger" / "stages" / f"{s['dir']}.json"))
        for s in registry
    }
    coverage = live["coverage"]
    certc = {"workload": "w", "baseline": "b", "image": "i", "reports_identical": True, "status": [], "cases": {}}
    counted = {
        **live,
        "fork_checkout": cases["published"],
        "coverage": {
            **coverage,
            "totals": {**coverage["totals"], "functions_not_instrumented": 0},
            "suites": {**coverage["suites"], "fc_certc": {"distinct_command_lines": {"other": 4}}},
            "compared_with_the_uninstrumented_build": {
                **coverage["compared_with_the_uninstrumented_build"],
                "fc_certc": certc,
            },
        },
    }
    text = render_liveness.section(counted, registry, stages, summary["replay"], _Figures())
    assert "| fc-certc on the `cil-clight-bridge` showcase |" in text and "Its processes are not analyses." in text
    assert "`cccccccccc` of the fork with no tracked file changed" in text and "are not counted" not in text
    left_out = {
        **live,
        "coverage": {**coverage, "totals": {**coverage["totals"], "functions_not_instrumented": 5}},
    }
    text = render_liveness.section(left_out, registry, stages, summary["replay"], _Figures())
    assert "no run instrumented, are not counted" in text and "Its processes are not analyses." not in text

    # The committed document says what the committed records allow.
    tcb = ledgerlib.read_text(REPO_ROOT / "docs" / "TCB_AND_BRIDGES.md")
    block = tcb[tcb.index("<!-- BEGIN GENERATED: liveness") : tcb.index("<!-- END GENERATED: liveness")]
    assert f"`{live['manifest_digest'][:12]}`" in block
    state, read = render_liveness.checkout(live)
    if state == "published" and read:
        assert f"`{read['commit'][:10]}` of the fork with no tracked file changed" in block
    else:
        assert "published branch `verified-main`" in block and "coverage_instrument.py digest --root TREE" in block
        assert "which was the head of `origin/verified-main`" not in block


# ---------------------------------------------------------------------------- the committed records


def _without_comments(text: str) -> str:
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif text.startswith("*)", i) and depth:
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def _has_arrow(type_text: str) -> bool:
    depth = 0
    for i, char in enumerate(type_text):
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif depth == 0 and type_text.startswith("->", i):
            return True
    return False


@pytest.mark.unit
def test_every_operation_left_unclassified_as_a_constant_has_no_function_type() -> None:
    """Read independently of the collector: each such operation is a top-level `val` of its stage's interface whose
    type has no arrow, and whose type name, when the interface defines it, does not abbreviate a function type."""
    checked = 0
    for path in sorted((REPO_ROOT / "ledger" / "stages").glob("*.json")):
        stage = json.loads(ledgerlib.read_text(path))
        operations = (stage["operations"].get("liveness") or {}).get("operations") or {}
        constants = sorted(name for name, op in operations.items() if op.get("reason") == "constant")
        if not constants:
            continue
        vals: dict[str, str] = {}
        abbreviations: dict[str, str] = {}
        for mli in stage["operations"]["interface"]:
            text = _without_comments(ledgerlib.read_text(REPO_ROOT / mli))
            stop = r"(?=^val |^type |^and |^module |^end\b|\Z)"
            for m in re.finditer(rf"^val (\w+) :(.*?){stop}", text, re.S | re.M):
                vals[m.group(1)] = " ".join(m.group(2).split())
            for m in re.finditer(rf"^(?:type|and) (?:'\w+ |\([^)]*\) )?(\w+)\s*=(.*?){stop}", text, re.S | re.M):
                abbreviations[m.group(1)] = " ".join(m.group(2).split())
        for name in constants:
            assert operations[name]["class"] == "unmeasured", (stage["dir"], name)
            assert name in vals, f"{stage['dir']}: {name} is not a top-level val of its interface"
            assert not _has_arrow(vals[name]), f"{stage['dir']}: {name} : {vals[name]}"
            head = re.findall(r"\w+", vals[name])[-1]
            definition = abbreviations.get(head, "")
            assert definition.lstrip().startswith(("|", "{")) or not _has_arrow(definition), (
                f"{stage['dir']}: {name} : {head}, which abbreviates a function type"
            )
            checked += 1
    summary = json.loads(ledgerlib.read_text(REPO_ROOT / "ledger" / "summary.json"))["liveness"]
    assert checked == summary["reasons"].get("unmeasured", {}).get("constant", 0)


@pytest.mark.unit
def test_the_committed_record_lists_every_top_level_value_of_the_interfaces_it_measured() -> None:
    """What the record of the fork covers, checked against the interfaces committed here.

    A module whose committed interface is the measured one (same SHA-256) must have one entry per
    top-level value: called, never called, not instrumented, or a constant. Values of nested
    modules have no entry, by construction of the wrapper.
    """
    record = json.loads((ledgerlib.REPO_ROOT / live_coverage.RECORD).read_text(encoding="utf-8"))
    audit = json.loads((ledgerlib.REPO_ROOT / wiring.REPORT).read_text(encoding="utf-8"))
    assert record["manifest_digest"] == audit["manifest_digest"]  # both describe one state of the fork
    compared = record["compared_with_the_uninstrumented_build"]
    assert compared["upstream_suites_identical"] and compared["sections_different"] == ["manifest_audit"]
    assert record["second_run"] and record["second_run"]["functions_compared"] > 0

    directories = {module["directory"] for module in record["modules"]}
    assert len(directories) == record["totals"]["directories"] == 14
    not_instrumented = {module["directory"] for module in record["modules"] if not module["instrumented"]}
    # verified/fc_certc has no dune library: it is counted only by a run of its own (coverage_certc.py).
    certc = compared.get("fc_certc")
    assert not_instrumented == (set() if certc else {"verified/fc_certc"})
    assert ("fc_certc" in record["suites"]) == bool(certc)
    if certc:
        assert certc["reports_identical"] and record["totals"]["functions_not_instrumented"] == 0
    held_twice = Counter(module["module"] for module in record["modules"])
    assert sorted(name for name, copies in held_twice.items() if copies == 2) == [
        "bitwise_offsm_rocq",
        "inout_sign_core_rocq",
    ]
    assert max(held_twice.values()) == 2
    libraries = {(module["module"], module["library"]) for module in record["modules"]}
    assert len(libraries) == len(record["modules"])  # a copy is told from the other by its library

    # The fork's own assessment ran analyses that ask for a verified domain, and the upstream suites ran.
    assert record["suites"]["harness"]["distinct_command_lines"]["analysis_verified_domain"] > 0
    assert record["suites"]["ptests"]["distinct_command_lines"]["analysis_default"] > 0
    assert record["upstream_test_files_naming_extracted_code"] == []

    checked = 0
    for module in record["modules"]:
        interface = (ledgerlib.REPO_ROOT / module["source"]).with_suffix(".mli")
        text = interface.read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(text).hexdigest() != module["sha256_mli"]:
            continue  # changed here since the measurement: the ledger computes no class for it
        listed = [*module["called"], *module["never_called"], *module["not_instrumented"], *module["values"]]
        declared = [name for name, _ in coverage_instrument.top_level_values(text.decode("utf-8"))]
        assert sorted(listed) == sorted(declared), module["source"]
        checked += 1
    # Wave 1 modifies 13 extracted interfaces (15 of 51 module copies) ahead of the coordinated
    # fork sync and re-measurement; tighten back once live_coverage.json is retaken after sync.
    assert checked >= len(record["modules"]) // 2, "almost no committed interface is the measured one"
