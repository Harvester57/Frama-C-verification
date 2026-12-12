"""Tests of the Phase 2 measurements: live coverage, the static wiring audit and the classes built on them."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import ledgerlib
import live_coverage
import liveness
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


def _report(ml: bytes, mli: bytes) -> dict[str, Any]:
    return {
        "schema": 2,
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
            _row("demo_rocq", "top", kind="value", arity=0, instrumented=False),
        ],
    }  # fmt: skip


@pytest.mark.unit
def test_coverage_record_speaks_only_for_the_files_that_were_measured(tmp_path: Path) -> None:
    ml, mli = b"let api_live x = x\n", b"val api_live : int -> int\n"
    extracted = tmp_path / "demo-verified" / "rocq" / "extracted"
    extracted.mkdir(parents=True)
    (extracted / "demo_rocq.ml").write_bytes(ml)
    (extracted / "demo_rocq.mli").write_bytes(mli)
    (tmp_path / "ledger").mkdir()
    reduced = live_coverage.reduce(_report(ml, mli), _CLEAN)
    (module,) = reduced["modules"]
    assert sorted(module["called"]) == ["api_live", "api_probe_only"]
    assert module["never_called"] == ["api_never"] and module["values"] == ["top"]
    (tmp_path / live_coverage.RECORD).write_text(json.dumps(reduced), encoding="utf-8")

    names = ["api_live", "api_probe_only", "api_never", "top", "not_a_function_of_the_interface"]
    built = live_coverage.build(tmp_path, {"demo-verified": names, "absent-verified": ["x"]})
    stage = built["by_stage"]["demo-verified"]
    assert stage["in_the_fork"] and not stage["stale"]
    assert stage["operations"]["api_live"] == {
        "measured": True,
        "calls": {"analysis_default": 9},
        "distinct_inputs": {"analysis_default": 5},
        "lower_bound": [],
    }
    assert stage["operations"]["api_probe_only"]["calls"] == {"loaded_code": 3}
    assert stage["operations"]["api_never"] == {"measured": True, "calls": {}, "distinct_inputs": {}, "lower_bound": []}
    assert stage["operations"]["top"] == {"measured": False, "value": True}
    assert stage["operations"]["not_a_function_of_the_interface"] == {"measured": False, "not_in_the_interface": True}
    assert built["by_stage"]["absent-verified"] == {"in_the_fork": False, "modules": [], "operations": {}}

    # One byte of the extracted file changes: the record no longer speaks for the stage.
    (extracted / "demo_rocq.ml").write_bytes(ml + b"\n")
    stale = live_coverage.build(tmp_path, {"demo-verified": names})["by_stage"]["demo-verified"]
    assert stale["stale"] and all(op == {"measured": False} for op in stale["operations"].values())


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
        (_measured(analysis_verified_domain=2, loaded_code=9), _static(partly_constant_record=1), True, "A2"),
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
    ml, mli = b"let api_live x = x\n", b"val api_live : int -> int\n"
    extracted = tmp_path / "demo-verified" / "rocq" / "extracted"
    extracted.mkdir(parents=True)
    (extracted / "demo_rocq.ml").write_bytes(ml)
    (extracted / "demo_rocq.mli").write_bytes(mli)
    (tmp_path / "ledger").mkdir()
    stages = [{"dir": "demo-verified", "operations": {"stage_operations": ["api_live", "api_never"]}}]

    missing = liveness.build(tmp_path, stages)
    assert missing["measured"] is False and missing["classes"]["unmeasured"] == 2

    (tmp_path / live_coverage.RECORD).write_text(
        json.dumps(live_coverage.reduce(_report(ml, mli), _CLEAN)), encoding="utf-8"
    )
    audit = {
        "manifest_digest": "e" * 64, "image": "sha256:image", "taken_on": "2026-12-12",
        "inputs": {}, "totals": {}, "rules": {}, "method": "",
        "functions": [
            {"callee": "Demo_rocq.api_live", "module": "Demo_rocq", "function": "api_live", "call_sites": 1,
             "references": 1, "flagged": {}, "not_live_applications": 0,
             "callers": [{"file": "a.ml", "value": "f", "sites": 1, "references": 1, "results_core": 1, "results_native": 0}]},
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
    assert stage["classes"] == {"A1": 1, "A2": 0, "B": 0, "C": 0, "D": 1, "unmeasured": 0}
    assert built["classes"]["A1"] == 1
