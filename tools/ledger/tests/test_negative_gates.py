"""Consolidated Phase 6 negative tests for every alignment gate (docs/ALIGNMENT_PLAN.md Verification).

Each test perturbs a clean fixture or repository view and proves the corresponding CI gate fails:
  1. Hand-editing a generated README.md number -> `render_docs.py --check` fails.
  2. Introducing an unallowlisted `Extract Constant` stub -> `check_extraction.py` fails.
  3. Re-pointing a core call at a constant -> `wiring.py` flags `constant_arguments` and `liveness.py`
     drops the operation out of Class A (`C` when every call is constant).
  4. Adding a fallback branch to an `A1` site -> `liveness.py` downgrades `A1 -> B` and `ratchet.py`
     rejects the unwaived regression.
  5. Relabeling a probe-only defect as `soundness` -> `issue_classes.py` keeps `evidence:probe` /
     `impact:api-invariant` / `soundness=False` and `issue_batch.py` plans removal of `soundness`.
  6. Dropping Class A count or regressing `A1`/`A2` -> `B`/`C`/`D` without a waiver ->
     `ratchet.py --check` fails (exit 1).
"""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

import check_extraction
import extraction
import issue_batch
import issue_classes
import ledgerlib
import liveness
import pytest
import ratchet
import render_docs
import wiring


def _git_init(repo: Path) -> None:
    subprocess.run(["git", "init", "-q", str(repo)], check=True)
    subprocess.run(["git", "-C", str(repo), "add", "-A"], check=True)
    subprocess.run(
        ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-qm", "init"],
        check=True,
    )


@pytest.mark.unit
def test_negative_gate_1_hand_edited_readme_number_fails_render_docs_check(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    fresh = render_docs.rendered_files()
    tampered = re.sub(r"`(\d[\d,]*)` extraction roots", "`99,999` extraction roots", fresh["README.md"], count=1)
    assert tampered != fresh["README.md"]
    for rel, text in fresh.items():
        ledgerlib.write_text(tmp_path / rel, tampered if rel == "README.md" else text)
    monkeypatch.setattr(render_docs, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(render_docs, "rendered_files", lambda: fresh)
    assert render_docs.main(["--check"]) == 1
    assert render_docs.out_of_date() == ["README.md"]


@pytest.mark.unit
def test_negative_gate_2_unallowlisted_extract_constant_stub_fails_check_extraction(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    (tmp_path / "demo-verified" / "rocq" / "extracted").mkdir(parents=True)
    (tmp_path / "ledger").mkdir(parents=True)
    (tmp_path / "demo-verified" / "rocq" / "Extract.v").write_text(
        'Extract Constant Demo.unreviewed_stub => "(fun _ -> 0)".\nExtraction "demo_core_rocq.ml" api_ok.\n',
        encoding="utf-8",
    )
    (tmp_path / "demo-verified" / "rocq" / "extracted" / "demo_core_rocq.ml").write_text(
        "let api_ok x = x\n",
        encoding="utf-8",
    )
    (tmp_path / "ledger" / "extraction_allowlist.toml").write_text(
        "generic_lambdas = []\nconstants = []\ninductives = []\nfindings = []\nunsettled = []\nlibraries = []\n",
        encoding="utf-8",
    )
    (tmp_path / "ledger" / "extraction_probe.json").write_text(
        json.dumps({"image": "test", "rocq": "9.2.0", "ocaml": "5.5.2", "note": "test", "signatures": {}, "cases": []}),
        encoding="utf-8",
    )
    _git_init(tmp_path)
    monkeypatch.setattr(ledgerlib, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(check_extraction, "ledgerlib", ledgerlib)
    report = extraction.build(tmp_path)
    problems = extraction.problem_lines(report)
    assert problems, "unallowlisted Extract Constant stub must produce check_extraction problems"
    assert any("Demo.unreviewed_stub" in p or "unreviewed" in p.lower() for p in problems)
    assert check_extraction.main() == 1


@pytest.mark.unit
def test_negative_gate_3_repointing_core_call_at_constant_flags_wiring_and_drops_class_a(tmp_path: Path) -> None:
    fork = tmp_path / "fork"
    (fork / "src").mkdir(parents=True)
    (fork / "verified").mkdir()
    (fork / "src" / "patched.ml").write_text("let f x = x + 1\n", encoding="utf-8")
    _git_init(fork)
    base = subprocess.run(
        ["git", "-C", str(fork), "rev-parse", "HEAD"], capture_output=True, text=True, check=True
    ).stdout.strip()
    (fork / "src" / "patched.ml").write_text("let f _x = Demo_core_rocq.api_add 0 1\n", encoding="utf-8")
    (fork / "src" / "demo_core_rocq.ml").write_text("let api_add a b = a + b\n", encoding="utf-8")
    manifest = {
        "upstream_base_commit": base,
        "files": [{"path": "src/demo_core_rocq.ml", "kind": "extracted_core", "sha256": "0"}],
        "patched_upstream_files": {"layer": ["src/patched.ml"]},
    }
    (fork / "verified" / "VERIFIED_MANIFEST.json").write_text(json.dumps(manifest), encoding="utf-8")

    raw_report = {
        "implementations_read": 2,
        "unreadable": [],
        "sources": ["src/patched.ml", "src/demo_core_rocq.ml"],
        "sites": [
            {
                "file": "src/patched.ml",
                "line": 1,
                "rule": "constant_arguments",
                "inside": "f",
                "callee": "Demo_core_rocq.api_add",
                "text": "Demo_core_rocq.api_add 0 1",
                "applications": [{"callee": "Demo_core_rocq.api_add", "line": 1, "column": 11}],
            }
        ],
        "values_calling_a_core": [
            {
                "file": "src/patched.ml",
                "line": 1,
                "value": "f",
                "core_calls": 1,
                "results_core": 1,
                "results_native": 0,
                "results_neutral": 0,
                "has_try": False,
            }
        ],
        "core_calls": [
            {"file": "src/patched.ml", "inside": "f", "callee": "Demo_core_rocq.api_add", "sites": 1, "references": 1}
        ],
    }
    summary = wiring.summarize(raw_report, fork, "d" * 64, "sha256:test")
    assert len(summary["sites"]) == 1
    assert summary["sites"][0]["rule"] == "constant_arguments"
    assert summary["totals"]["flagged_sites_by_rule"]["constant_arguments"] == 1

    # Even if runtime coverage sees default analysis calls, liveness classifies constant-only calls as C (not A1).
    measured = {"measured": True, "calls": {"analysis_default": 10}, "distinct_inputs": {"analysis_default": 1}}
    static = liveness._merge([summary["functions"][0]])
    verdict = liveness.classify(measured, static, has_differential=True)
    assert verdict["class"] == "C"
    assert verdict["reason"] == "every_application_not_live"


@pytest.mark.unit
def test_negative_gate_4_adding_fallback_branch_to_a1_site_downgrades_to_b_and_fails_ratchet() -> None:
    measured = {"measured": True, "calls": {"analysis_default": 25}, "distinct_inputs": {"analysis_default": 12}}
    clean_static = {
        "call_sites": 1,
        "references": 1,
        "flagged": {},
        "not_live_applications": 0,
        "callers": [
            {
                "file": "src/kernel_services/abstract_interp/ival.ml",
                "value": "add",
                "sites": 1,
                "results_core": 1,
                "results_native": 0,
            }
        ],
    }
    before = liveness.classify(measured, clean_static, has_differential=True)
    assert before["class"] == "A1"

    # Perturbation: add a native fallback branch (`results_native = 1`) beside the extracted call.
    fallback_static = {
        "call_sites": 1,
        "references": 1,
        "flagged": {},
        "not_live_applications": 0,
        "callers": [
            {
                "file": "src/kernel_services/abstract_interp/ival.ml",
                "value": "add",
                "sites": 1,
                "results_core": 1,
                "results_native": 1,
            }
        ],
    }
    after = liveness.classify(measured, fallback_static, has_differential=True)
    assert after["class"] == "B"
    assert after["reason"] == "hand_written_beside"

    baseline = {
        "class_a_total": 1,
        "counts": {"A1": 1, "A2": 0, "B": 0, "C": 0, "D": 0, "unmeasured": 0},
        "class_a_operations": {"ival-verified": {"api_add": before["class"]}},
    }
    current = {
        "class_a_total": 0,
        "counts": {"A1": 0, "A2": 0, "B": 1, "C": 0, "D": 0, "unmeasured": 0},
        "class_a_operations": {},
        "all_operations": {"ival-verified": {"api_add": after["class"]}},
    }
    ratchet_verdict = ratchet.evaluate(baseline, current, {"operation_waivers": [], "count_waivers": []})
    assert ratchet_verdict["passed"] is False
    assert ratchet_verdict["regressions"] == [
        {"stage": "ival-verified", "operation": "api_add", "from_class": "A1", "to_class": "B"}
    ]


@pytest.mark.unit
def test_negative_gate_5_relabeling_probe_only_defect_as_soundness_is_rejected() -> None:
    """Even if a probe-only issue is hand-labeled `soundness` on GitHub, the ledger rejects it."""
    snapshot = [
        {
            "number": 999,
            "state": "OPEN",
            "labels": ["bug", "soundness", "upstream-pending"],
            "named": [],
        }
    ]
    rows = [
        {
            "stage": "demo-verified",
            "id": "probe_only_bug",
            "issue": 999,
            "evidence_tier": "probe",
            "reproducer": {"commands": [{"kind": "probe"}]},
        }
    ]
    built = issue_classes.build(snapshot, rows, {"cases": {}, "row_cases": {}, "issues": {}}, {}, {})
    entry = built["issues"]["999"]
    assert entry["source"] == "probe"
    assert entry["evidence"] == "probe"
    assert entry["reach"] == "api-only"
    assert entry["impacts"] == ["api-invariant"]
    assert entry["soundness"] is False
    assert entry["confirmed"] is False
    assert "impact:soundness" not in entry["labels"]

    totals = issue_classes.totals(built)
    # The snapshot carries `soundness`, while computed soundness is 0: mismatch exposed by totals & batch plan.
    assert totals["carrying_the_soundness_label"] == 1
    assert totals["impact_soundness"] == 0
    assert totals["carrying_it_and_computed_soundness"] == 0

    live_issue = {
        "number": 999,
        "state": "OPEN",
        "labels": ["bug", "soundness", "upstream-pending"],
        "body": "probe only",
    }
    data = {"issues": built["issues"], "dedup": {}, "cases": {}, "rows": {}, "defects": {}}
    planned = issue_batch.plan(data, {"issues": [live_issue], "labels": []}, skip=("bodies",))
    action = planned["actions"]["999"]
    assert "soundness" in action["remove"]
    assert "evidence:probe" in action["add"]
    assert "impact:api-invariant" in action["add"]


@pytest.mark.unit
def test_negative_gate_6_ratchet_cli_exits_nonzero_on_unwaived_class_a_drop(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    (tmp_path / "ledger").mkdir(parents=True)
    baseline = {
        "note": ratchet.NOTE,
        "taken_on": "2026-12-15",
        "manifest_digest": "a" * 64,
        "class_a_total": 2,
        "counts": {"A1": 1, "A2": 1, "B": 0, "C": 0, "D": 0, "unmeasured": 0},
        "class_a_operations": {
            "ival-verified": {"api_add": "A1"},
            "octagons-verified": {"api_join": "A2"},
        },
        "all_operations": {
            "ival-verified": {"api_add": "A1"},
            "octagons-verified": {"api_join": "A2"},
        },
    }
    regressed = {
        **baseline,
        "class_a_total": 1,
        "counts": {"A1": 0, "A2": 1, "B": 1, "C": 0, "D": 0, "unmeasured": 0},
        "class_a_operations": {"octagons-verified": {"api_join": "A2"}},
        "all_operations": {
            "ival-verified": {"api_add": "B"},
            "octagons-verified": {"api_join": "A2"},
        },
    }
    ratchet.write_baseline(tmp_path, baseline)
    (tmp_path / ratchet.WAIVERS).write_text("operation_waivers = []\ncount_waivers = []\n", encoding="utf-8")
    monkeypatch.setattr(ledgerlib, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(ratchet, "extract_liveness_snapshot", lambda _root: regressed)
    assert ratchet.main(["--check"]) == 1
