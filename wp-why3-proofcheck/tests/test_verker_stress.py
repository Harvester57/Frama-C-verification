"""Host unit, hygiene, Why3 Z3 5.x patch, and report-audit tests for wp-why3-proofcheck/verker_stress."""

from __future__ import annotations

import json
import pathlib
import re
import sys
from typing import Any

import pytest

PKG_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from smt_cert.sexpr import format_sexpr, parse_sexprs  # noqa: E402
from smt_cert.smt_proof_checker import _expand_z3_term_iter  # noqa: E402
from verker_stress import runner, why3_prover_patch  # noqa: E402

REPORT_PATH = PKG_ROOT / "reports" / "verker_stress_report.json"
EMOJI_RE = re.compile("[\U0001f300-\U0001f9ff\U0001fa00-\U0001faff\u2600-\u27bf\ufe0f]+")


def _load_json(path: pathlib.Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))  # type: ignore[no-any-return]


@pytest.mark.unit
def test_verker_target_discovery_and_axiom_filtering(tmp_path: pathlib.Path) -> None:
    src = tmp_path / "src"
    src.mkdir()
    for fn_id in runner.VERKER_PROVED_FUNCTIONS:
        (src / f"{fn_id}.c").write_text("int dummy(void) { return 0; }\n", encoding="utf-8")

    all_targets = runner.discover_verker_targets(tmp_path)
    assert len(all_targets) == 35
    axiom_free = runner.discover_verker_targets(tmp_path, axiom_free_only=True)
    assert len(axiom_free) == 30
    assert all(not t["uses_unproved_axioms"] for t in axiom_free)
    limited = runner.discover_verker_targets(tmp_path, limit=5)
    assert len(limited) == 5

    # Zero GPL VerKer source files vendored anywhere under wp-why3-proofcheck/
    assert list(PKG_ROOT.rglob("*kernel_definitions.h")) == []


@pytest.mark.unit
def test_verker_stress_wp_unsound_and_failure_classification() -> None:
    assert runner.scan_wp_unsound_diagnostics("[wp] Proved goals: 10 / 10\n") == []
    hits = runner.scan_wp_unsound_diagnostics(
        "[wp] Warning: Missing RTE guards\n[wp] Warning: Memory model hypotheses for function 'foo'\n"
    )
    assert len(hits) == 2

    assert runner.classify_tier1_failure({"ok": True}) == "verified"
    assert (
        runner.classify_tier1_failure({"ok": False, "stage": "translation", "error": "Unsupported SMT2 operator `foo`"})
        == "translation_unsupported_op"
    )
    assert runner.classify_tier1_failure({"ok": False, "stage": "coqc", "error": "TIMEOUT after 10s"}) == "coqc_timeout"
    assert (
        runner.classify_tier1_failure({"ok": False, "stage": "coqc", "error": "Error: Unable to unify"})
        == "coqc_proof_failed"
    )


@pytest.mark.unit
def test_why3_z3_5x_patch_idempotent_and_fail_closed(tmp_path: pathlib.Path) -> None:
    sample = '[prover]\nname = "Z3"\nversion_ok  = "^4\\.13\\.[0-9]+$"\nversion_ok  = "^4\\.12\\.[0-9]+$"\n'
    patched, count = why3_prover_patch.patch_why3_z3_5x_conf(sample)
    assert count == 1
    assert why3_prover_patch.Z3_5X_LINE in patched
    assert why3_prover_patch.Z3_413_ANCHOR in patched

    # Idempotent on second call
    patched2, count2 = why3_prover_patch.patch_why3_z3_5x_conf(patched)
    assert count2 == 0
    assert patched2 == patched

    # Fail-closed when anchor is missing
    with pytest.raises(ValueError, match="anchor missing"):
        why3_prover_patch.patch_why3_z3_5x_conf('[prover]\nname = "Z3"\n')

    # CLI check & apply on temp file
    conf_file = tmp_path / "provers-detection-data.conf"
    conf_file.write_text(sample, encoding="utf-8")
    assert why3_prover_patch.main([str(conf_file), "--check"]) == 1
    assert why3_prover_patch.main([str(conf_file)]) == 0
    assert why3_prover_patch.main([str(conf_file), "--check"]) == 0


@pytest.mark.unit
def test_z3_term_expansion_respects_inner_binders() -> None:
    term_env = {"a!1": parse_sexprs("(= x y)")[0], "b!2": parse_sexprs("(+ z 1)")[0]}
    expr = parse_sexprs("(let ((a!1 (+ a!1 b!2))) (forall ((b!2 Int)) (= a!1 b!2)))")[0]
    expanded = _expand_z3_term_iter(expr, term_env)
    assert format_sexpr(expanded) == "(let ((a!1 (+ (= x y) (+ z 1)))) (forall ((b!2 Int)) (= a!1 b!2)))"


@pytest.mark.unit
def test_verker_stress_report_schema_and_hygiene() -> None:
    assert REPORT_PATH.is_file(), f"Missing committed report {REPORT_PATH}"
    report = _load_json(REPORT_PATH)
    assert report["schema_version"] == "1.0"
    assert report["status"] == "completed"
    assert report["verker_source"]["commit"] == "8d2757738390fd5ab66b6d39335cc71466bb9d16"
    assert report["verker_source"]["vendored_in_repo"] is False
    assert report["preflight"]["ok"] is True
    assert report["preflight"]["files_checked"] == 12

    summary = report["summary"]
    assert summary["targets_total"] == 35
    assert summary["targets_axiom_free"] == 30
    assert summary["targets_axiom_bearing"] == 5
    assert summary["vcs_emitted_total"] > 0
    assert summary["vcs_checked_total"] > 0
    assert summary["vcs_certified_total"] == summary["tier1_rocq_certified"] + summary["tier2_smt_certified"]
    assert summary["vcs_certified_total"] + summary["uncertified_vcs"] == summary["vcs_checked_total"]
    assert len(report["targets"]) == 35

    for p in (
        PKG_ROOT / "verker_stress" / "__init__.py",
        PKG_ROOT / "verker_stress" / "runner.py",
        PKG_ROOT / "verker_stress" / "why3_prover_patch.py",
        PKG_ROOT / "verker_stress" / "run_verker_stress.sh",
        pathlib.Path(__file__),
    ):
        raw = p.read_bytes()
        assert b"\r\n" not in raw, f"CRLF detected in {p.name}"
        assert EMOJI_RE.search(raw.decode("utf-8")) is None, f"Emoji detected in {p.name}"
