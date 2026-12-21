"""Unit and adversarial tests for ``smt_cert certify-wp-out`` and ``certify_wp_out_dir``.

Covers:
1. ``python -m smt_cert --help`` and ``python -m smt_cert certify-wp-out --help``.
2. Fail-closed Wave 1 preflight gate (tampered ``.mlw``, injected axiom, stray ``.mlw``,
   missing ``.mlw``, missing manifest) exiting with code 2 and 0 VCs certified.
3. Fail-closed input validation (missing ``--wp-out``, missing/invalid ``--wp-report-json``).
4. Goal completeness cross-check via ``--wp-report-json`` (trivial Qed allowed with 0
   ``.smt2``; missing ``.smt2`` for solver-discharged goals recorded and rejected under
   ``--strict``; model-prefix matching without false positives).
5. Tier 1 Rocq + Tier 2 SMT fallback & ``--tier2-fallback-only``, ``assumptions_summary``,
   ``status`` transitions (``certified`` / ``partial`` / ``failed``), and strict vs non-strict
   exit codes.
6. Precompiled Wave 1 ``.vo`` library reuse read-only without invoking ``dune build``.
7. Deterministic deduplication of CVC5/Z3/other ``.smt2`` variants across model subdirs.
8. Exact top-level JSON schema, LF line endings, trailing newline, and SHA-256 bindings.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from mlw_sync import CANONICAL_MLW_DIR, DEFAULT_MANIFEST_PATH  # noqa: E402
from smt_cert import wp_certify  # noqa: E402
from smt_cert.wp_certify import (  # noqa: E402
    _canonical_vc_name,
    _discover_wp_out_vcs,
    _goal_matches_discovered_vc,
    certify_wp_out_dir,
    compute_mlw_dir_sha256,
    sha256_bytes,
)

ROCQ_ROOT = PROJECT_ROOT / "rocq"

EXACT_TOP_LEVEL_KEYS = {
    "status",
    "preflight",
    "mlw_dir_sha256",
    "wp_out_dir",
    "wp_report_json",
    "vcs_total",
    "vcs_tier1_rocq",
    "vcs_tier1_rocq_manual",
    "vcs_tier2_smt",
    "vcs_uncertified",
    "missing_vc_goals",
    "assumptions_summary",
    "strategy_policy",
    "selector_overhead_ms_total",
    "tier1_skipped_unsupported",
    "winning_strategy_counts",
    "manual_rocq_proofs",
    "vcs",
    "elapsed_seconds",
}

SAMPLE_SMT2_INT = """\
(set-logic ALL)
;; Goal "wp"
(assert (not (forall ((x Int)) (=> (>= x 0) (>= x 0)))))
(check-sat)
"""

SAMPLE_SMT2_FLOAT = """\
(set-logic ALL)
;; Goal "wp"
(assert (not (forall ((r Real)) (=> (>= r 0.0) (>= r 0.0)))))
(check-sat)
"""


def _make_fake_precompiled_rocq_root(tmp_path: Path) -> Path:
    """Create a rocq_root containing real .v sources plus dummy precompiled .vo files."""
    fake_rocq = tmp_path / "rocq_precompiled"
    shutil.copytree(ROCQ_ROOT, fake_rocq)
    for sub in ("realizations_int_mem", "realizations_float_math"):
        vo_dir = fake_rocq / sub / "_build" / "default"
        vo_dir.mkdir(parents=True, exist_ok=True)
        (vo_dir / "Dummy.vo").write_bytes(b"VO_STUB")
    return fake_rocq


def _ok_tier1(assumption_class: str = "closed") -> dict[str, Any]:
    return {
        "ok": True,
        "stage": "verified",
        "theorem_name": "vc_test",
        "rocq_sha256": "a" * 64,
        "target_invariance_checked": True,
        "uses_reals_or_floats": assumption_class == "stdlib_reals_only",
        "uninterpreted_params": [],
        "user_definitions_inlined": [],
        "user_recursive_defs": [],
        "compile_seconds": 0.05,
        "assumption_class": assumption_class,
        "axioms_used": [] if assumption_class == "closed" else ["Raxioms.R"],
        "unexpected_axioms": [],
        "admitted_count": 0,
        "error": "",
    }


def _fail_tier1(stage: str = "coqc", error: str = "tactic_failed") -> dict[str, Any]:
    res: dict[str, Any] = {
        "ok": False,
        "stage": stage,
        "theorem_name": "vc_test",
        "uses_reals_or_floats": False,
        "error": error,
    }
    if stage == "assumptions":
        res["assumption_class"] = "unexpected_axioms"
        res["unexpected_axioms"] = ["cheat_axiom"]
    return res


def _ok_tier2() -> dict[str, Any]:
    return {
        "ok": True,
        "ethos_verdict": "valid",
        "z3_fallback_only": False,
        "cvc5_alf": {"ok": True, "ethos_passed": True},
        "z3_proof": {"ok": True},
        "alt_ergo_verdict": "not_run",
    }


def _fail_tier2() -> dict[str, Any]:
    return {
        "ok": False,
        "ethos_verdict": "rejected",
        "z3_fallback_only": False,
        "cvc5_alf": {"ok": False, "ethos_rejected": True},
        "z3_proof": {"ok": False},
        "alt_ergo_verdict": "not_run",
    }


def _run_smt_cert_module(*args: str) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    existing_pp = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{PROJECT_ROOT}{os.pathsep}{existing_pp}" if existing_pp else str(PROJECT_ROOT)
    env["PYTHONIOENCODING"] = "utf-8"
    return subprocess.run(
        [sys.executable, "-m", "smt_cert", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        env=env,
        check=False,
    )


# ---------------------------------------------------------------------------
# 1. CLI Entrypoint (`python -m smt_cert`) & Help Output
# ---------------------------------------------------------------------------


def test_module_cli_help_and_certify_wp_out_help() -> None:
    top = _run_smt_cert_module("--help")
    assert top.returncode == 0, top.stderr
    assert "certify-wp-out" in top.stdout

    sub = _run_smt_cert_module("certify-wp-out", "--help")
    assert sub.returncode == 0, sub.stderr
    for flag in (
        "--wp-out",
        "--mlw-dir",
        "--rocq-root",
        "--manifest",
        "--out-json",
        "--wp-report-json",
        "--coqc-timeout",
        "--smt-timeout",
        "--tier2-fallback-only",
        "--strict",
    ):
        assert flag in sub.stdout, f"Missing CLI flag {flag} in help output"


# ---------------------------------------------------------------------------
# 2. Preflight Fail-Closed Gates (Exit Code 2, 0 VCs Certified)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "tamper_kind",
    ["tampered_bytes", "injected_axiom", "stray_mlw", "missing_mlw"],
)
@pytest.mark.parametrize("strict", [False, True])
def test_preflight_fail_closed_variants(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    tamper_kind: str,
    strict: bool,
) -> None:
    mlw_dir = tmp_path / "mlw"
    shutil.copytree(CANONICAL_MLW_DIR, mlw_dir)

    if tamper_kind == "tampered_bytes":
        cint = mlw_dir / "cint.mlw"
        cint.write_text(cint.read_text(encoding="utf-8") + "\n(* tampered *)\n", encoding="utf-8")
    elif tamper_kind == "injected_axiom":
        cint = mlw_dir / "cint.mlw"
        orig = cint.read_text(encoding="utf-8")
        cint.write_text(orig.replace("end\n", "  axiom bogus_hole : false\nend\n", 1), encoding="utf-8")
    elif tamper_kind == "stray_mlw":
        (mlw_dir / "stray_theory.mlw").write_text("theory Stray\n  axiom bad : false\nend\n", encoding="utf-8")
    elif tamper_kind == "missing_mlw":
        (mlw_dir / "cdiv.mlw").unlink()

    wp_out = tmp_path / "wp_out"
    (wp_out / "typed").mkdir(parents=True)
    (wp_out / "typed" / "foo_ensures_Why3_CVC5.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    # Guarantee neither Tier 1 nor Tier 2 is touched when preflight fails.
    def _must_not_run(*args: Any, **kwargs: Any) -> Any:
        raise AssertionError("VC certification must not run when preflight fails")

    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", _must_not_run)
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier2_smt", _must_not_run)

    out_json = tmp_path / "reports" / "out.json"
    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=mlw_dir,
        rocq_root=ROCQ_ROOT,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_json,
        strict=strict,
    )

    assert rc == 2
    assert set(report.keys()) == EXACT_TOP_LEVEL_KEYS
    assert report["status"] == "failed"
    assert report["preflight"]["ok"] is False
    assert report["mlw_dir_sha256"] == compute_mlw_dir_sha256(mlw_dir)
    assert report["vcs_total"] == 0
    assert report["vcs_tier1_rocq"] == 0
    assert report["vcs_tier2_smt"] == 0
    assert report["vcs_uncertified"] == 0
    assert report["missing_vc_goals"] == []
    assert report["assumptions_summary"] == {
        "closed_under_the_global_context": 0,
        "reals_axioms_only": 0,
        "unexpected_axioms": 0,
    }
    assert report["vcs"] == []

    # Verify JSON written deterministically with LF line endings and trailing newline.
    raw_bytes = out_json.read_bytes()
    assert b"\r\n" not in raw_bytes
    assert raw_bytes.endswith(b"\n")
    assert json.loads(raw_bytes.decode("utf-8")) == report


def test_cli_subprocess_preflight_failure_returns_exit_2(tmp_path: Path) -> None:
    mlw_dir = tmp_path / "mlw_bad"
    shutil.copytree(CANONICAL_MLW_DIR, mlw_dir)
    (mlw_dir / "cdiv.mlw").unlink()

    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    out_json = tmp_path / "report.json"

    proc = _run_smt_cert_module(
        "certify-wp-out",
        "--wp-out",
        str(wp_out),
        "--mlw-dir",
        str(mlw_dir),
        "--rocq-root",
        str(ROCQ_ROOT),
        "--manifest",
        str(DEFAULT_MANIFEST_PATH),
        "--out-json",
        str(out_json),
    )
    assert proc.returncode == 2
    assert out_json.is_file()
    data = json.loads(out_json.read_text(encoding="utf-8"))
    assert set(data.keys()) == EXACT_TOP_LEVEL_KEYS
    assert data["status"] == "failed"
    assert data["preflight"]["ok"] is False


def test_preflight_appended_axiom_outside_theory_fails_closed_exit_2(tmp_path: Path) -> None:
    """Appending an axiom after `end` in an .mlw file triggers a parser ValueError; must fail closed with rc=2."""
    mlw_dir = tmp_path / "mlw_parse_err"
    shutil.copytree(CANONICAL_MLW_DIR, mlw_dir)
    cbits = mlw_dir / "cbits.mlw"
    cbits.write_text(cbits.read_text(encoding="utf-8") + "\naxiom evil_backdoor : false\n", encoding="utf-8")

    wp_out = tmp_path / "wp_out"
    (wp_out / "typed").mkdir(parents=True)
    (wp_out / "typed" / "foo_ensures_Why3_CVC5.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")
    out_json = tmp_path / "report_parse_err.json"

    proc = _run_smt_cert_module(
        "certify-wp-out",
        "--wp-out",
        str(wp_out),
        "--mlw-dir",
        str(mlw_dir),
        "--rocq-root",
        str(ROCQ_ROOT),
        "--manifest",
        str(DEFAULT_MANIFEST_PATH),
        "--out-json",
        str(out_json),
        "--strict",
    )
    assert proc.returncode == 2, proc.stderr
    assert out_json.is_file()
    raw_bytes = out_json.read_bytes()
    assert b"\r\n" not in raw_bytes
    assert raw_bytes.endswith(b"\n")
    data = json.loads(raw_bytes.decode("utf-8"))
    assert set(data.keys()) == EXACT_TOP_LEVEL_KEYS
    assert data["status"] == "failed"
    assert data["preflight"]["ok"] is False
    assert data["preflight"]["manifest_ok"] is False
    assert any("[manifest:parse_error]" in err for err in data["preflight"]["errors"])
    assert data["vcs_total"] == 0
    assert data["vcs"] == []


def test_preflight_rocq_audit_parse_error_fails_closed_exit_2(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def _boom(*args: Any, **kwargs: Any) -> Any:
        raise ValueError("corrupted rocq realization")

    monkeypatch.setattr(wp_certify, "audit_mlw_against_rocq", _boom)
    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    out_json = tmp_path / "report_rocq_err.json"

    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=ROCQ_ROOT,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_json,
        strict=True,
    )
    assert rc == 2
    assert report["status"] == "failed"
    assert report["preflight"]["ok"] is False
    assert report["preflight"]["rocq_realization_ok"] is False
    assert any("[rocq:parse_error]" in err for err in report["preflight"]["errors"])
    assert report["vcs_total"] == 0
    assert out_json.is_file()


def test_preflight_missing_manifest_fails_closed(tmp_path: Path) -> None:
    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    out_json = tmp_path / "report.json"

    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=ROCQ_ROOT,
        manifest_path=tmp_path / "missing_manifest.json",
        out_json=out_json,
    )
    assert rc == 2
    assert report["status"] == "failed"
    assert report["preflight"]["ok"] is False
    assert out_json.is_file()


# ---------------------------------------------------------------------------
# 3. Input Validation Fail-Closed (Exit Code 2)
# ---------------------------------------------------------------------------


def test_missing_wp_out_dir_fails_closed_exit_2(tmp_path: Path) -> None:
    out_json = tmp_path / "report.json"
    report, rc = certify_wp_out_dir(
        wp_out_dir=tmp_path / "does_not_exist",
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=ROCQ_ROOT,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_json,
        strict=False,
    )
    assert rc == 2
    assert set(report.keys()) == EXACT_TOP_LEVEL_KEYS
    assert report["status"] == "failed"
    assert report["preflight"]["ok"] is True
    assert report["vcs_total"] == 0
    assert out_json.is_file()


@pytest.mark.parametrize(
    "bad_content",
    [None, "{not valid json", '{"no_goals_key": true}', '["not_a_dict"]'],
)
def test_missing_or_invalid_wp_report_json_fails_closed_exit_2(
    tmp_path: Path,
    bad_content: str | None,
) -> None:
    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    wp_rep = tmp_path / "wp_report.json"
    if bad_content is not None:
        wp_rep.write_text(bad_content, encoding="utf-8")

    out_json = tmp_path / "report.json"
    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=ROCQ_ROOT,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_json,
        wp_report_json=wp_rep,
        strict=False,
    )
    assert rc == 2
    assert set(report.keys()) == EXACT_TOP_LEVEL_KEYS
    assert report["status"] == "failed"
    assert report["wp_report_json"] == str(wp_rep)
    assert out_json.is_file()


# ---------------------------------------------------------------------------
# 4. Goal Completeness Cross-Check via `--wp-report-json`
# ---------------------------------------------------------------------------


def test_wp_report_trivial_qed_goals_allowed_with_zero_smt2(tmp_path: Path) -> None:
    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    wp_rep = tmp_path / "wp_report.json"
    wp_rep.write_text(
        json.dumps(
            [
                {"goal": "typed_f_ensures_qed", "passed": True, "smoke": False, "provers": [{"prover": "qed"}]},
                {"goal": "typed_f_ensures_trivial", "passed": True, "smoke": False, "provers": [{"prover": "trivial"}]},
                {"goal": "typed_f_ensures_script", "passed": True, "smoke": False, "provers": [{"prover": "script"}]},
                {
                    "goal": "typed_f_ensures_unreached",
                    "passed": True,
                    "smoke": False,
                    "provers": [{"prover": "unreached"}],
                },
                {"goal": "typed_f_ensures_empty", "passed": True, "smoke": False, "provers": []},
                {
                    "goal": "typed_f_smoke",
                    "passed": True,
                    "smoke": True,
                    "provers": [{"prover": "CVC5-1.5.0"}],
                },
                {
                    "goal": "typed_f_unproved",
                    "passed": False,
                    "smoke": False,
                    "provers": [{"prover": "CVC5-1.5.0"}],
                },
            ]
        ),
        encoding="utf-8",
    )

    out_json = tmp_path / "report.json"
    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=ROCQ_ROOT,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_json,
        wp_report_json=wp_rep,
        strict=True,
    )
    assert rc == 0
    assert report["status"] == "certified"
    assert report["vcs_total"] == 0
    assert report["vcs_uncertified"] == 0
    assert report["missing_vc_goals"] == []
    assert report["vcs"] == []


def test_wp_report_missing_smt2_for_solver_goal_fails_closed(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fake_rocq = _make_fake_precompiled_rocq_root(tmp_path)
    wp_out = tmp_path / "wp_out"
    (wp_out / "typed").mkdir(parents=True)
    (wp_out / "typed" / "f_ensures_1_Why3_CVC5_1_5_0.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    # Dict wrapper {"goals": [...]} with 1 matched goal and 2 missing solver-discharged goals.
    wp_rep = tmp_path / "wp_report.json"
    wp_rep.write_text(
        json.dumps(
            {
                "goals": [
                    {
                        "goal": "typed_f_ensures_1",
                        "passed": True,
                        "smoke": False,
                        "provers": [{"prover": "CVC5-1.5.0", "verdict": "valid"}],
                    },
                    {
                        "goal": "typed_f_ensures_missing_b",
                        "verdict": "valid",
                        "smoke": False,
                        "provers": [{"prover": "Alt-Ergo-2.6.4", "verdict": "valid"}],
                    },
                    {
                        "goal": "typed_f_ensures_missing_a",
                        "passed": True,
                        "smoke": False,
                        "provers": [{"prover": "Z3-4.13.3", "verdict": "valid"}],
                    },
                ]
            }
        ),
        encoding="utf-8",
    )

    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", lambda *a, **kw: _ok_tier1("closed"))
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier2_smt", lambda *a, **kw: _ok_tier2())

    # Strict mode -> exit code 1
    out_strict = tmp_path / "strict.json"
    report_s, rc_s = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_strict,
        wp_report_json=wp_rep,
        tier2_fallback_only=True,
        strict=True,
    )
    assert rc_s == 1
    assert report_s["status"] == "partial"
    assert report_s["missing_vc_goals"] == ["typed_f_ensures_missing_a", "typed_f_ensures_missing_b"]
    assert report_s["vcs_tier1_rocq"] == 1
    assert report_s["vcs_uncertified"] == 2
    assert report_s["vcs_total"] == 3

    missing_entries = [v for v in report_s["vcs"] if v["error"] == "missing_smt2_vc"]
    assert [e["vc_name"] for e in missing_entries] == ["typed_f_ensures_missing_a", "typed_f_ensures_missing_b"]
    assert all(e["certification"] == "uncertified" for e in missing_entries)

    # Non-strict mode -> exit code 0, same report counts/status
    out_nonstrict = tmp_path / "nonstrict.json"
    report_ns, rc_ns = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_nonstrict,
        wp_report_json=wp_rep,
        tier2_fallback_only=True,
        strict=False,
    )
    assert rc_ns == 0
    assert report_ns["status"] == "partial"
    assert report_ns["vcs_uncertified"] == 2


def test_goal_matching_handles_model_prefixes_without_false_positives(tmp_path: Path) -> None:
    wp_out = tmp_path / "wp_out"
    (wp_out / "typed_ref_int").mkdir(parents=True)
    smt_a = wp_out / "typed_ref_int" / "int_add_ensures_Why3_CVC5.smt2"
    smt_a.write_text(SAMPLE_SMT2_INT, encoding="utf-8")
    discovered = _discover_wp_out_vcs(wp_out)

    assert _goal_matches_discovered_vc("int_add_ensures", discovered, wp_out) is True
    assert _goal_matches_discovered_vc("typed_int_add_ensures", discovered, wp_out) is True
    assert _goal_matches_discovered_vc("typed_ref_int_int_add_ensures", discovered, wp_out) is True
    assert _goal_matches_discovered_vc("bytes_int_add_ensures", discovered, wp_out) is True
    # Must NOT match an unrelated function prefix ending in the same suffix.
    assert _goal_matches_discovered_vc("typed_other_int_add_ensures", discovered, wp_out) is False


# ---------------------------------------------------------------------------
# 5. Tier 1 / Tier 2 Certification, Fallback, Assumptions Summary, Exit Codes
# ---------------------------------------------------------------------------


def test_tier1_success_with_tier2_fallback_only_skips_tier2(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fake_rocq = _make_fake_precompiled_rocq_root(tmp_path)
    wp_out = tmp_path / "wp_out"
    (wp_out / "typed").mkdir(parents=True)
    smt_int = wp_out / "typed" / "a_int_Why3_CVC5.smt2"
    smt_flt = wp_out / "typed" / "b_flt_Why3_CVC5.smt2"
    smt_int.write_text(SAMPLE_SMT2_INT, encoding="utf-8")
    smt_flt.write_text(SAMPLE_SMT2_FLOAT, encoding="utf-8")

    t2_calls: list[str] = []

    def _fake_t1(smt_text: str, vc_name: str, *args: Any, **kwargs: Any) -> dict[str, Any]:
        return _ok_tier1("closed" if "a_int" in vc_name else "stdlib_reals_only")

    def _fake_t2(smt_text: str, vc_name: str, *args: Any, **kwargs: Any) -> dict[str, Any]:
        t2_calls.append(vc_name)
        return _ok_tier2()

    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", _fake_t1)
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier2_smt", _fake_t2)

    out_json = tmp_path / "report.json"
    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_json,
        tier2_fallback_only=True,
        strict=True,
    )

    assert rc == 0
    assert t2_calls == []
    assert set(report.keys()) == EXACT_TOP_LEVEL_KEYS
    assert report["status"] == "certified"
    assert report["mlw_dir_sha256"] == compute_mlw_dir_sha256(CANONICAL_MLW_DIR)
    assert report["vcs_total"] == 2
    assert report["vcs_tier1_rocq"] == 2
    assert report["vcs_tier2_smt"] == 0
    assert report["vcs_uncertified"] == 0
    assert report["assumptions_summary"] == {
        "closed_under_the_global_context": 1,
        "reals_axioms_only": 1,
        "unexpected_axioms": 0,
    }
    assert all(v["certification"] == "tier1_rocq" and v["tier2_smt"] is None for v in report["vcs"])
    assert report["vcs"][0]["smt2_sha256"] == sha256_bytes(SAMPLE_SMT2_INT.encode("utf-8"))
    assert report["vcs"][1]["smt2_sha256"] == sha256_bytes(SAMPLE_SMT2_FLOAT.encode("utf-8"))

    # Without tier2_fallback_only, Tier 2 cross-check runs even when Tier 1 passes.
    out_json_full = tmp_path / "report_full.json"
    report_full, rc_full = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=out_json_full,
        tier2_fallback_only=False,
        strict=True,
    )
    assert rc_full == 0
    assert t2_calls == ["a_int", "b_flt"]
    assert report_full["vcs_tier1_rocq"] == 2
    assert report_full["vcs_tier2_smt"] == 0
    assert all(v["certification"] == "tier1_rocq" and v["tier2_smt"] is not None for v in report_full["vcs"])
    raw_full = out_json_full.read_bytes()
    assert b"\r\n" not in raw_full
    assert raw_full.endswith(b"\n")


def test_tier1_failure_falls_back_to_tier2_and_both_failing_uncertified(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fake_rocq = _make_fake_precompiled_rocq_root(tmp_path)
    wp_out = tmp_path / "wp_out"
    (wp_out / "typed").mkdir(parents=True)
    (wp_out / "typed" / "vc_fallback_Why3_CVC5.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    # Case A: Tier 1 fails -> Tier 2 succeeds => tier2_smt, certified, exit 0 even under strict
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", lambda *a, **kw: _fail_tier1())
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier2_smt", lambda *a, **kw: _ok_tier2())

    rep_t2, rc_t2 = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=tmp_path / "t2.json",
        tier2_fallback_only=True,
        strict=True,
    )
    assert rc_t2 == 0
    assert rep_t2["status"] == "certified"
    assert rep_t2["vcs_tier1_rocq"] == 0
    assert rep_t2["vcs_tier2_smt"] == 1
    assert rep_t2["vcs_uncertified"] == 0
    assert rep_t2["vcs"][0]["certification"] == "tier2_smt"
    assert rep_t2["vcs"][0]["tier2_smt"]["ok"] is True

    # Case B: Both Tier 1 (unexpected axiom) and Tier 2 fail => uncertified, status=failed
    monkeypatch.setattr(
        wp_certify,
        "_certify_single_vc_tier1_rocq",
        lambda *a, **kw: _fail_tier1(stage="assumptions", error="unexpected_axioms:['cheat_axiom']"),
    )
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier2_smt", lambda *a, **kw: _fail_tier2())

    rep_ns, rc_ns = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=tmp_path / "uncert_ns.json",
        tier2_fallback_only=True,
        strict=False,
    )
    assert rc_ns == 0
    assert rep_ns["status"] == "failed"
    assert rep_ns["vcs_uncertified"] == 1
    assert rep_ns["vcs"][0]["certification"] == "uncertified"
    assert rep_ns["assumptions_summary"]["unexpected_axioms"] == 1

    rep_s, rc_s = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=tmp_path / "uncert_s.json",
        tier2_fallback_only=True,
        strict=True,
    )
    assert rc_s == 1
    assert rep_s["status"] == "failed"
    assert rep_s["vcs_uncertified"] == 1


# ---------------------------------------------------------------------------
# 6. Precompiled Wave 1 `.vo` Library Reuse (Read-Only, Zero `dune build`)
# ---------------------------------------------------------------------------


def test_precompiled_vo_reused_without_dune_build(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fake_rocq = _make_fake_precompiled_rocq_root(tmp_path)
    expected_int = fake_rocq / "realizations_int_mem" / "_build" / "default"
    expected_flt = fake_rocq / "realizations_float_math" / "_build" / "default"

    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    (wp_out / "vc_one_Why3_CVC5.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    def _forbid_precompile(*args: Any, **kwargs: Any) -> Any:
        raise AssertionError("_precompile_wave1_rocq_libs must NOT be called when precompiled .vo files exist")

    seen_vo_paths: list[tuple[Path, Path]] = []

    def _capture_t1(
        smt2_text: str,
        vc_name: str,
        vc_work_dir: Path,
        int_mem_vo: Path,
        float_math_vo: Path,
        coqc_timeout_sec: int,
    ) -> dict[str, Any]:
        seen_vo_paths.append((int_mem_vo, float_math_vo))
        return _ok_tier1("closed")

    monkeypatch.setattr(wp_certify, "_precompile_wave1_rocq_libs", _forbid_precompile)
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", _capture_t1)

    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=fake_rocq,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=tmp_path / "reuse.json",
        tier2_fallback_only=True,
        strict=True,
    )
    assert rc == 0
    assert report["status"] == "certified"
    assert seen_vo_paths == [(expected_int, expected_flt)]


def test_absent_precompiled_vo_falls_back_to_precompile(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    wp_out = tmp_path / "wp_out"
    wp_out.mkdir()
    (wp_out / "vc_one_Why3_CVC5.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    precompile_called: list[Path] = []
    stub_int = tmp_path / "built_int"
    stub_flt = tmp_path / "built_flt"
    stub_int.mkdir()
    stub_flt.mkdir()

    def _fake_precompile(rocq_root: Path, work_dir: Path) -> tuple[Path, Path, float]:
        precompile_called.append(rocq_root)
        return stub_int, stub_flt, 0.1

    monkeypatch.setattr(wp_certify, "_precompile_wave1_rocq_libs", _fake_precompile)
    monkeypatch.setattr(wp_certify, "_certify_single_vc_tier1_rocq", lambda *a, **kw: _ok_tier1("closed"))

    # Stock ROCQ_ROOT in repo has no _build/default/*.vo files.
    report, rc = certify_wp_out_dir(
        wp_out_dir=wp_out,
        mlw_dir=CANONICAL_MLW_DIR,
        rocq_root=ROCQ_ROOT,
        manifest_path=DEFAULT_MANIFEST_PATH,
        out_json=tmp_path / "fallback.json",
        tier2_fallback_only=True,
    )
    assert rc == 0
    assert report["status"] == "certified"
    assert precompile_called == [ROCQ_ROOT]


# ---------------------------------------------------------------------------
# 7. VC Discovery & Solver Deduplication Across Model Subdirs
# ---------------------------------------------------------------------------


def test_vc_discovery_and_solver_deduplication_across_model_subdirs(tmp_path: Path) -> None:
    wp_out = tmp_path / "wp_out"
    for sub in ("typed", "typed_ref", "typed_ref_int", "bytes"):
        (wp_out / sub).mkdir(parents=True)

    # Same VC in typed/ with Z3, CVC5, AltErgo -> CVC5 must win.
    (wp_out / "typed" / "alpha_ensures_Why3_Z3_4_13_3.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")
    (wp_out / "typed" / "alpha_ensures_Why3_CVC5_1_5_0.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")
    (wp_out / "typed" / "alpha_ensures_Why3_AltErgo_2_6_4.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    # Same VC across typed/ (Z3) and typed_ref/ (CVC5) -> CVC5 must win.
    (wp_out / "typed" / "beta_assert_Why3_Z3.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")
    (wp_out / "typed_ref" / "beta_assert_Why3_CVC5.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    # Z3 vs other Why3 solver in bytes/ -> Z3 must win.
    (wp_out / "bytes" / "gamma_loop_Why3_OtherSolver.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")
    (wp_out / "bytes" / "gamma_loop_Why3_Z3_4_13_3.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    # Plain flat .smt2 without _Why3_ suffix.
    (wp_out / "delta_flat.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    # Model subdir typed_ref_int with single CVC5 VC.
    (wp_out / "typed_ref_int" / "eps_post_Why3_CVC5.smt2").write_text(SAMPLE_SMT2_INT, encoding="utf-8")

    discovered = _discover_wp_out_vcs(wp_out)
    by_name = {name: p.relative_to(wp_out).as_posix() for name, p in discovered}

    assert list(by_name.keys()) == [
        "alpha_ensures",
        "beta_assert",
        "delta_flat",
        "eps_post",
        "gamma_loop",
    ]
    assert by_name["alpha_ensures"] == "typed/alpha_ensures_Why3_CVC5_1_5_0.smt2"
    assert by_name["beta_assert"] == "typed_ref/beta_assert_Why3_CVC5.smt2"
    assert by_name["gamma_loop"] == "bytes/gamma_loop_Why3_Z3_4_13_3.smt2"
    assert by_name["delta_flat"] == "delta_flat.smt2"
    assert by_name["eps_post"] == "typed_ref_int/eps_post_Why3_CVC5.smt2"


def test_canonical_vc_name_edge_cases() -> None:
    assert _canonical_vc_name(Path("f_ensures_Why3_CVC5_1_5_0.smt2")) == "f_ensures"
    assert _canonical_vc_name(Path("f_ensures_Why3_Z3_4_13_3.smt2")) == "f_ensures"
    assert _canonical_vc_name(Path("f_ensures_Why3_AltErgo.smt2")) == "f_ensures"
    assert _canonical_vc_name(Path("f_ensures_Why3_Alt_Ergo_2_6_4.smt2")) == "f_ensures"
    assert _canonical_vc_name(Path("f_ensures_Why3_CustomProver.smt2")) == "f_ensures"
    assert _canonical_vc_name(Path("plain_vc.smt2")) == "plain_vc"
