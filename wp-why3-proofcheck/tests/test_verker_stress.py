"""Host unit, hygiene, Why3 Z3 5.x patch, and report-audit tests for wp-why3-proofcheck/verker_stress."""

from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys
from typing import Any

import pytest

PKG_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from smt_cert import wp_certify  # noqa: E402
from smt_cert.sexpr import format_sexpr, parse_sexprs  # noqa: E402
from smt_cert.smt_proof_checker import (  # noqa: E402
    _expand_z3_term_iter,
    check_cvc5_alf_proof,
    run_ethos_check,
)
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
    assert (
        summary["tier1_rocq_closed"]
        + summary["tier1_rocq_stdlib_reals_only"]
        + summary["tier1_rocq_classical_consistency_witness"]
        == summary["tier1_rocq_certified"]
    )
    assert sum(summary["assumption_class_counts"].values()) == summary["tier1_rocq_certified"]
    assert summary["user_recursive_defs_vcs"] == summary["tier1_rocq_classical_consistency_witness"]
    assert summary["user_recursive_defs_attempted_vcs"] >= summary["user_recursive_defs_vcs"]
    assert summary["consistency_witness_lemmas_total"] >= summary["tier1_rocq_classical_consistency_witness"]
    assert summary["user_fixpoint_defs_vcs"] >= 0
    assert summary["user_ground_table_defs_vcs"] >= 0
    assert summary["trust_step_count"] == 0
    if "ethos_checked" in summary:
        assert summary["ethos_passed"] <= summary["ethos_checked"]
        assert summary["tier2_ethos_certified"] <= summary["tier2_smt_certified"]
        assert summary["ethos_passed"] + summary["tier2_ethos_incomplete"] <= summary["ethos_checked"]
    assert len(report["targets"]) == 35
    for target in report["targets"]:
        assert (
            target["tier1_rocq_closed"]
            + target["tier1_rocq_stdlib_reals_only"]
            + target["tier1_rocq_classical_consistency_witness"]
            == target["tier1_rocq_certified"]
        )
        assert sum(target["assumption_class_counts"].values()) == target["tier1_rocq_certified"]
        assert target["user_recursive_defs_vcs"] == target["tier1_rocq_classical_consistency_witness"]
        assert target["user_recursive_defs_attempted_vcs"] >= target["user_recursive_defs_vcs"]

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


def _setup_fake_ethos(tmp_path: pathlib.Path) -> tuple[pathlib.Path, pathlib.Path]:
    ethos_bin = tmp_path / "bin" / "ethos"
    ethos_bin.parent.mkdir(parents=True, exist_ok=True)
    ethos_bin.write_text("#!/bin/sh\n", encoding="utf-8")
    cpc_dir = tmp_path / "cpc"
    (cpc_dir / "expert").mkdir(parents=True, exist_ok=True)
    (cpc_dir / "Cpc.eo").write_text("; Cpc\n", encoding="utf-8")
    (cpc_dir / "expert" / "CpcExpert.eo").write_text("; CpcExpert\n", encoding="utf-8")
    return ethos_bin, cpc_dir


_SAMPLE_CPC_SMT2 = """
(set-logic ALL)
(declare-fun x () Int)
(assert (<= 0 x))
(assert (< x 0))
(check-sat)
"""

_SAMPLE_CPC_WRAPPED_PROOF = """unsat
(
(declare-fun x () Int)
(declare-consts @num Numeral)
(assume @p1 (<= 0 x))
(assume @p2 (< x 0))
(step @p3 false :rule contra :premises (@p1 @p2))
)
"""


@pytest.mark.unit
def test_run_ethos_check_verdicts_and_missing_fail_closed(
    tmp_path: pathlib.Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # Missing binary or Cpc.eo fails closed
    monkeypatch.delenv("ETHOS_BIN", raising=False)
    monkeypatch.delenv("ETHOS_CPC_DIR", raising=False)
    missing = run_ethos_check(
        _SAMPLE_CPC_WRAPPED_PROOF,
        ethos_bin=tmp_path / "nonexistent_ethos",
        cpc_dir=tmp_path / "nonexistent_cpc",
    )
    assert missing.checked is False
    assert missing.passed is False
    assert missing.rejected is True
    assert missing.verdict == "missing"

    ethos_bin, cpc_dir = _setup_fake_ethos(tmp_path)
    captured_inputs: list[tuple[list[str], str]] = []

    def _mock_run_factory(rc: int, stdout: str, stderr: str = "") -> Any:
        def _mock_run(cmd: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            proof_text = pathlib.Path(cmd[-1]).read_text(encoding="utf-8")
            captured_inputs.append((cmd, proof_text))
            return subprocess.CompletedProcess(cmd, rc, stdout=stdout, stderr=stderr)

        return _mock_run

    # 1. correct verdict: strips unsat + outer parens, prepends Cpc.eo + CpcExpert.eo, uses *.cpc suffix
    monkeypatch.setattr(subprocess, "run", _mock_run_factory(0, "correct\n"))
    res_ok = run_ethos_check(_SAMPLE_CPC_WRAPPED_PROOF, ethos_bin=ethos_bin, cpc_dir=cpc_dir)
    assert res_ok.checked is True
    assert res_ok.passed is True
    assert res_ok.rejected is False
    assert res_ok.verdict == "correct"
    cmd_used, eo_text = captured_inputs[-1]
    assert cmd_used[0] == str(ethos_bin)
    assert cmd_used[-1].endswith(".cpc")
    assert f'(include "{(cpc_dir / "Cpc.eo").as_posix()}")' in eo_text
    assert f'(include "{(cpc_dir / "expert" / "CpcExpert.eo").as_posix()}")' in eo_text
    assert not eo_text.lstrip().startswith("unsat")
    assert not eo_text.strip().endswith("\n)")

    # 2. incomplete rejected by default (allow_incomplete=False)
    monkeypatch.setattr(subprocess, "run", _mock_run_factory(0, "incomplete\n"))
    res_inc_strict = run_ethos_check(_SAMPLE_CPC_WRAPPED_PROOF, ethos_bin=ethos_bin, cpc_dir=cpc_dir)
    assert res_inc_strict.checked is True
    assert res_inc_strict.passed is False
    assert res_inc_strict.rejected is True
    assert res_inc_strict.verdict == "incomplete"

    # 3. incomplete allowed when allow_incomplete=True (still passed=False, rejected=False)
    res_inc_allow = run_ethos_check(
        _SAMPLE_CPC_WRAPPED_PROOF,
        ethos_bin=ethos_bin,
        cpc_dir=cpc_dir,
        allow_incomplete=True,
    )
    assert res_inc_allow.checked is True
    assert res_inc_allow.passed is False
    assert res_inc_allow.rejected is False
    assert res_inc_allow.verdict == "incomplete"

    # 4. error verdict on nonzero rc
    monkeypatch.setattr(subprocess, "run", _mock_run_factory(1, "", "Error: type mismatch"))
    res_err = run_ethos_check(_SAMPLE_CPC_WRAPPED_PROOF, ethos_bin=ethos_bin, cpc_dir=cpc_dir)
    assert res_err.checked is True
    assert res_err.passed is False
    assert res_err.rejected is True
    assert res_err.verdict == "error"

    # 5. timeout fail-closed
    def _mock_timeout(cmd: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
        raise subprocess.TimeoutExpired(cmd=cmd, timeout=1)

    monkeypatch.setattr(subprocess, "run", _mock_timeout)
    res_to = run_ethos_check(_SAMPLE_CPC_WRAPPED_PROOF, ethos_bin=ethos_bin, cpc_dir=cpc_dir, timeout_sec=1)
    assert res_to.checked is True
    assert res_to.passed is False
    assert res_to.rejected is True
    assert res_to.verdict == "timeout"

    # 6. injected (include "/tmp/evil.eo") is rejected fail-closed without calling ethos
    evil_inc_proof = _SAMPLE_CPC_WRAPPED_PROOF.replace(
        "(declare-fun x () Int)",
        '(include "/tmp/evil.eo")\n(declare-fun x () Int)',
    )
    res_evil = run_ethos_check(evil_inc_proof, ethos_bin=ethos_bin, cpc_dir=cpc_dir)
    assert res_evil.passed is False
    assert res_evil.rejected is True
    assert res_evil.verdict == "error"
    assert any("forbidden_cpc_command:include" in e for e in res_evil.errors)

    # 7. comment mentioning Cpc.eo / CpcExpert.eo still gets canonical includes prepended
    monkeypatch.setattr(subprocess, "run", _mock_run_factory(0, "correct\n"))
    comment_spoof = _SAMPLE_CPC_WRAPPED_PROOF.replace(
        "(declare-fun x () Int)",
        "; Cpc.eo CpcExpert.eo\n(declare-fun x () Int)",
    )
    res_spoof = run_ethos_check(comment_spoof, ethos_bin=ethos_bin, cpc_dir=cpc_dir)
    assert res_spoof.passed is True
    _, eo_spoof_text = captured_inputs[-1]
    assert eo_spoof_text.startswith(
        f'(include "{(cpc_dir / "Cpc.eo").as_posix()}")\n(include "{(cpc_dir / "expert" / "CpcExpert.eo").as_posix()}")\n'
    )


@pytest.mark.unit
def test_check_cvc5_alf_proof_with_mocked_ethos(
    tmp_path: pathlib.Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ethos_bin, cpc_dir = _setup_fake_ethos(tmp_path)

    # Structural check without ethos handles CPC wrapped syntax
    r_no_ethos = check_cvc5_alf_proof(_SAMPLE_CPC_WRAPPED_PROOF, _SAMPLE_CPC_SMT2, require_ethos=False)
    assert r_no_ethos.ok is True
    assert r_no_ethos.ethos_checked is False
    assert r_no_ethos.ethos_verdict == "not_run"
    assert r_no_ethos.to_dict()["trust_step_count"] == 0

    # With require_ethos=True and mocked "correct"
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda cmd, **kw: subprocess.CompletedProcess(cmd, 0, stdout="correct\n", stderr=""),
    )
    r_ethos_ok = check_cvc5_alf_proof(
        _SAMPLE_CPC_WRAPPED_PROOF,
        _SAMPLE_CPC_SMT2,
        require_ethos=True,
        ethos_bin=ethos_bin,
        cpc_dir=cpc_dir,
    )
    assert r_ethos_ok.ok is True
    assert r_ethos_ok.ethos_checked is True
    assert r_ethos_ok.ethos_passed is True
    assert r_ethos_ok.ethos_rejected is False
    assert r_ethos_ok.ethos_verdict == "correct"

    # With require_ethos=True and mocked "incomplete"
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda cmd, **kw: subprocess.CompletedProcess(cmd, 0, stdout="incomplete\n", stderr=""),
    )
    r_inc_fail = check_cvc5_alf_proof(
        _SAMPLE_CPC_WRAPPED_PROOF,
        _SAMPLE_CPC_SMT2,
        require_ethos=True,
        allow_incomplete=False,
        ethos_bin=ethos_bin,
        cpc_dir=cpc_dir,
    )
    assert r_inc_fail.ok is False
    assert r_inc_fail.ethos_rejected is True
    assert r_inc_fail.ethos_verdict == "incomplete"

    r_inc_allow = check_cvc5_alf_proof(
        _SAMPLE_CPC_WRAPPED_PROOF,
        _SAMPLE_CPC_SMT2,
        require_ethos=True,
        allow_incomplete=True,
        ethos_bin=ethos_bin,
        cpc_dir=cpc_dir,
    )
    assert r_inc_allow.ok is True
    assert r_inc_allow.ethos_passed is False
    assert r_inc_allow.ethos_rejected is False
    assert r_inc_allow.ethos_verdict == "incomplete"

    # With require_ethos=True and mocked "error"
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda cmd, **kw: subprocess.CompletedProcess(cmd, 1, stdout="", stderr="Error: invalid step"),
    )
    r_err = check_cvc5_alf_proof(
        _SAMPLE_CPC_WRAPPED_PROOF,
        _SAMPLE_CPC_SMT2,
        require_ethos=True,
        ethos_bin=ethos_bin,
        cpc_dir=cpc_dir,
    )
    assert r_err.ok is False
    assert r_err.ethos_rejected is True
    assert r_err.ethos_verdict == "error"


@pytest.mark.unit
def test_z3_never_overrides_ethos_rejection(
    tmp_path: pathlib.Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ethos_bin, cpc_dir = _setup_fake_ethos(tmp_path)
    monkeypatch.setenv("ETHOS_BIN", str(ethos_bin))
    monkeypatch.setenv("ETHOS_CPC_DIR", str(cpc_dir))

    valid_z3 = """unsat
((set-logic ALL)
(declare-fun x () Int)
(proof
(let (($x1 (<= 0 x)))
(let (($x2 (< x 0)))
(let ((@x1 (asserted $x1)))
(let ((@x2 (asserted $x2)))
(let ((@x3 ((_ th-lemma arith farkas 1 1) (or (not $x1) (not $x2)))))
(unit-resolution @x3 @x1 @x2 false))))))))
"""
    fake_cvc5 = tmp_path / "bin" / "cvc5"
    fake_cvc5.write_text("#!/bin/sh\n", encoding="utf-8")
    monkeypatch.setattr(wp_certify, "find_cvc5_cpc_bin", lambda: fake_cvc5)
    monkeypatch.setattr(wp_certify, "_cvc5_supports_cpc", lambda _bin: True)

    def _fake_run_cmd(cmd: list[str], **kwargs: Any) -> tuple[int, str, str, float]:
        exe = pathlib.Path(cmd[0]).name
        if exe == "cvc5":
            return 0, _SAMPLE_CPC_WRAPPED_PROOF, "", 0.01
        if exe == "z3":
            return 0, valid_z3, "", 0.01
        return 1, "", f"unexpected cmd {cmd}", 0.0

    monkeypatch.setattr(wp_certify, "_run_cmd", _fake_run_cmd)

    # Even when Z3 proof passes AND allow_z3_fallback=True, Ethos error MUST fail closed
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda cmd, **kw: subprocess.CompletedProcess(cmd, 1, stdout="", stderr="Error: bad step"),
    )
    res_rejected = wp_certify._certify_single_vc_tier2_smt(
        _SAMPLE_CPC_SMT2,
        "vc_z3_non_override",
        tmp_path,
        None,
        10,
        require_ethos=True,
        allow_incomplete=False,
        allow_z3_fallback=True,
    )
    assert res_rejected["z3_proof"]["ok"] is True
    assert res_rejected["cvc5_alf"]["ethos_rejected"] is True
    assert res_rejected["cvc5_alf"]["ethos_verdict"] == "error"
    assert res_rejected["ok"] is False

    # Same for Ethos incomplete when allow_incomplete=False
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda cmd, **kw: subprocess.CompletedProcess(cmd, 0, stdout="incomplete\n", stderr=""),
    )
    res_incomplete = wp_certify._certify_single_vc_tier2_smt(
        _SAMPLE_CPC_SMT2,
        "vc_z3_non_override_inc",
        tmp_path,
        None,
        10,
        require_ethos=True,
        allow_incomplete=False,
        allow_z3_fallback=True,
    )
    assert res_incomplete["z3_proof"]["ok"] is True
    assert res_incomplete["cvc5_alf"]["ethos_verdict"] == "incomplete"
    assert res_incomplete["ok"] is False

    # When Ethos returns correct, Tier 2 passes cleanly
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda cmd, **kw: subprocess.CompletedProcess(cmd, 0, stdout="correct\n", stderr=""),
    )
    res_ok = wp_certify._certify_single_vc_tier2_smt(
        _SAMPLE_CPC_SMT2,
        "vc_ethos_pass",
        tmp_path,
        None,
        10,
        require_ethos=True,
        allow_incomplete=False,
        allow_z3_fallback=False,
    )
    assert res_ok["ok"] is True
    assert res_ok["cvc5_alf"]["ethos_passed"] is True
    assert res_ok["ethos_verdict"] == "correct"


@pytest.mark.unit
def test_cvc5_cpc_var_list_assumption_matching_and_forgery_rejection() -> None:
    smt2 = """
(set-logic ALL)
(define-fun is_bool ((x Int)) Bool (or (= x 0) (= x 1)))
(declare-fun a () Int)
(assert (is_bool a))
(assert (not (or (= a 0) (= a 1))))
(check-sat)
"""
    proof = """unsat
(
(declare-const is_bool (-> Int Bool))
(define @t1 () (@var "x" Int))
(define @t2 () (@list @t1))
(assume @p1 (forall @t2 (= (is_bool @t1) (or (= @t1 0) (= @t1 1)))))
(assume @p2 (is_bool a))
(assume @p3 (not (or (= a 0) (= a 1))))
(step @p4 false :rule contra :premises (@p1 @p2 @p3))
)
"""
    res_ok = check_cvc5_alf_proof(proof, smt2, require_ethos=False)
    assert res_ok.ok is True, res_ok.errors
    assert res_ok.assumptions_matched == 3
    assert res_ok.unmatched_assumptions == 0

    forged_proof = proof.replace(
        "(assume @p1 (forall @t2 (= (is_bool @t1) (or (= @t1 0) (= @t1 1)))))",
        "(assume @p1 (forall @t2 (= (is_bool @t1) true)))",
    )
    res_forged = check_cvc5_alf_proof(forged_proof, smt2, require_ethos=False)
    assert res_forged.ok is False
    assert res_forged.unmatched_assumptions == 1


@pytest.mark.unit
def test_cvc5_cpc_popped_scope_step_id_reuse_and_same_scope_dup_rejected() -> None:
    smt2 = """
(set-logic ALL)
(declare-fun a () Int)
(assert (<= 0 a))
(assert (< a 0))
(check-sat)
"""
    # Same @p10 reused across two disjoint assume-push/step-pop blocks (matches CVC5 1.5.0 CPC DAG output)
    valid_scoped = """unsat
(
(assume @p1 (<= 0 a))
(assume @p2 (< a 0))
(assume-push @p3 (= a 0))
(step @p10 false :rule contra :premises (@p2 @p3))
(step-pop @p11 (not (= a 0)) :rule scope :premises (@p10))
(assume-push @p4 (not (= a 0)))
(step @p10 false :rule contra :premises (@p1 @p2))
(step-pop @p12 (= a 0) :rule scope :premises (@p10))
(step @p13 false :rule contra :premises (@p11 @p12))
)
"""
    res_ok = check_cvc5_alf_proof(valid_scoped, smt2, require_ethos=False)
    assert res_ok.ok is True, res_ok.errors

    # Same @p10 duplicated inside the SAME scope must still fail closed
    dup_same_scope = """unsat
(
(assume @p1 (<= 0 a))
(assume @p2 (< a 0))
(assume-push @p3 (= a 0))
(step @p10 false :rule contra :premises (@p2 @p3))
(step @p10 false :rule contra :premises (@p2 @p3))
(step-pop @p11 (not (= a 0)) :rule scope :premises (@p10))
(step @p13 false :rule contra :premises (@p1 @p11))
)
"""
    res_dup = check_cvc5_alf_proof(dup_same_scope, smt2, require_ethos=False)
    assert res_dup.ok is False
    assert any("duplicate_step_id:@p10" in e for e in res_dup.errors)

    # Dangling reference to popped @p10 outside step-pop must fail closed
    dangling_popped = """unsat
(
(assume @p1 (<= 0 a))
(assume @p2 (< a 0))
(assume-push @p3 (= a 0))
(step @p10 false :rule contra :premises (@p2 @p3))
(step-pop @p11 (not (= a 0)) :rule scope :premises (@p10))
(step @p13 false :rule contra :premises (@p10))
)
"""
    res_dangle = check_cvc5_alf_proof(dangling_popped, smt2, require_ethos=False)
    assert res_dangle.ok is False
    assert any("dangling_or_forward_premise:@p13->@p10" in e for e in res_dangle.errors)
