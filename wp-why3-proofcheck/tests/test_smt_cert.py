"""Comprehensive unit, adversarial, and report-verification tests for `smt_cert`.

Covers:
1. Live offline `reports/wp_proofcheck_report.json` schema, SHA-256 bindings,
   100% benchmark & VC certification, Tier-1 Rocq replay integrity, zero Admitted,
   zero unexpected axioms, and 100% negative-case rejection.
2. `vc_to_rocq.py` translation fidelity, Flocq literal decoding, hygiene audit,
   and multi-line `Print Assumptions` auditing.
3. `smt_proof_checker.py` fail-closed validation of valid and tampered CVC5 ALF/CPC
   and Z3 S-expression proof DAGs.
4. Fail-closed Wave 1 `mlw_sync` pre-flight gate rejection of injected `.mlw` axioms
   and reverted `#441` guards.
"""

from __future__ import annotations

import json
import shutil
import sys
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from mlw_sync import CANONICAL_MLW_DIR, DEFAULT_MANIFEST_PATH  # noqa: E402
from smt_cert.smt_proof_checker import check_cvc5_alf_proof, check_z3_proof  # noqa: E402
from smt_cert.vc_to_rocq import (  # noqa: E402
    ALLOWED_REALS_AXIOMS,
    audit_rocq_assumptions,
    audit_rocq_source_hygiene,
    build_target_invariance_harness,
    translate_smt2_vc_to_rocq,
)
from smt_cert.wp_certify import (  # noqa: E402
    compute_mlw_dir_sha256,
    run_preflight_mlw_gate,
    sha256_file,
)

REPORT_PATH = PROJECT_ROOT / "reports" / "wp_proofcheck_report.json"


# ---------------------------------------------------------------------------
# 1. Live Offline Report Verification
# ---------------------------------------------------------------------------


def test_live_report_exists_and_passes_all_gates() -> None:
    assert REPORT_PATH.is_file(), f"Missing live certification report: {REPORT_PATH}"
    report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))

    assert report["status"] == "passed"
    assert report["execution_mode"] == "offline_docker_framac_certc"

    # Pre-flight mlw_sync gate consistency
    pf = report["preflight_mlw_gate"]
    assert pf["ok"] is True
    assert pf["manifest_ok"] is True
    assert pf["rocq_realization_ok"] is True
    assert pf["files_checked"] == 12
    assert pf["mlw_dir_sha256"] == compute_mlw_dir_sha256(CANONICAL_MLW_DIR)

    # Aggregate certification metrics
    s = report["summary"]
    assert s["benchmarks_total"] >= 16
    assert s["benchmarks_certified"] == s["benchmarks_total"]
    assert s["vcs_emitted_total"] > 0
    assert s["vcs_uncertified"] == 0
    assert s["total_vc_certification_percent"] == 100.0
    assert s["tier1_rocq_replay_percent"] >= 75.0
    assert s["vcs_rocq_replayed"] + s["vcs_smt_proof_checked"] == s["vcs_emitted_total"]
    assert s["admitted_count"] == 0
    assert s["unexpected_axioms_count"] == 0

    # Negative case rejection must be 100% (>= 8 cases)
    assert s["negative_cases_total"] >= 8
    assert s["negative_cases_rejected"] == s["negative_cases_total"]
    assert s["negative_rejection_percent"] == 100.0

    neg_ids = {n["case_id"] for n in report["negative_cases"]}
    required_negs = {
        "neg_unsound_contract",
        "neg_signed_overflow",
        "neg_float_nan_unsound",
        "neg_mutated_vc_goal",
        "neg_tampered_rocq_proof",
        "neg_tampered_smt_cert",
        "neg_injected_mlw_axiom",
        "neg_shadowed_vc_target",
    }
    assert required_negs.issubset(neg_ids)
    for n in report["negative_cases"]:
        assert n["rejected"] is True, f"Negative case not rejected: {n}"


def test_live_report_per_benchmark_bindings_and_assumptions() -> None:
    report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
    expected_mlw_sha = compute_mlw_dir_sha256(CANONICAL_MLW_DIR)

    domains_seen: set[str] = set()
    for bench in report["benchmarks"]:
        domains_seen.add(bench["domain"])
        assert bench["certified"] is True
        assert bench["wp_all_proved"] is True
        assert bench["uncertified"] == 0
        assert bench["active_mlw_dir_sha256"] == expected_mlw_sha
        src_path = PROJECT_ROOT / bench["c_source"]
        assert src_path.is_file()
        assert bench["c_source_sha256"] == sha256_file(src_path)

        for vc in bench["vcs"]:
            assert len(vc["smt2_sha256"]) == 64
            tier = vc["certification_tier"]
            assert tier in ("rocq_replayed", "smt_proof_checked")
            if tier == "rocq_replayed":
                t1 = vc["tier1_rocq"]
                assert t1["ok"] is True
                assert t1["admitted_count"] == 0
                assert t1["unexpected_axioms"] == []
                assert t1.get("target_invariance_checked") is True
                if not t1["uses_reals_or_floats"]:
                    assert t1["assumption_class"] == "closed"
                    assert t1["axioms_used"] == []
                else:
                    assert t1["assumption_class"] in ("closed", "stdlib_reals_only")
                    assert set(t1["axioms_used"]).issubset(ALLOWED_REALS_AXIOMS)
            else:
                t2 = vc["tier2_smt_cert"]
                assert t2 is not None and t2["ok"] is True
                c_ok = t2["cvc5_alf"]["ok"]
                z_ok = t2["z3_proof"]["ok"]
                assert c_ok or z_ok
                if c_ok:
                    assert t2["cvc5_alf"]["final_false_derived"] is True
                    assert t2["cvc5_alf"]["unmatched_assumptions"] == 0
                if z_ok:
                    assert t2["z3_proof"]["final_false_derived"] is True
                    assert t2["z3_proof"]["unmatched_assumptions"] == 0

    assert {"cint", "cdiv", "cbits", "cfloat_cmath", "memaddr_memory", "loops", "showcase"}.issubset(domains_seen)


# ---------------------------------------------------------------------------
# 2. vc_to_rocq.py Unit Tests
# ---------------------------------------------------------------------------


def test_vc_to_rocq_discrete_goal_translation() -> None:
    smt2 = """
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((i Int) (a addr) (m (Array Int Int)))
      (=>
        (<= (region (base a)) 0)
        (=>
          (linked m)
          (=>
            (is_sint32 i)
            (=> (<= 0 i) (<= 0 (land 15 i)))))))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "unit_discrete")
    assert res.ok is True
    assert res.uses_reals_or_floats is False
    assert "region" in res.uninterpreted_params
    assert "linked" in res.uninterpreted_params
    assert "WpWhy3FloatMath" not in res.rocq_source
    assert "Local Existing Instance MemAddr.DecEq_addr." in res.rocq_source
    assert "Cbits.land" in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


def test_vc_to_rocq_float_literal_decoding() -> None:
    smt2 = """
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((f Float32))
      (=>
        (fp.isFinite32 f)
        (fp.isFinite32 (fp #b0 #b01111111 #b00000000000000000000000))))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "unit_float")
    assert res.ok is True
    assert res.uses_reals_or_floats is True
    assert "WpWhy3FloatMath" in res.rocq_source
    assert "@B754_finite 24 128 false (8388608%positive) (-23%Z) eq_refl" in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


def test_vc_to_rocq_missing_goal_marker_fails_closed() -> None:
    res = translate_smt2_vc_to_rocq("(set-logic ALL)\n(assert (= 0 1))\n(check-sat)\n", "bad")
    assert res.ok is False
    assert "Goal" in res.error


def test_rocq_hygiene_and_assumptions_fail_closed() -> None:
    assert "forbidden_rocq_construct:admitted" in audit_rocq_source_hygiene(
        "Theorem t : True. Proof. Admitted.", require_invariance=False
    )
    assert "forbidden_rocq_construct:axiom" in audit_rocq_source_hygiene(
        "Axiom cheat : False.\nTheorem t : True. Proof. exact I. Qed.", require_invariance=False
    )
    assert "forbidden_rocq_construct:admit" in audit_rocq_source_hygiene(
        "Theorem t : True. Proof. admit. Qed.", require_invariance=False
    )
    # Expanded Vernac environment-hijack rules
    assert "forbidden_rocq_construct:notation" in audit_rocq_source_hygiene(
        'Local Notation "x <= y" := True.\nTheorem t : True. Proof. exact I. Qed.', require_invariance=False
    )
    assert "forbidden_rocq_construct:option_mutation" in audit_rocq_source_hygiene(
        "Unset Guard Checking.\nTheorem t : True. Proof. exact I. Qed.", require_invariance=False
    )
    assert "forbidden_rocq_construct:section_or_module" in audit_rocq_source_hygiene(
        "Section S.\nTheorem t : True. Proof. exact I. Qed.", require_invariance=False
    )
    assert "forbidden_rocq_construct:coercion_or_canonical" in audit_rocq_source_hygiene(
        "Coercion f : Z >-> Prop.\nTheorem t : True. Proof. exact I. Qed.", require_invariance=False
    )
    assert "forbidden_rocq_construct:opacity_or_strategy" in audit_rocq_source_hygiene(
        "Opaque Z.add.\nTheorem t : True. Proof. exact I. Qed.", require_invariance=False
    )
    assert "forbidden_rocq_construct:stray_import" in audit_rocq_source_hygiene(
        "From Stdlib Require Import Classical.\nTheorem t : True. Proof. exact I. Qed.", require_invariance=False
    )
    assert "forbidden_rocq_construct:instance" in audit_rocq_source_hygiene(
        "Instance bad_inst : True := I.\nTheorem t : True. Proof. exact I. Qed.", require_invariance=False
    )
    assert "missing_target_invariance_check" in audit_rocq_source_hygiene(
        "Theorem t : True. Proof. exact I. Qed.", require_invariance=True
    )

    harness = build_target_invariance_harness(
        header_env="From Stdlib Require Import ZArith Lia Bool.\nOpen Scope Z_scope.",
        helper_block="Lemma helper_ok : 0 <= 1. Proof. lia. Qed.",
        theorem_name="vc_unit_ok",
        target_stmt="forall x : Z, x = x",
        proof_body="intro x. reflexivity.",
    )
    assert audit_rocq_source_hygiene(harness) == []
    assert "eval cbv delta [__wp_target_before]" in harness

    closed = audit_rocq_assumptions("Closed under the global context", allow_reals_axioms=False)
    assert closed["ok"] is True and closed["assumption_class"] == "closed"

    multiline_reals = """Axioms:
ClassicalDedekindReals.sig_not_dec : forall P : Prop, {~ ~ P} + {~ P}
ClassicalDedekindReals.sig_forall_dec :
  forall P : nat -> Prop,
  (forall n : nat, {P n} + {~ P n}) ->
  {n : nat | ~ P n} + {forall n : nat, P n}
FunctionalExtensionality.functional_extensionality_dep :
  forall (A : Type) (B : A -> Type) (f g : forall x : A, B x),
  (forall x : A, f x = g x) -> f = g
"""
    ok_reals = audit_rocq_assumptions(multiline_reals, allow_reals_axioms=True)
    assert ok_reals["ok"] is True
    assert ok_reals["assumption_class"] == "stdlib_reals_only"
    assert ok_reals["unexpected_axioms"] == []

    # Reals axioms must be rejected on discrete VCs!
    bad_discrete = audit_rocq_assumptions(multiline_reals, allow_reals_axioms=False)
    assert bad_discrete["ok"] is False

    # Custom cheat axiom must always be rejected even with allow_reals_axioms=True
    cheat_out = "Axioms:\ncheat_false : False\n"
    bad_cheat = audit_rocq_assumptions(cheat_out, allow_reals_axioms=True)
    assert bad_cheat["ok"] is False
    assert "cheat_false" in bad_cheat["unexpected_axioms"]


# ---------------------------------------------------------------------------
# 3. smt_proof_checker.py Unit Tests (CVC5 ALF & Z3)
# ---------------------------------------------------------------------------


_SAMPLE_SMT2 = """
(set-logic ALL)
(declare-fun x () Int)
(assert (<= 0 x))
(assert (< x 0))
(check-sat)
"""


def test_cvc5_alf_checker_accepts_valid_and_rejects_tampered() -> None:
    valid_alf = """unsat
(declare-fun x () Int)
(define @t1 () (<= 0 x))
(define @t2 () (< x 0))
(assume @p1 @t1)
(assume @p2 @t2)
; trust MACRO_ARITH_SCALE_SUM_UB
(step @p3 false :rule trust :premises (@p1 @p2) :args (false))
"""
    ok_res = check_cvc5_alf_proof(valid_alf, _SAMPLE_SMT2)
    assert ok_res.ok is True
    assert ok_res.final_false_derived is True
    assert ok_res.assumptions_checked == 2
    assert ok_res.assumptions_matched == 2
    assert ok_res.trust_steps == 1
    assert ok_res.trust_rule_breakdown == {"MACRO_ARITH_SCALE_SUM_UB": 1}

    # Tamper 1: Forged assumption not in SMT2
    forged = valid_alf.replace("(assume @p2 @t2)", "(assume @p2 (= 0 1))")
    r_forged = check_cvc5_alf_proof(forged, _SAMPLE_SMT2)
    assert r_forged.ok is False
    assert r_forged.unmatched_assumptions == 1

    # Tamper 2: Dangling/forward premise reference
    dangling = valid_alf.replace(":premises (@p1 @p2)", ":premises (@p1 @p999)")
    r_dang = check_cvc5_alf_proof(dangling, _SAMPLE_SMT2)
    assert r_dang.ok is False
    assert any("dangling" in e for e in r_dang.errors)

    # Tamper 3: Final step does not derive false
    no_false = valid_alf.replace("(step @p3 false ", "(step @p3 (= x x) ")
    r_nf = check_cvc5_alf_proof(no_false, _SAMPLE_SMT2)
    assert r_nf.ok is False

    # Tamper 4: Unclosed assume-push scope
    unclosed = """unsat
(assume @p1 (<= 0 x))
(assume-push @p2 (= 0 1))
(step @p3 false :rule contra :premises (@p1 @p2))
"""
    r_unc = check_cvc5_alf_proof(unclosed, _SAMPLE_SMT2)
    assert r_unc.ok is False
    assert any("unclosed" in e for e in r_unc.errors)

    # Tamper 5: Non-unsat verdict
    r_sat = check_cvc5_alf_proof("sat\n", _SAMPLE_SMT2)
    assert r_sat.ok is False


def test_z3_proof_checker_accepts_valid_and_rejects_tampered() -> None:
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
    ok_res = check_z3_proof(valid_z3, _SAMPLE_SMT2)
    assert ok_res.ok is True
    assert ok_res.final_false_derived is True
    assert ok_res.assumptions_checked == 2
    assert ok_res.assumptions_matched == 2
    assert ok_res.theory_steps == 1
    assert ok_res.theory_breakdown == {"arith": 1}

    # Tamper 1: Forged asserted leaf
    forged = valid_z3.replace("(asserted $x2)", "(asserted (= 0 1))")
    r_forged = check_z3_proof(forged, _SAMPLE_SMT2)
    assert r_forged.ok is False
    assert r_forged.unmatched_assumptions == 1

    # Tamper 2: Undischarged hypothesis leaking to root false
    leaked_hyp = valid_z3.replace("(asserted $x2)", "(hypothesis $x2)")
    r_hyp = check_z3_proof(leaked_hyp, _SAMPLE_SMT2)
    assert r_hyp.ok is False
    assert any("undischarged" in e for e in r_hyp.errors)

    # Tamper 3: Root conclusion not false
    not_false = valid_z3.replace("@x1 @x2 false", "@x1 @x2 true")
    r_nf = check_z3_proof(not_false, _SAMPLE_SMT2)
    assert r_nf.ok is False

    # Tamper 4: Unknown Z3 proof rule
    bad_rule = valid_z3.replace("unit-resolution", "magic-oracle")
    r_br = check_z3_proof(bad_rule, _SAMPLE_SMT2)
    assert r_br.ok is False


# ---------------------------------------------------------------------------
# 4. Pre-flight Fail-Closed mlw_sync Gate Tests
# ---------------------------------------------------------------------------


def test_preflight_gate_passes_canonical_and_rejects_injected_axiom(tmp_path: Path) -> None:
    rocq_root = PROJECT_ROOT / "rocq"
    pf_ok = run_preflight_mlw_gate(CANONICAL_MLW_DIR, rocq_root, DEFAULT_MANIFEST_PATH)
    assert pf_ok.ok is True
    assert pf_ok.files_checked == 12

    # Inject an unverified axiom into cint.mlw -> must fail closed
    tampered_dir = tmp_path / "mlw_injected"
    shutil.copytree(CANONICAL_MLW_DIR, tampered_dir)
    cint_p = tampered_dir / "cint.mlw"
    cint_p.write_text(
        cint_p.read_text(encoding="utf-8").replace("end\n", "  axiom bogus_test_axiom : false\nend\n", 1),
        encoding="utf-8",
    )
    pf_bad = run_preflight_mlw_gate(tampered_dir, rocq_root, DEFAULT_MANIFEST_PATH)
    assert pf_bad.ok is False
    assert pf_bad.manifest_ok is False
    assert pf_bad.rocq_realization_ok is False
    assert len(pf_bad.errors) > 0

    # Revert issue #441 guard on cfloat.mlw -> must fail closed
    reverted_dir = tmp_path / "mlw_reverted_441"
    shutil.copytree(CANONICAL_MLW_DIR, reverted_dir)
    cfloat_p = reverted_dir / "cfloat.mlw"
    cfloat_txt = cfloat_p.read_text(encoding="utf-8")
    assert "is_finite_f32 f ->" in cfloat_txt
    cfloat_p.write_text(cfloat_txt.replace("is_finite_f32 f -> ", "", 1), encoding="utf-8")
    pf_441 = run_preflight_mlw_gate(reverted_dir, rocq_root, DEFAULT_MANIFEST_PATH)
    assert pf_441.ok is False
    assert pf_441.manifest_ok is False
    assert pf_441.rocq_realization_ok is False
