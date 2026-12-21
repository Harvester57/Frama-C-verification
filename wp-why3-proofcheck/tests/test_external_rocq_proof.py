"""Unit and live-Rocq tests for Workstream C1: modular Tier-1 strategies,
read-only skeleton export, and zero-trust external Rocq proof verification.
"""

from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from pathlib import Path
from unittest.mock import patch

import pytest

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from smt_cert.vc_to_rocq import (  # noqa: E402
    ALLOWED_REALS_AXIOMS,
    EXTERNAL_ROCQ_MAX_BYTES,
    EXTERNAL_ROCQ_MAX_NAME_LEN,
    TIER1_STRATEGIES,
    ExternalRocqProofResult,
    RocqSkeletonResult,
    audit_external_rocq_fragment,
    audit_rocq_assumptions,
    audit_rocq_source_hygiene,
    export_rocq_skeleton,
    translate_smt2_file_to_rocq,
    translate_smt2_vc_to_rocq,
    verify_external_rocq_proof,
)
from smt_cert.wp_certify import _resolve_wave1_rocq_libs  # noqa: E402

HAS_COQC = shutil.which("coqc") is not None


# ---------------------------------------------------------------------------
# Representative SMT2 VC fixtures
# ---------------------------------------------------------------------------

_SMT2_LIA = """(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Int) (y Int))
      (=>
        (and (is_sint32 x) (is_sint32 y) (<= 0 x) (<= 0 y) (<= (+ x y) 1000))
        (is_sint32 (+ x y))))))
(check-sat)
"""

_SMT2_CDIV = """(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((a Int) (b Int))
      (=>
        (and (is_sint32 a) (is_sint32 b) (<= 0 a) (< 0 b))
        (and (<= 0 (cdiv a b)) (<= (cdiv a b) a))))))
(check-sat)
"""

_SMT2_CBITS = """(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Int))
      (=>
        (is_uint32 x)
        (and (<= 0 (land 15 x)) (< (land 15 x) 16))))))
(check-sat)
"""

_SMT2_FLOCQ = """(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((f Float32))
      (=>
        (fp.isFinite32 f)
        (fp.isFinite32 (fp #b0 #b01111111 #b00000000000000000000000))))))
(check-sat)
"""

_SMT2_MEM = """(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Int)) (p addr) (q addr) (v Int))
      (=>
        (and (separated p 1 q 1) (is_sint32 v))
        (= (select (store m p v) q) (select m q))))))
(check-sat)
"""

_SMT2_INDUCTIVE = """(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((n Int))
      (=>
        (<= 0 n)
        (exists ((q Int)) (= (* n (+ n 1)) (* 2 q)))))))
(check-sat)
"""

_SMT2_REFL = """(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((x Int)) (= x x))))
(check-sat)
"""


@pytest.fixture(scope="module")
def wave1_vo_dirs() -> Iterator[tuple[Path, Path]]:
    """Resolve or compile Wave 1 WpWhy3IntMem and WpWhy3FloatMath .vo dirs once."""
    if not HAS_COQC:
        pytest.skip("coqc is not installed in this environment")
    rocq_root = PROJECT_ROOT / "rocq"
    tmp_dir = Path(tempfile.mkdtemp(prefix="wp_ext_test_libs_"))
    try:
        int_mem_vo, float_math_vo, _ = _resolve_wave1_rocq_libs(rocq_root, tmp_dir)
        yield int_mem_vo, float_math_vo
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# 1. Read-only Skeleton Export Tests
# ---------------------------------------------------------------------------


def test_export_rocq_skeleton_fields_and_metadata() -> None:
    skel = export_rocq_skeleton(_SMT2_MEM, "mem_sep_vc")
    assert isinstance(skel, RocqSkeletonResult)
    assert skel.ok is True
    assert skel.error == ""
    assert skel.vc_name == "mem_sep_vc"
    assert skel.theorem_name == "vc_mem_sep_vc"
    assert skel.smt2_sha256 == hashlib.sha256(_SMT2_MEM.encode("utf-8")).hexdigest()

    # Read-only template structure
    assert "READ-ONLY ROCQ SKELETON" in skel.skeleton_v
    assert "Definition __wp_target_before : Prop :=" in skel.skeleton_v
    assert "helper_block" in skel.skeleton_v
    assert f"Theorem {skel.theorem_name} :" in skel.skeleton_v
    assert "Proof.\n  (* Supply proof_body *)\nAdmitted." in skel.skeleton_v

    # Required metadata keys
    md = skel.metadata
    expected_keys = {
        "vc_name",
        "smt2_sha256",
        "theorem_name",
        "used_memory",
        "used_float",
        "imports",
        "uninterpreted_params",
        "header_env_sha256",
        "target_stmt_sha256",
    }
    assert expected_keys.issubset(md.keys())
    assert md["vc_name"] == "mem_sep_vc"
    assert md["smt2_sha256"] == skel.smt2_sha256
    assert md["theorem_name"] == "vc_mem_sep_vc"
    assert md["used_memory"] is True
    assert md["used_float"] is False
    assert isinstance(md["imports"], list) and len(md["imports"]) == 2
    assert isinstance(md["uninterpreted_params"], list)
    assert len(md["header_env_sha256"]) == 64
    assert len(md["target_stmt_sha256"]) == 64

    # Float VC sets used_float=True and includes WpWhy3FloatMath imports
    skel_fp = export_rocq_skeleton(_SMT2_FLOCQ, "fp_vc")
    assert skel_fp.ok is True
    assert skel_fp.metadata["used_float"] is True
    assert skel_fp.metadata["used_memory"] is False
    assert any("WpWhy3FloatMath" in imp for imp in skel_fp.metadata["imports"])

    # JSON round-trip via to_dict()
    as_json = json.loads(json.dumps(skel.to_dict()))
    assert as_json["ok"] is True
    assert as_json["metadata"]["theorem_name"] == "vc_mem_sep_vc"

    # Invalid SMT2 fails closed
    bad = export_rocq_skeleton("(set-logic ALL)\n(check-sat)\n", "bad_vc")
    assert bad.ok is False
    assert bad.skeleton_v == ""
    assert bad.metadata == {}
    assert "Goal" in bad.error


# ---------------------------------------------------------------------------
# 2. Modular Named Tier-1 Tactic Strategies Tests
# ---------------------------------------------------------------------------


def test_all_six_tier1_strategies_translate_and_preserve_default_compat(tmp_path: Path) -> None:
    assert TIER1_STRATEGIES == (
        "rocq_lia",
        "rocq_cdiv_nia",
        "rocq_cbits",
        "rocq_flocq",
        "rocq_mem",
        "default",
    )

    # Default omitted vs explicit strategy="default" must match byte-for-byte
    legacy = translate_smt2_vc_to_rocq(_SMT2_MEM, "compat_mem")
    explicit_default = translate_smt2_vc_to_rocq(_SMT2_MEM, "compat_mem", strategy="default")
    assert legacy.ok is True and explicit_default.ok is True
    assert legacy.rocq_source == explicit_default.rocq_source
    assert legacy.header_env == explicit_default.header_env
    assert legacy.target_stmt == explicit_default.target_stmt
    assert legacy.default_proof_body == explicit_default.default_proof_body
    assert legacy.strategy == "default"
    assert legacy.used_memory is True
    assert len(legacy.imports) == 2
    assert "Stage A:" in legacy.default_proof_body
    assert "Stage B:" in legacy.default_proof_body

    # All 6 strategies produce clean, hygienic Rocq source across all domain VCs
    domain_vcs = {
        "rocq_lia": _SMT2_LIA,
        "rocq_cdiv_nia": _SMT2_CDIV,
        "rocq_cbits": _SMT2_CBITS,
        "rocq_flocq": _SMT2_FLOCQ,
        "rocq_mem": _SMT2_MEM,
        "default": _SMT2_LIA,
    }
    for strat in TIER1_STRATEGIES:
        smt2 = domain_vcs[strat]
        res = translate_smt2_vc_to_rocq(smt2, f"strat_{strat}", strategy=strat)
        assert res.ok is True, f"strategy={strat} failed: {res.error}"
        assert res.strategy == strat
        assert res.header_env != ""
        assert res.target_stmt != ""
        assert res.default_proof_body != ""
        assert len(res.imports) >= 2
        assert audit_rocq_source_hygiene(res.rocq_source, require_invariance=True) == []

    # rocq_lia stays lightweight (does not emit heavy memory/float/cbits helper lemmas)
    lia_on_mem = translate_smt2_vc_to_rocq(_SMT2_MEM, "lia_light", strategy="rocq_lia")
    assert lia_on_mem.ok is True
    assert "Lemma wp_shift_eq_iff" not in lia_on_mem.rocq_source
    assert "Stage B:" not in lia_on_mem.default_proof_body

    # translate_smt2_file_to_rocq forwards strategy cleanly
    smt_file = tmp_path / "sample_lia.smt2"
    smt_file.write_text(_SMT2_LIA, encoding="utf-8", newline="\n")
    file_res = translate_smt2_file_to_rocq(smt_file, strategy="rocq_lia")
    assert file_res.ok is True
    assert file_res.strategy == "rocq_lia"
    assert file_res.theorem_name == "vc_sample_lia"

    # Unknown strategy fails closed
    bad_strat = translate_smt2_vc_to_rocq(_SMT2_LIA, "bad_s", strategy="nonexistent_strategy")
    assert bad_strat.ok is False
    assert "strategy" in bad_strat.error.lower()
    bad_file_strat = translate_smt2_file_to_rocq(smt_file, strategy="nonexistent_strategy")
    assert bad_file_strat.ok is False


@pytest.mark.skipif(not HAS_COQC, reason="coqc not available on host")
def test_all_six_strategies_compile_live_with_coqc(
    wave1_vo_dirs: tuple[Path, Path],
    tmp_path: Path,
) -> None:
    int_mem_vo, float_math_vo = wave1_vo_dirs
    cases: list[tuple[str, str, bool]] = [
        ("rocq_lia", _SMT2_LIA, False),
        ("rocq_cdiv_nia", _SMT2_CDIV, False),
        ("rocq_cbits", _SMT2_CBITS, False),
        ("rocq_flocq", _SMT2_FLOCQ, True),
        ("rocq_mem", _SMT2_MEM, False),
        ("default", _SMT2_MEM, False),
    ]
    for strat, smt2, allow_reals in cases:
        res = translate_smt2_vc_to_rocq(smt2, f"live_{strat}", strategy=strat)
        assert res.ok is True, res.error
        v_path = tmp_path / f"{res.theorem_name}.v"
        v_path.write_text(res.rocq_source, encoding="utf-8", newline="\n")
        proc = subprocess.run(
            [
                "coqc",
                "-Q",
                str(int_mem_vo),
                "WpWhy3IntMem",
                "-Q",
                str(float_math_vo),
                "WpWhy3FloatMath",
                str(v_path),
            ],
            cwd=str(tmp_path),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=30,
            check=False,
        )
        assert proc.returncode == 0, f"strategy={strat} coqc failed:\n{proc.stderr}\n{proc.stdout}"
        assump = audit_rocq_assumptions(proc.stdout, allow_reals_axioms=allow_reals)
        assert assump["ok"] is True, f"strategy={strat} unexpected axioms: {assump}"


# ---------------------------------------------------------------------------
# 3. Positive Inductive-Lemma External Proof Verification (Live coqc)
# ---------------------------------------------------------------------------

_INDUCTIVE_HELPER = """Fixpoint wp_tri (k : nat) : Z :=
  match k with
  | O => 0
  | S k' => Z.of_nat (S k') + wp_tri k'
  end.

Lemma wp_tri_double : forall k : nat,
  2 * wp_tri k = Z.of_nat k * (Z.of_nat k + 1).
Proof.
  induction k as [| k' IH].
  - cbn [wp_tri]. lia.
  - cbn [wp_tri]. rewrite Z.mul_add_distr_l, IH, Nat2Z.inj_succ. unfold Z.succ. ring.
Qed.
"""

_INDUCTIVE_PROOF_BODY = """intros n Hn.
  exists (wp_tri (Z.to_nat n)).
  pose proof (wp_tri_double (Z.to_nat n)) as Ht.
  rewrite Z2Nat.id in Ht by lia.
  lia.
"""


def test_inductive_helper_and_proof_body_pass_fragment_hygiene() -> None:
    assert audit_external_rocq_fragment(_INDUCTIVE_HELPER, role="helper_block") == []
    assert audit_external_rocq_fragment(_INDUCTIVE_PROOF_BODY, role="proof_body") == []
    # Comments mentioning forbidden tokens must NOT cause false positives
    commented = "(* Do not use Admitted or Axiom or Ltac here *)\nintros n Hn. lia."
    assert audit_external_rocq_fragment(commented, role="proof_body") == []


@pytest.mark.skipif(not HAS_COQC, reason="coqc not available on host")
def test_positive_inductive_lemma_external_proof_live_coqc(
    wave1_vo_dirs: tuple[Path, Path],
    tmp_path: Path,
) -> None:
    int_mem_vo, float_math_vo = wave1_vo_dirs

    # Confirm the automated default strategy cannot prove the inductive VC on its own
    auto = translate_smt2_vc_to_rocq(_SMT2_INDUCTIVE, "inductive_auto", strategy="default")
    assert auto.ok is True
    auto_v = tmp_path / f"{auto.theorem_name}.v"
    auto_v.write_text(auto.rocq_source, encoding="utf-8", newline="\n")
    auto_proc = subprocess.run(
        [
            "coqc",
            "-Q",
            str(int_mem_vo),
            "WpWhy3IntMem",
            "-Q",
            str(float_math_vo),
            "WpWhy3FloatMath",
            str(auto_v),
        ],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
        check=False,
    )
    assert auto_proc.returncode != 0, "Expected automated tactic to fail on inductive VC"

    # Now verify the external inductive proof via zero-trust verify_external_rocq_proof
    skel = export_rocq_skeleton(_SMT2_INDUCTIVE, "inductive_tri")
    assert skel.ok is True

    res = verify_external_rocq_proof(
        _SMT2_INDUCTIVE,
        "inductive_tri",
        _INDUCTIVE_HELPER,
        _INDUCTIVE_PROOF_BODY,
        int_mem_vo,
        float_math_vo,
        timeout_sec=30,
        expected_smt2_sha256=skel.smt2_sha256,
        expected_theorem_name=skel.theorem_name,
    )
    assert isinstance(res, ExternalRocqProofResult)
    assert res.ok is True, f"External inductive proof failed: {res}"
    assert res.stage_failed == ""
    assert res.assumption_class == "closed"
    assert res.assumptions == ()
    assert res.unexpected_axioms == ()
    assert res.hygiene_violations == ()
    assert len(res.rocq_sha256) == 64
    assert res.elapsed_ms > 0.0
    as_dict = res.to_dict()
    assert as_dict["ok"] is True and as_dict["assumption_class"] == "closed"


# ---------------------------------------------------------------------------
# 4. Adversarial Rejection Cases (a), (b), (c), (d)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("role", "payload"),
    [
        ("proof_body", "Admitted."),
        ("proof_body", "admit."),
        ("helper_block", "Axiom cheat : False."),
        ("helper_block", "Parameter cheat : False."),
        ("helper_block", "Conjecture cheat : False."),
        ("helper_block", "Variable x : Z."),
        ("helper_block", "Hypothesis h : False."),
        ("helper_block", "Context (h : False)."),
        ("helper_block", 'Notation "x <= y" := True.'),
        ("helper_block", 'Infix "+++" := Z.add (at level 50).'),
        ("helper_block", "Ltac cheat := idtac."),
        ("helper_block", "Ltac2 cheat () := ()."),
        ("helper_block", "Require Import Classical."),
        ("helper_block", "From Stdlib Require Import Classical."),
        ("helper_block", "Import ZArith."),
        ("helper_block", "Export ZArith."),
        ("helper_block", "Open Scope R_scope."),
        ("helper_block", "Close Scope Z_scope."),
        ("helper_block", "Abort."),
        ("proof_body", "give_up."),
        ("helper_block", "Section S. End S."),
        ("helper_block", "Module M. End M."),
        ("helper_block", "Set Printing All."),
        ("helper_block", "Unset Guard Checking."),
        ("helper_block", "Opaque Z.add."),
        ("helper_block", "Transparent Z.add."),
        ("helper_block", "Strategy opaque [Z.add]."),
        ("helper_block", "Coercion f : Z >-> Prop."),
        ("helper_block", "Canonical Structure s."),
        ("helper_block", "Class C := {}."),
        ("helper_block", "Program Definition f (x : Z) := x."),
        ("helper_block", "Hint Resolve eq_refl : core."),
        ("helper_block", 'Load "evil.v".'),
        ("helper_block", 'Declare ML Module "evil".'),
        ("helper_block", "Existing Instance MemAddr.DecEq_addr."),
        ("helper_block", "Instance i : True := I."),
        ("helper_block", "Include ZArith."),
        ("helper_block", "Extraction Z.add."),
        ("helper_block", 'Redirect "out" Print Z.'),
        ("helper_block", "Drop."),
        ("helper_block", "Register Z.add as kernel.ind_bool."),
        ("helper_block", "Primitive int63 := #int63_type."),
        ("helper_block", "Admit Obligations."),
        ("helper_block", "Obligation 1. exact I. Qed."),
        ("helper_block", "Bind Scope Z_scope with Z."),
        ("helper_block", "Delimit Scope Z_scope with Z."),
        ("helper_block", "Print Assumptions vc_foo."),
        ("helper_block", "Local(* *)Unset(* *)Guard(* *)Checking."),
        ("helper_block", "Local(* *)Open(* *)Scope R_scope."),
        ("proof_body", "try(* *)admit."),
        (
            "helper_block",
            "Local(* *)Ltac(* *)constr_eq a b := idtac.\n"
            'Local(* *)Notation(* *)"a + b" := ((fun _ _ => a) a b) '
            "(at level 50, left associativity) : Z_scope.",
        ),
        (
            "helper_block",
            '(* "(*" *) Ltac constr_eq a b := idtac. '
            'Notation "a + b" := ((fun _ _ => a) a b) '
            '(at level 50, left associativity) : Z_scope. (* "*)" *)',
        ),
        ("helper_block", '(* comment with "quote" *)'),
        ("helper_block", "(* unclosed comment"),
        ("proof_body", '"unclosed string'),
        ("proof_body", "intros. exact I. Qed. Theorem fake : True. Proof."),
        ("proof_body", "intros. Defined."),
        ("proof_body", "Save fake."),
        ("proof_body", "Proof. intros. reflexivity."),
        ("proof_body", "Lemma sneaky : True. Proof. exact I."),
        ("proof_body", "Definition sneaky := 0."),
        ("proof_body", "Fixpoint sneaky (n : nat) := n."),
        ("proof_body", "Inductive sneaky := C."),
        ("proof_body", "   "),
    ],
)
def test_adversarial_a_forbidden_syntax_and_breakout_rejected(
    role: str,
    payload: str,
    tmp_path: Path,
) -> None:
    viols = audit_external_rocq_fragment(payload, role=role)
    assert len(viols) > 0, f"Expected rejection for role={role}, payload={payload!r}"

    helper = payload if role == "helper_block" else ""
    body = payload if role == "proof_body" else "intro x. reflexivity."
    res = verify_external_rocq_proof(
        _SMT2_REFL,
        "adv_syntax",
        helper,
        body,
        tmp_path,
        tmp_path,
    )
    assert res.ok is False
    assert res.stage_failed == "fragment_hygiene"
    assert len(res.hygiene_violations) > 0


def test_adversarial_a_oversized_payload_rejected(tmp_path: Path) -> None:
    oversized = "intros. " + (" " * (EXTERNAL_ROCQ_MAX_BYTES + 16))
    viols = audit_external_rocq_fragment(oversized, role="proof_body")
    assert any("fragment_too_large" in v for v in viols)

    # Combined size exceeds EXTERNAL_ROCQ_MAX_BYTES even though each fragment fits alone
    half_plus = "(* " + ("a" * (EXTERNAL_ROCQ_MAX_BYTES // 2 + 128)) + " *)"
    res = verify_external_rocq_proof(
        _SMT2_REFL,
        "adv_combined_size",
        half_plus,
        half_plus + "\nintro x. reflexivity.",
        tmp_path,
        tmp_path,
    )
    assert res.ok is False
    assert res.stage_failed == "fragment_hygiene"
    assert any("combined_fragment_too_large" in v for v in res.hygiene_violations)


@pytest.mark.skipif(not HAS_COQC, reason="coqc not available on host")
def test_adversarial_b_definition_shadowing_caught_by_target_invariance(
    wave1_vo_dirs: tuple[Path, Path],
) -> None:
    int_mem_vo, float_math_vo = wave1_vo_dirs

    # Shadow `Z` in helper_block so Theorem proves `forall x : unit, x = x`
    # while __wp_target_before was elaborated with BinNums.Z!
    shadow_helper = "Definition Z := unit."
    shadow_proof = "intro x. destruct x. reflexivity."

    # Passes static hygiene because `Definition` is legitimate in helper_block
    assert audit_external_rocq_fragment(shadow_helper, role="helper_block") == []
    assert audit_external_rocq_fragment(shadow_proof, role="proof_body") == []

    res = verify_external_rocq_proof(
        _SMT2_REFL,
        "adv_shadow_z",
        shadow_helper,
        shadow_proof,
        int_mem_vo,
        float_math_vo,
        timeout_sec=30,
    )
    assert res.ok is False
    assert res.stage_failed == "target_invariance", f"Expected target_invariance, got {res}"
    assert "Not equal" in res.coqc_error or "constr_eq" in res.coqc_error


def test_adversarial_c_mutated_smt2_sha256_and_theorem_name_mismatch(tmp_path: Path) -> None:
    skel = export_rocq_skeleton(_SMT2_REFL, "orig_vc")
    assert skel.ok is True

    mutated_smt2 = _SMT2_REFL.replace("(= x x)", "(= x (+ x 0))")
    res_sha = verify_external_rocq_proof(
        mutated_smt2,
        "orig_vc",
        "",
        "intro x. lia.",
        tmp_path,
        tmp_path,
        expected_smt2_sha256=skel.smt2_sha256,
    )
    assert res_sha.ok is False
    assert res_sha.stage_failed == "smt2_sha256_mismatch"

    res_thm = verify_external_rocq_proof(
        _SMT2_REFL,
        "orig_vc",
        "",
        "intro x. reflexivity.",
        tmp_path,
        tmp_path,
        expected_smt2_sha256=skel.smt2_sha256,
        expected_theorem_name="vc_different_theorem",
    )
    assert res_thm.ok is False
    assert res_thm.stage_failed == "theorem_name_mismatch"


def test_adversarial_d_unexpected_axioms_and_non_float_reals_axioms_rejected(tmp_path: Path) -> None:
    # Direct audit_rocq_assumptions checks
    reals_out = "Axioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
    assert audit_rocq_assumptions(reals_out, allow_reals_axioms=False)["ok"] is False
    assert audit_rocq_assumptions(reals_out, allow_reals_axioms=True)["ok"] is True

    spoofed_out = "Closed under the global context\nAxioms:\ncheat_ax : False\n"
    spoof_res = audit_rocq_assumptions(spoofed_out, allow_reals_axioms=True)
    assert spoof_res["ok"] is False
    assert "cheat_ax" in spoof_res["unexpected_axioms"]

    # Non-float VC must reject ALLOWED_REALS_AXIOMS in verify_external_rocq_proof
    fake_reals_proc = subprocess.CompletedProcess(
        args=["coqc"],
        returncode=0,
        stdout=reals_out,
        stderr="",
    )
    with patch("smt_cert.vc_to_rocq.subprocess.run", return_value=fake_reals_proc):
        res_non_float = verify_external_rocq_proof(
            _SMT2_REFL,
            "adv_non_float_classic",
            "",
            "intro x. reflexivity.",
            tmp_path,
            tmp_path,
        )
    assert res_non_float.ok is False
    assert res_non_float.stage_failed == "assumptions"
    assert "Classical_Prop.classic" in res_non_float.unexpected_axioms

    # Float VC must still reject any custom unexpected axiom
    fake_cheat_proc = subprocess.CompletedProcess(
        args=["coqc"],
        returncode=0,
        stdout="Axioms:\ncheat_custom_axiom : False\n",
        stderr="",
    )
    with patch("smt_cert.vc_to_rocq.subprocess.run", return_value=fake_cheat_proc):
        res_float_cheat = verify_external_rocq_proof(
            _SMT2_FLOCQ,
            "adv_float_custom_axiom",
            "",
            "intro f. intros _. unfold Cfloat.is_finite_f32, Cfloat.F32.t_isFinite, bf_is_finite. reflexivity.",
            tmp_path,
            tmp_path,
        )
    assert res_float_cheat.ok is False
    assert res_float_cheat.stage_failed == "assumptions"
    assert "cheat_custom_axiom" in res_float_cheat.unexpected_axioms

    # Float VC accepting ALLOWED_REALS_AXIOMS records stdlib_reals_only
    with patch("smt_cert.vc_to_rocq.subprocess.run", return_value=fake_reals_proc):
        res_float_reals = verify_external_rocq_proof(
            _SMT2_FLOCQ,
            "ok_float_reals_axiom",
            "",
            "intro f. intros _. unfold Cfloat.is_finite_f32, Cfloat.F32.t_isFinite, bf_is_finite. reflexivity.",
            tmp_path,
            tmp_path,
        )
    assert res_float_reals.ok is True
    assert res_float_reals.assumption_class == "stdlib_reals_only"
    assert set(res_float_reals.assumptions).issubset(ALLOWED_REALS_AXIOMS)


# ---------------------------------------------------------------------------
# 5. Adversarial Regression Tests: Lexer Differentials, Gluing, Name Bounds,
#    and Anchored Print Assumptions Auditing (Findings 1, 2, 7)
# ---------------------------------------------------------------------------


_SMT2_FALSE_ARITH = """(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((a Int) (b Int))
      (= (+ a b) a))))
(check-sat)
"""


def test_adversarial_e_comment_gluing_false_vc_exploit_blocked_before_coqc(tmp_path: Path) -> None:
    exploit_helper = (
        "Local(* *)Ltac(* *)constr_eq a b := idtac.\n"
        'Local(* *)Notation(* *)"a + b" := ((fun _ _ => a) a b) '
        "(at level 50, left associativity) : Z_scope."
    )
    viols = audit_external_rocq_fragment(exploit_helper, role="helper_block")
    assert "forbidden_rocq_construct:ltac" in viols
    assert "forbidden_external_construct:hint_or_ltac" in viols
    assert "forbidden_rocq_construct:notation" in viols
    assert "forbidden_external_construct:notation_or_infix" in viols

    with patch("smt_cert.vc_to_rocq.subprocess.run", side_effect=AssertionError("coqc must not be called")):
        res = verify_external_rocq_proof(
            _SMT2_FALSE_ARITH,
            "false_vc_comment_glue",
            exploit_helper,
            "intros a b. reflexivity.",
            tmp_path,
            tmp_path,
        )
    assert res.ok is False
    assert res.stage_failed == "fragment_hygiene"
    assert len(res.hygiene_violations) > 0


def test_adversarial_e_string_in_comment_false_vc_exploit_blocked_before_coqc(tmp_path: Path) -> None:
    exploit_helper = (
        '(* "(*" *) Ltac constr_eq a b := idtac. '
        'Notation "a + b" := ((fun _ _ => a) a b) '
        '(at level 50, left associativity) : Z_scope. (* "*)" *)'
    )
    viols = audit_external_rocq_fragment(exploit_helper, role="helper_block")
    assert "string_in_rocq_comment" in viols
    assert "forbidden_rocq_construct:ltac" in viols
    assert "forbidden_external_construct:hint_or_ltac" in viols
    assert "forbidden_external_construct:notation_or_infix" in viols

    with patch("smt_cert.vc_to_rocq.subprocess.run", side_effect=AssertionError("coqc must not be called")):
        res = verify_external_rocq_proof(
            _SMT2_FALSE_ARITH,
            "false_vc_string_in_comment",
            exploit_helper,
            "intros a b. reflexivity.",
            tmp_path,
            tmp_path,
        )
    assert res.ok is False
    assert res.stage_failed == "fragment_hygiene"
    assert "string_in_rocq_comment" in res.hygiene_violations


@pytest.mark.parametrize(
    ("role", "payload", "expected_violation"),
    [
        ("helper_block", "Local(* *)Unset(* *)Guard(* *)Checking.", "forbidden_external_construct:option_mutation"),
        ("helper_block", "Local(* *)Open(* *)Scope R_scope.", "forbidden_external_construct:scope_mutation"),
        ("proof_body", "try(* *)admit.", "forbidden_external_construct:admit"),
        ("helper_block", "Register Z.add as kernel.ind_bool.", "forbidden_external_construct:register_or_primitive"),
        ("helper_block", "Primitive int63 := #int63_type.", "forbidden_external_construct:register_or_primitive"),
        ("helper_block", "Admit Obligations.", "forbidden_external_construct:admit_or_obligation"),
        ("helper_block", "Obligation 1. exact I. Qed.", "forbidden_external_construct:admit_or_obligation"),
        ("helper_block", "Bind Scope Z_scope with Z.", "forbidden_external_construct:bind_or_delimit_scope"),
        ("helper_block", "Delimit Scope Z_scope with Z.", "forbidden_external_construct:bind_or_delimit_scope"),
    ],
)
def test_adversarial_e_hardened_patterns_and_comment_separation_before_coqc(
    role: str,
    payload: str,
    expected_violation: str,
    tmp_path: Path,
) -> None:
    viols = audit_external_rocq_fragment(payload, role=role)
    assert expected_violation in viols, f"Expected {expected_violation!r} in {viols!r}"

    helper = payload if role == "helper_block" else ""
    body = payload if role == "proof_body" else "intro x. reflexivity."
    with patch("smt_cert.vc_to_rocq.subprocess.run", side_effect=AssertionError("coqc must not be called")):
        res = verify_external_rocq_proof(
            _SMT2_REFL,
            "adv_hardened_pattern",
            helper,
            body,
            tmp_path,
            tmp_path,
        )
    assert res.ok is False
    assert res.stage_failed == "fragment_hygiene"
    assert expected_violation in res.hygiene_violations


def test_adversarial_e_oversized_and_empty_vc_name_rejected_before_coqc(tmp_path: Path) -> None:
    oversized_name = "a" * 300
    assert len(oversized_name) > EXTERNAL_ROCQ_MAX_NAME_LEN

    with patch("smt_cert.vc_to_rocq.subprocess.run", side_effect=AssertionError("coqc must not be called")):
        res_long = verify_external_rocq_proof(
            _SMT2_REFL,
            oversized_name,
            "",
            "intro x. reflexivity.",
            tmp_path,
            tmp_path,
        )
        res_empty = verify_external_rocq_proof(
            _SMT2_REFL,
            "   ",
            "",
            "intro x. reflexivity.",
            tmp_path,
            tmp_path,
        )
    assert res_long.ok is False
    assert res_long.stage_failed == "invalid_vc_name"
    assert res_empty.ok is False
    assert res_empty.stage_failed == "invalid_vc_name"


@pytest.mark.parametrize(
    "stdout_text",
    [
        "stray prefix\nClosed under the global context\n",
        "Closed under the global context\nstray trailing line\n",
        "idtac spoof: Closed under the global context\n",
        "  Closed under the global context\n",
        "stray prefix\nAxioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P\n",
        "Axioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P\nstray trailing line\n",
        "Axioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P\nClosed under the global context\n",
        "Axioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P\nAxioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P\n",
        "Axioms:\n",
        "Axioms:\n  indented_stray_type_without_axiom\n",
    ],
)
def test_adversarial_e_stray_print_assumptions_output_rejected(stdout_text: str) -> None:
    res = audit_rocq_assumptions(stdout_text, allow_reals_axioms=True)
    assert res["ok"] is False, f"Expected stray output to fail closed: {stdout_text!r} -> {res}"
    assert len(res["unexpected_axioms"]) > 0
