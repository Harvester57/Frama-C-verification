"""Unit and adversarial tests for Track V (`vc_to_rocq` Tier-1 Rocq Coverage Lift).

Covers:
- V1: Capture-avoiding outer `let` unwrapping, `ite` case-split folding (`L_cmp`),
  `forall` binder permutation, parameter-sort guards, and RHS-only dependency extraction.
- V2: Class 3a constructive `Fixpoint` (`L_strnlen` + bounded countdowns, 0 axioms) and
  Class 3b verified-consistent shift-scan (`L_strlen`, `L_skip_spaces`, `L_strncmp`,
  `L_strspn`, Locked Decision V-Rec-A) with separate `Print Assumptions` auditing.
- V3: Disjoint ground-table `Q_*` synthesizer (`L_tolower`, `L_hex_to_bin`) with proved
  `Q_*` lemmas and uninterpreted default oracle for partial tables.
- V4: `rocq_mem` / `default` tactic lift (`MemAddr.shift_shift`, `separated_shift_neq`,
  `valid_{rw,rd}_shift_subrange`, `wp_addr_le_shift_neq`, strict witness separation).
- Adversarial negative tests (all fail closed): inconsistent recursion, contradictory
  `Q_*` tables/aliases, overlapping default guard, `let`-shadowing trap, forged guard,
  arbitrary `Q_false: (assert false)`, stray `ShiftScanConsistency` import, and
  classical axiom leak onto the main VC theorem.
"""

from __future__ import annotations

import sys
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from smt_cert.vc_features import detect_static_tier1_blocker  # noqa: E402
from smt_cert.vc_to_rocq import (  # noqa: E402
    ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS,
    audit_rocq_assumptions,
    audit_rocq_source_hygiene,
    translate_smt2_vc_to_rocq,
)

# ---------------------------------------------------------------------------
# V1: Class-2+ Unwrapper (let, ite, binder permutation, parameter-sort guards)
# ---------------------------------------------------------------------------


def test_v1_let_wrapped_kstrtobool_and_valid_strn() -> None:
    smt2 = """
(set-logic ALL)
(declare-fun P_kstrtobool_fmt_false ((Array addr Int) addr) Bool)
;; "P_kstrtobool_fmt_false'def"
(assert (forall ((Mchar (Array addr Int)) (s addr))
  (let ((x (select Mchar (shift s 0))))
    (let ((x1 (select Mchar (shift s 1))))
      (= (P_kstrtobool_fmt_false Mchar s)
         (or (= x 48) (or (= x 78) (or (= x 110)
             (and (or (= x 79) (= x 111)) (or (= x1 70) (= x1 102)))))))))))
(declare-fun P_valid_strn ((Array Int Int) (Array addr Int) addr Int) Bool)
;; "P_valid_strn'def"
(assert (forall ((Malloc (Array Int Int)) (Mchar (Array addr Int)) (s addr) (cnt Int))
  (let ((a (shift s 0)))
    (= (P_valid_strn Malloc Mchar s cnt)
       (or (valid_rw Malloc a (+ 1 cnt))
           (exists ((i Int))
             (and (= (select Mchar (shift s i)) 0)
                  (and (< i cnt) (and (is_uint64 i) (valid_rw Malloc a (+ 1 i)))))))))))
;; Goal "wp"
(assert
  (not
    (forall ((Malloc (Array Int Int)) (Mchar (Array addr Int)) (s addr) (cnt Int))
      (=> (and (= (select Mchar (shift s 0)) 48) (valid_rw Malloc (shift s 0) (+ 1 cnt)))
          (and (P_kstrtobool_fmt_false Mchar s) (P_valid_strn Malloc Mchar s cnt))))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "v1_kstrtobool_valid_strn")
    assert res.ok is True, res.error
    assert "P_kstrtobool_fmt_false" in res.user_definitions_inlined
    assert "P_valid_strn" in res.user_definitions_inlined
    assert res.user_recursive_defs_assumed == ()
    assert res.consistency_witness_lemmas == ()
    assert "ShiftScanConsistency" not in res.rocq_source
    assert "Definition wp_P_kstrtobool_fmt_false " in res.rocq_source
    assert "Definition wp_P_valid_strn " in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


def test_v1_ite_wrapped_l_cmp_and_binder_permutation() -> None:
    smt2 = """
(set-logic ALL)
(declare-fun L_cmp (Int Int) Int)
;; "L_cmp'def"
(assert (forall ((a Int) (b Int))
  (ite (= b a) (= (L_cmp a b) 0)
       (ite (< a b) (= (L_cmp a b) (- 1)) (= (L_cmp a b) 1)))))
(declare-fun L_perm_sub (Int addr) Int)
;; "L_perm_sub'def"
(assert (forall ((p addr) (n Int))
  (= (L_perm_sub n p) (+ n (offset p)))))
;; Goal "wp"
(assert
  (not
    (forall ((a Int) (p addr))
      (=> (is_uint64 a)
          (and (= (L_cmp a a) 0)
               (= (L_perm_sub a p) (+ a (offset p))))))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "v1_ite_perm")
    assert res.ok is True, res.error
    assert "L_cmp" in res.user_definitions_inlined
    assert "L_perm_sub" in res.user_definitions_inlined
    assert res.user_recursive_defs_assumed == ()
    # Reordered parameters match declare-fun `(Int addr)` order: `(n : Z) (p : MemAddr.addr)`
    assert "Definition wp_L_perm_sub (n : Z) (p : MemAddr.addr) : Z :=" in res.rocq_source
    assert "Definition wp_L_cmp (a : Z) (b : Z) : Z :=" in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


# ---------------------------------------------------------------------------
# V2: Class 3a Constructive Fixpoint & Class 3b ShiftScanConsistency (V-Rec-A)
# ---------------------------------------------------------------------------


def test_v2_class3a_l_strnlen_and_bounded_countdown_fixpoint() -> None:
    smt2 = """
(set-logic ALL)
(declare-fun L_strnlen ((Array addr Int) addr Int) Int)
;; "L_strnlen_def"
(assert (forall ((Mchar (Array addr Int)) (s addr) (cnt Int))
  (= (L_strnlen Mchar s cnt)
     (ite (or (= cnt 0) (= (select Mchar (shift s 0)) 0))
          0
          (to_uint64 (+ 1 (L_strnlen Mchar (shift s 1) (to_uint64 (+ (- 1) cnt)))))))))
(declare-fun L_countdown (Int) Int)
;; "L_countdown_def"
(assert (forall ((n Int))
  (= (L_countdown n)
     (ite (<= n 0) 0 (+ 1 (L_countdown (- n 1)))))))
;; Goal "wp"
(assert
  (not
    (forall ((Mchar (Array addr Int)) (s addr))
      (and (= (L_strnlen Mchar s 0) 0)
           (= (L_countdown 0) 0)))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "v2_class3a_fixpoints")
    assert res.ok is True, res.error
    assert set(res.user_fixpoint_defs) == {"L_strnlen", "L_countdown"}
    assert res.user_recursive_defs_assumed == ()
    assert res.consistency_witness_lemmas == ()
    assert "ShiftScanConsistency" not in res.rocq_source
    assert "Fixpoint wp_L_strnlen_aux " in res.rocq_source
    assert "Lemma wp_L_strnlen_unfold " in res.rocq_source
    assert "Fixpoint wp_L_countdown_aux " in res.rocq_source
    assert "Lemma wp_L_countdown_unfold " in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


def test_v2_class3b_shift_scan_strlen_skip_spaces_strncmp_strspn() -> None:
    smt2 = """
(set-logic ALL)
(declare-fun L_cmp (Int Int) Int)
;; "L_cmp'def"
(assert (forall ((a Int) (b Int))
  (ite (= b a) (= (L_cmp a b) 0) (ite (< a b) (= (L_cmp a b) (- 1)) (= (L_cmp a b) 1)))))
(declare-fun P_isspace (Int) Bool)
;; "P_isspace'def"
(assert (forall ((c Int)) (= (P_isspace c) (or (= c 32) (= c 9)))))
(declare-fun L_strlen ((Array addr Int) addr) Int)
;; "L_strlen_def"
(assert (forall ((Mchar (Array addr Int)) (s addr))
  (= (L_strlen Mchar s)
     (ite (= (select Mchar (shift s 0)) 0)
          0
          (to_uint64 (+ 1 (L_strlen Mchar (shift s 1))))))))
(declare-fun L_skip_spaces ((Array addr Int) addr) addr)
;; "L_skip_spaces_def"
(assert (forall ((Mchar (Array addr Int)) (str addr))
  (= (L_skip_spaces Mchar str)
     (ite (P_isspace (select Mchar str))
          (L_skip_spaces Mchar (shift str 1))
          str))))
(declare-fun L_strncmp ((Array addr Int) addr addr Int) Int)
;; "L_strncmp_def"
(assert (forall ((Mchar (Array addr Int)) (cs addr) (ct addr) (n Int))
  (= (L_strncmp Mchar cs ct n)
     (let ((x (select Mchar (shift ct 0))))
       (let ((x1 (select Mchar (shift cs 0))))
         (ite (= n (- 1))
              0
              (ite (= x x1)
                   (L_strncmp Mchar (shift cs 1) (shift ct 1) (+ (- 1) n))
                   (L_cmp (to_uint8 x1) (to_uint8 x)))))))))
(declare-fun P_in_array ((Array addr Int) addr Int) Bool)
;; "P_in_array'def"
(assert (forall ((Mchar (Array addr Int)) (s addr) (c Int))
  (= (P_in_array Mchar s c)
     (exists ((i Int)) (and (= (select Mchar (shift s i)) c) (and (<= 0 i) (< i (L_strlen Mchar s))))))))
(declare-fun L_strspn ((Array addr Int) addr addr) Int)
;; "L_strspn_def"
(assert (forall ((Mchar (Array addr Int)) (s addr) (accept addr))
  (= (L_strspn Mchar s accept)
     (let ((x (select Mchar s)))
       (ite (or (= x 0) (not (P_in_array Mchar accept x)))
            0
            (+ 1 (L_strspn Mchar (shift s 1) accept)))))))
;; Goal "wp"
(assert
  (not
    (forall ((Mchar (Array addr Int)) (s addr) (t addr))
      (=> (and (= (select Mchar (shift s 0)) 0)
               (not (P_isspace (select Mchar s))))
          (and (= (L_strlen Mchar s) 0)
               (= (L_skip_spaces Mchar s) s)
               (= (L_strncmp Mchar s t (- 1)) 0)
               (= (L_strspn Mchar s t) (L_strspn Mchar s t)))))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "v2_class3b_all")
    assert res.ok is True, res.error
    assert set(res.user_recursive_defs_assumed) == {"L_strlen", "L_skip_spaces", "L_strncmp", "L_strspn"}
    assert len(res.consistency_witness_lemmas) == 4
    assert "From WpWhy3IntMem Require Import ShiftScanConsistency." in res.imports
    for w in res.consistency_witness_lemmas:
        assert f"Lemma {w} :" in res.rocq_source
        assert f"Print Assumptions {w}." in res.rocq_source
    assert "ShiftScanConsistency.step_scan_bool_consistent" in res.rocq_source
    assert "ShiftScanConsistency.step_scan_consistent" in res.rocq_source
    # Verify left-associated intro patterns for 3-param (L_strspn) and 4-param (L_strncmp) product types
    assert "intros [[Mchar s] accept]." in res.rocq_source
    assert "intros [[[Mchar cs] ct] n]." in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


def test_v2_audit_rocq_assumptions_separates_main_from_consistency_witness() -> None:
    # Main VC theorem Closed + 1 classical consistency witness -> accepted as classical_consistency_witness
    good_out = (
        "Closed under the global context\n"
        "Axioms:\n"
        "ClassicalEpsilon.constructive_indefinite_description :\n"
        "  forall (A : Type) (P : A -> Prop), (exists x : A, P x) -> {x : A | P x}\n"
        "Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
    )
    ok_res = audit_rocq_assumptions(good_out, allow_reals_axioms=False, consistency_witness_count=1)
    assert ok_res["ok"] is True
    assert ok_res["main_closed"] is True
    assert ok_res["closed"] is False
    assert ok_res["assumption_class"] == "classical_consistency_witness"
    assert ok_res["consistency_witness_count"] == 1
    assert ok_res["main_axioms_used"] == []
    assert set(ok_res["consistency_witness_axioms_used"]) == ALLOWED_CLASSICAL_CONSISTENCY_AXIOMS
    assert ok_res["unexpected_axioms"] == []

    # Same stdout when consistency_witness_count=0 MUST fail closed (extra block!)
    bad_zero = audit_rocq_assumptions(good_out, allow_reals_axioms=False, consistency_witness_count=0)
    assert bad_zero["ok"] is False

    # Main VC theorem leaking ClassicalEpsilon MUST fail closed even with consistency_witness_count=1!
    leaked_main = (
        "Axioms:\n"
        "ClassicalEpsilon.constructive_indefinite_description : forall (A : Type) (P : A -> Prop), (exists x : A, P x) -> {x : A | P x}\n"
        "Closed under the global context\n"
    )
    bad_main = audit_rocq_assumptions(leaked_main, allow_reals_axioms=False, consistency_witness_count=1)
    assert bad_main["ok"] is False
    assert "ClassicalEpsilon.constructive_indefinite_description" in bad_main["unexpected_axioms"]

    # Custom cheat axiom inside witness block MUST fail closed!
    cheat_witness = "Closed under the global context\nAxioms:\ncheat_axiom : False\n"
    bad_wit = audit_rocq_assumptions(cheat_witness, allow_reals_axioms=False, consistency_witness_count=1)
    assert bad_wit["ok"] is False
    assert "cheat_axiom" in bad_wit["unexpected_axioms"]


# ---------------------------------------------------------------------------
# V3: Disjoint Ground-Table Q_* Synthesizer (L_tolower, L_hex_to_bin)
# ---------------------------------------------------------------------------


def test_v3_ground_table_tolower_and_hex_to_bin() -> None:
    tolower_cases = "\n".join(
        f';; "Q_{chr(97 + i)}"\n(assert (= (L_tolower {65 + i}) {97 + i}))' for i in range(26)
    )
    smt2 = f"""
(set-logic ALL)
(declare-fun P_isupper (Int) Bool)
;; "P_isupper'def"
(assert (forall ((c Int)) (= (P_isupper c) (and (<= 65 c) (<= c 90)))))
(declare-fun L_tolower (Int) Int)
(declare-fun L_toupper (Int) Int)
{tolower_cases}
;; "Q_pl"
(assert (forall ((c Int)) (=> (not (P_isupper c)) (= (L_tolower c) c))))
;; "Q_tu"
(assert (forall ((c Int)) (=> (not (P_isupper c)) (= (L_tolower (L_toupper c)) c))))
(declare-fun L_hex_to_bin (Int) Int)
;; "Q_A0"
(assert (= (L_hex_to_bin 48) 0))
;; "Q_AA"
(assert (and (= (L_hex_to_bin 65) 10) (= (L_hex_to_bin 97) (L_hex_to_bin 65))))
;; Goal "wp"
(assert
  (not
    (forall ((c Int))
      (=> (= c 88)
          (and (= (L_tolower c) 120)
               (= (L_hex_to_bin 48) 0)
               (= (L_hex_to_bin 97) 10))))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "v3_tolower_hex2bin")
    assert res.ok is True, res.error
    assert set(res.user_ground_table_defs) == {"L_tolower", "L_hex_to_bin"}
    assert res.user_recursive_defs_assumed == ()
    assert res.consistency_witness_lemmas == ()
    # L_tolower is totally covered (65..90 + not P_isupper) -> no default oracle needed!
    assert "wp_L_tolower_default" not in res.rocq_source
    assert "Lemma wp_L_tolower_Q_pl :" in res.rocq_source
    assert "Lemma wp_L_tolower_Q_a :" in res.rocq_source
    # L_hex_to_bin has no default guard -> MUST use uninterpreted default oracle!
    assert "(wp_L_hex_to_bin_default : Z -> Z)" in res.rocq_source
    assert "Lemma wp_L_hex_to_bin_Q_AA :" in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


def test_v3_ground_table_tolower_with_define_fun_isupper() -> None:
    tolower_cases = "\n".join(
        f';; "Q_{chr(97 + i)}"\n(assert (= (L_tolower {65 + i}) {97 + i}))' for i in range(26)
    )
    smt2 = f"""
(set-logic ALL)
;; "P_isupper"
(define-fun P_isupper ((c Int)) Bool (and (<= 65 c) (<= c 90)))
(declare-fun L_tolower (Int) Int)
{tolower_cases}
;; "Q_pl"
(assert (forall ((c Int)) (=> (not (P_isupper c)) (= (L_tolower c) c))))
;; Goal "wp"
(assert (not (forall ((c Int)) (=> (= c 65) (= (L_tolower c) 97)))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "v3_tolower_define_fun_isupper")
    assert res.ok is True, res.error
    assert res.user_ground_table_defs == ("L_tolower",)
    assert "wp_L_tolower_default" not in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


# ---------------------------------------------------------------------------
# V4: rocq_mem / default Tactic Lift
# ---------------------------------------------------------------------------


def test_v4_mem_tactics_emit_shift_separated_and_subrange_steps() -> None:
    smt2 = """
(set-logic ALL)
;; Goal "wp"
(assert
  (not
    (forall ((m (Array Int Int)) (t1 (Array addr Int)) (a addr) (b addr) (n Int) (i Int))
      (=> (and (<= 0 i) (< i n) (separated (shift a 0) n (shift b 0) n) (valid_rw m (shift a 0) n))
          (and (valid_rd m (shift a i) 1)
               (= (select (store t1 (shift a i) 42) (shift b i)) (select t1 (shift b i))))))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "v4_mem_tactics", strategy="rocq_mem")
    assert res.ok is True, res.error
    assert "MemAddr.shift_shift" in res.rocq_source
    assert "MemAddr.separated_shift_neq" in res.rocq_source
    assert "MemAddr.valid_rw_shift_subrange" in res.rocq_source
    assert "wp_addr_le_shift_neq" in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []


# ---------------------------------------------------------------------------
# Adversarial Negative Tests (ALL MUST FAIL CLOSED)
# ---------------------------------------------------------------------------


def test_adversarial_inconsistent_recursion_rejected() -> None:
    smt2 = """
(set-logic ALL)
(declare-fun L_bad (Int) Int)
;; "L_bad_def"
(assert (forall ((x Int)) (= (L_bad x) (+ (L_bad x) 1))))
;; Goal "wp"
(assert (not (forall ((x Int)) (= (L_bad x) 0))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2, "adv_inconsistent_rec")
    assert res.ok is False

    # Stationary recursion with an ite guard must ALSO fail closed (rank does not increase!)
    smt2_stationary = """
(set-logic ALL)
(declare-fun L_stall ((Array addr Int) addr) Int)
;; "L_stall_def"
(assert (forall ((m (Array addr Int)) (s addr))
  (= (L_stall m s) (ite (= (select m s) 0) 0 (+ 1 (L_stall m (shift s 0)))))))
;; Goal "wp"
(assert (not (forall ((m (Array addr Int)) (s addr)) (= (L_stall m s) 0))))
(check-sat)
"""
    res_stall = translate_smt2_vc_to_rocq(smt2_stationary, "adv_stationary_shift0")
    assert res_stall.ok is False


def test_adversarial_contradictory_q_table_rejected() -> None:
    # Direct contradiction: f(65)=97 and f(65)=98
    smt2_dup = """
(set-logic ALL)
(declare-fun L_bad_tbl (Int) Int)
;; "Q_1"
(assert (= (L_bad_tbl 65) 97))
;; "Q_2"
(assert (= (L_bad_tbl 65) 98))
;; Goal "wp"
(assert (not (= (L_bad_tbl 65) 97)))
(check-sat)
"""
    assert translate_smt2_vc_to_rocq(smt2_dup, "adv_dup_q_table").ok is False

    # Alias contradiction: f(65)=10, f(97)=11, f(97)=f(65)
    smt2_alias = """
(set-logic ALL)
(declare-fun L_bad_alias (Int) Int)
;; "Q_1"
(assert (= (L_bad_alias 65) 10))
;; "Q_2"
(assert (and (= (L_bad_alias 97) 11) (= (L_bad_alias 97) (L_bad_alias 65))))
;; Goal "wp"
(assert (not (= (L_bad_alias 65) 10)))
(check-sat)
"""
    assert translate_smt2_vc_to_rocq(smt2_alias, "adv_alias_q_table").ok is False

    # Overlapping default guard: ground key 65 satisfies guard (<= 0 c)
    smt2_overlap = """
(set-logic ALL)
(declare-fun L_bad_guard (Int) Int)
;; "Q_1"
(assert (= (L_bad_guard 65) 97))
;; "Q_def"
(assert (forall ((c Int)) (=> (<= 0 c) (= (L_bad_guard c) c))))
;; Goal "wp"
(assert (not (= (L_bad_guard 65) 97)))
(check-sat)
"""
    assert translate_smt2_vc_to_rocq(smt2_overlap, "adv_overlap_q_guard").ok is False


def test_adversarial_let_shadowing_trap_and_forged_guard_rejected() -> None:
    # Outer `let` shadows `forall` parameter `x` referenced on LHS: MUST fail closed!
    smt2_shadow = """
(set-logic ALL)
(declare-fun L_trap (Int) Int)
;; "L_trap'def"
(assert (forall ((x Int))
  (let ((x (+ x 1)))
    (= (L_trap x) 0))))
;; Goal "wp"
(assert (not (forall ((x Int)) (= (L_trap x) 0))))
(check-sat)
"""
    res_shadow = translate_smt2_vc_to_rocq(smt2_shadow, "adv_let_shadow_trap")
    assert res_shadow.ok is False

    # Forged non-sort guard `(=> false (= (L_forged x) 1))` MUST fail closed!
    smt2_forged_guard = """
(set-logic ALL)
(declare-fun L_forged (Int) Int)
;; "L_forged'def"
(assert (forall ((x Int))
  (=> false (= (L_forged x) 1))))
;; Goal "wp"
(assert (not (forall ((x Int)) (= (L_forged x) 1))))
(check-sat)
"""
    assert translate_smt2_vc_to_rocq(smt2_forged_guard, "adv_forged_guard").ok is False


def test_adversarial_q_false_ignored_and_stray_shift_scan_import_rejected() -> None:
    # Arbitrary Q_false: (assert false) must NEVER be ingested!
    smt2_qfalse = """
(set-logic ALL)
(declare-fun L_tbl (Int) Int)
;; "Q_0"
(assert (= (L_tbl 0) 1))
;; "Q_false"
(assert false)
;; Goal "wp"
(assert (not (= (L_tbl 0) 1)))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2_qfalse, "adv_q_false")
    assert res.ok is True, res.error
    assert "Q_false" not in res.rocq_source
    assert "False" not in res.target_stmt

    # Stray ShiftScanConsistency import on a non-Class-3b file MUST fail hygiene audit!
    stray_src = (
        "From Stdlib Require Import ZArith Lia Bool.\n"
        "From WpWhy3IntMem Require Import ShiftScanConsistency.\n"
        "Theorem t : True. Proof. exact I. Qed.\n"
    )
    assert "forbidden_rocq_construct:stray_import" in audit_rocq_source_hygiene(
        stray_src, require_invariance=False
    )


def test_adversarial_parameter_sort_guarded_defs_f1_f2_f3_rejected() -> None:
    # f1: guarded Class-2 def MUST NOT be lifted to an unguarded total definition
    # (would unsoundly certify invalid out-of-range goal `L_guard (- 1) = 0`)
    smt2_f1 = """
(set-logic ALL)
(declare-fun L_guard (Int) Int)
;; "L_guard'def"
(assert (forall ((n Int)) (=> (is_uint64 n) (= (L_guard n) 0))))
;; Goal "wp"
(assert (not (= (L_guard (- 1)) 0)))
(check-sat)
"""
    res_f1 = translate_smt2_vc_to_rocq(smt2_f1, "adv_f1_guarded_oob")
    assert res_f1.ok is False
    assert detect_static_tier1_blocker(smt2_f1) != ""

    # f2: same guarded def with satisfiable premise `(= (L_guard (- 1)) 42) => false`
    smt2_f2 = """
(set-logic ALL)
(declare-fun L_guard (Int) Int)
;; "L_guard'def"
(assert (forall ((n Int)) (=> (is_uint64 n) (= (L_guard n) 0))))
;; Goal "wp"
(assert (not (=> (= (L_guard (- 1)) 42) false)))
(check-sat)
"""
    res_f2 = translate_smt2_vc_to_rocq(smt2_f2, "adv_f2_guarded_sat_premise")
    assert res_f2.ok is False
    assert detect_static_tier1_blocker(smt2_f2) != ""

    # f3: guarded Class-3b shift-scan omitting `(is_uint8_chunk m)` in goal
    smt2_f3 = """
(set-logic ALL)
(declare-fun L_gscan ((Array addr Int) addr) Int)
;; "L_gscan_def"
(assert (forall ((m (Array addr Int)) (s addr))
  (=> (is_uint8_chunk m)
      (= (L_gscan m s)
         (ite (= (select m (shift s 0)) 0)
              0
              (to_uint64 (+ 1 (L_gscan m (shift s 1)))))))))
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Int)) (s addr))
      (=> (= (select m (shift s 0)) 0)
          (= (L_gscan m s) 0)))))
(check-sat)
"""
    res_f3 = translate_smt2_vc_to_rocq(smt2_f3, "adv_f3_guarded_class3b")
    assert res_f3.ok is False
    assert detect_static_tier1_blocker(smt2_f3) != ""


def test_v2_class3b_prefix_collision_h1_preserves_helper_name() -> None:
    # h1: Class-3b `L_f` calling `L_f_helper` whose Rocq name starts with `wp_L_f`
    smt2_h1 = """
(set-logic ALL)
(declare-fun L_f_helper (Int) Int)
;; "L_f_helper'def"
(assert (forall ((x Int)) (= (L_f_helper x) (+ x 1))))
(declare-fun L_f ((Array addr Int) addr) Int)
;; "L_f_def"
(assert (forall ((m (Array addr Int)) (s addr))
  (= (L_f m s)
     (ite (= (select m (shift s 0)) 0)
          (L_f_helper 0)
          (to_uint64 (+ 1 (L_f m (shift s 1))))))))
;; Goal "wp"
(assert
  (not
    (forall ((m (Array addr Int)) (s addr))
      (=> (= (select m (shift s 0)) 0)
          (= (L_f m s) 1)))))
(check-sat)
"""
    res = translate_smt2_vc_to_rocq(smt2_h1, "v2_class3b_h1_prefix_collision")
    assert res.ok is True, res.error
    assert "L_f_helper" in res.user_definitions_inlined
    assert "L_f" in res.user_recursive_defs_assumed
    assert "__fn_helper" not in res.rocq_source
    assert "wp_L_f_helper" in res.rocq_source
    assert "Lemma __wp_def_consistent_L_f :" in res.rocq_source
    assert audit_rocq_source_hygiene(res.rocq_source) == []
