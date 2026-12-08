(** * NegativeWitnesses: refutations of the live Frama-C RTE defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df2c) by [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>]: the faithful upstream model ([q_upstream])
      violates the specification (stated as a negation);
    - [fixed_<stem>_satisfies_spec]: the verified model ([q_verified])
      satisfies it.
    The general theorems behind the fixed side are
    [RteSound.rte_exp_sound] and [RteSound.rte_lval_read_sound]
    (soundness), [RteMono.invalid_implies_false] (a left-shift overflow
    alarm tagged invalid by the verified generator is false; the other
    generators' invalid tags are not covered by a general theorem) and
    [RteGen.rte_verified_no_crash].

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=f2i_typedef_dst class=bug lines=plugins/rte/src/rte.ml:357-359,plugins/rte/src/visit.ml:341-343 diff=bug_f2i_typedef_dst
    WITNESS stem=f2i_enum_dst class=bug lines=plugins/rte/src/visit.ml:318-343,plugins/rte/src/rte.ml:359 diff=bug_f2i_enum_dst
    WITNESS stem=f2i_real_arith_pred class=bug lines=src/kernel/services/ast_data/alarms.ml:591-606 diff=bug_f2i_real_arith_pred
    WITNESS stem=zero_length_var_unguarded class=bug lines=plugins/rte/src/rte.ml:24-53 diff=bug_zero_length_var_unguarded
    WITNESS stem=shift_trivial_false_invalid class=bug lines=plugins/rte/src/rte.ml:309-314 diff=bug_shift_trivial_false_invalid
    WITNESS stem=shift_trivial_zoverflow_crash class=bug lines=plugins/rte/src/rte.ml:309-314,src/lib/zarith/z.ml:43 diff=bug_shift_trivial_zoverflow_crash

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert Require Import Integers Floats.
From RteVerified Require Import RteTypes RteFloat RteSem RteAlarms RteGen RteStmt.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Specifications and decision helpers                                       *)
(* ========================================================================= *)

(** Soundness on one expression and state: when every emitted alarm
    holds, no enabled undefined behavior occurs. *)
Definition rte_guards (q : quirks) (fl : flags) (en : env) (m : mem) (e : exp) : Prop :=
  all_hold q fl en m (rte_exp q fl e) -> forall k, eval fl en m e = Ub k -> ub_enabled fl k = false.

(** Precision: an alarm tagged invalid (a guaranteed RTE) never holds. *)
Definition invalid_alarms_false (q : quirks) (fl : flags) (en : env) (m : mem) (e : exp) : Prop :=
  forall a, In (a, true) (rte_exp q fl e) -> ~ holds q fl en m a.

(** Totality: the generator does not raise. *)
Definition no_crash (q : quirks) (fl : flags) (e : exp) : Prop := crash_exp q fl e = false.

Definition holdsb (q : quirks) (fl : flags) (en : env) (m : mem) (a : alarm) : bool :=
  match eval_pred fl en m (create_pred q a) with Some true => true | _ => false end.

Lemma holdsb_true : forall q fl en m a, holdsb q fl en m a = true -> holds q fl en m a.
Proof.
  intros q fl en m a H; unfold holdsb, holds in *.
  destruct (eval_pred fl en m (create_pred q a)) as [[]|]; congruence.
Qed.

Lemma all_hold_check : forall q fl en m l,
  forallb (fun p => holdsb q fl en m (fst p)) l = true -> all_hold q fl en m l.
Proof.
  intros q fl en m l H a inv Hin. rewrite forallb_forall in H.
  apply holdsb_true, (H (a, inv) Hin).
Qed.

Lemma not_all_hold_check : forall q fl en m l,
  existsb (fun p => negb (holdsb q fl en m (fst p))) l = true -> ~ all_hold q fl en m l.
Proof.
  intros q fl en m l H Hal. apply existsb_exists in H as [[a inv] [Hin Hb]].
  specialize (Hal a inv Hin); unfold holds in Hal; cbn [fst] in Hb; unfold holdsb in Hb.
  rewrite Hal in Hb; discriminate.
Qed.

(** A violated guard specification: all alarms hold, an enabled UB occurs. *)
Lemma refute_guards : forall q fl en m e k,
  forallb (fun p => holdsb q fl en m (fst p)) (rte_exp q fl e) = true ->
  eval fl en m e = Ub k -> ub_enabled fl k = true -> ~ rte_guards q fl en m e.
Proof.
  intros q fl en m e k Ha Ev Ek H. rewrite (H (all_hold_check _ _ _ _ _ Ha) k Ev) in Ek. discriminate.
Qed.

(** A satisfied guard specification: some emitted alarm fails. *)
Lemma guards_by_failing_alarm : forall q fl en m e,
  existsb (fun p => negb (holdsb q fl en m (fst p))) (rte_exp q fl e) = true -> rte_guards q fl en m e.
Proof. intros q fl en m e H Hal; exfalso; exact (not_all_hold_check _ _ _ _ _ H Hal). Qed.

Definition fl0 : flags := flags_default.

(** 10^10 as a double: far above [INT_MAX]. *)
Definition d_big : float := Float.of_long (Int64.repr 10000000000).
Definition c_big : exp := EFConst64 d_big.

(* ========================================================================= *)
(* #192: float-to-int conversion to a typedef'd integer type                 *)
(* ========================================================================= *)

(** [(int32_t)1e10]: [int32_t] is a typedef of [int]. *)
Definition ex_f2i_typedef : exp := ECast (TNamed (NOther 1) (TInt IInt)) c_big.

Theorem refute_buggy_f2i_typedef_dst : ~ rte_guards q_upstream fl0 ex_env ex_mem ex_f2i_typedef.
Proof. apply (refute_guards _ _ _ _ _ UB_float_to_int); vm_compute; reflexivity. Qed.

Theorem fixed_f2i_typedef_dst_satisfies_spec : rte_guards q_verified fl0 ex_env ex_mem ex_f2i_typedef.
Proof. apply guards_by_failing_alarm; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* #193: float-to-int conversion to an enumerated type                        *)
(* ========================================================================= *)

Definition ex_f2i_enum : exp := ECast (TEnum IUInt) c_big.

Theorem refute_buggy_f2i_enum_dst : ~ rte_guards q_upstream fl0 ex_env ex_mem ex_f2i_enum.
Proof. apply (refute_guards _ _ _ _ _ UB_float_to_int); vm_compute; reflexivity. Qed.

Theorem fixed_f2i_enum_dst_satisfies_spec : rte_guards q_verified fl0 ex_env ex_mem ex_f2i_enum.
Proof. apply guards_by_failing_alarm; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* #194: float-to-int predicate read in real arithmetic                       *)
(* ========================================================================= *)

(** [(int)(a + 64.0f)] with [a = 2147483520.0f]: the exact sum
    [2147483584] fits in [int], the rounded float sum [2^31] does not. *)
Definition f_a : float32 := Float32.of_int (Int.repr 2147483520).
Definition f_64 : float32 := Float32.of_int (Int.repr 64).
Definition ex_f2i_real : exp :=
  ECast (TInt IInt) (EBinOp PlusA (EFConst32 f_a) (EFConst32 f_64) (TFloat FFloat)).

Theorem refute_buggy_f2i_real_arith_pred : ~ rte_guards q_upstream fl0 ex_env ex_mem ex_f2i_real.
Proof. apply (refute_guards _ _ _ _ _ UB_float_to_int); vm_compute; reflexivity. Qed.

Theorem fixed_f2i_real_arith_pred_satisfies_spec : rte_guards q_verified fl0 ex_env ex_mem ex_f2i_real.
Proof. apply guards_by_failing_alarm; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* #195: access to a zero-length array of a variable                          *)
(* ========================================================================= *)

(** [int a[0]; ... a[1]]: the array lives in a block of size 0. *)
Definition v_a0 : var := mkvar 4 (TArray (TInt IInt) (Some 0)) false false false false.
Definition ex_zero_len : exp := ELval (LV (LVar v_a0) (OIndex (EConst 1 IInt) ONo)).
Definition ex_mem0 : mem :=
  {| m_size := fun b => if b =? 4 then Some 0 else m_size ex_mem b;
     m_base := m_base ex_mem; m_cont := m_cont ex_mem; m_fun := m_fun ex_mem |}.

Theorem refute_buggy_zero_length_var_unguarded : ~ rte_guards q_upstream fl0 ex_env ex_mem0 ex_zero_len.
Proof. apply (refute_guards _ _ _ _ _ UB_mem); vm_compute; reflexivity. Qed.

Theorem fixed_zero_length_var_unguarded_satisfies_spec : rte_guards q_verified fl0 ex_env ex_mem0 ex_zero_len.
Proof. apply guards_by_failing_alarm; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* #196: [INT_MAX << 0] tagged as a guaranteed overflow                       *)
(* ========================================================================= *)

Definition ex_shift_max : exp := EBinOp Shiftlt (EConst 2147483647 IInt) (EConst 0 IInt) (TInt IInt).

Theorem refute_buggy_shift_trivial_false_invalid : ~ invalid_alarms_false q_upstream fl0 ex_env ex_mem ex_shift_max.
Proof.
  intros H. apply (H (AOverflow OSigned ex_shift_max (max_signed 32) Upper)).
  - vm_compute; auto.
  - apply holdsb_true; vm_compute; reflexivity.
Qed.

Theorem fixed_shift_trivial_false_invalid_satisfies_spec :
  invalid_alarms_false q_verified fl0 ex_env ex_mem ex_shift_max.
Proof. intros a Hin; vm_compute in Hin; contradiction. Qed.

(* ========================================================================= *)
(* #197: [1LL << 0x7fffffffffffffffLL] crashes the generator                  *)
(* ========================================================================= *)

Definition ex_shift_huge : exp :=
  EBinOp Shiftlt (EConst 1 ILongLong) (EConst (2 ^ 63 - 1) ILongLong) (TInt ILongLong).

Theorem refute_buggy_shift_trivial_zoverflow_crash : ~ no_crash q_upstream fl0 ex_shift_huge.
Proof. unfold no_crash; vm_compute; discriminate. Qed.

Theorem fixed_shift_trivial_zoverflow_crash_satisfies_spec : forall fl e, no_crash q_verified fl e.
Proof. exact rte_verified_no_crash. Qed.
