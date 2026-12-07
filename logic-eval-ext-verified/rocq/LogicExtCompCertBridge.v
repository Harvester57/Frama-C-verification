(** * LogicExtCompCertBridge: LogicEvalExt_core against CompCert 3.18.

    No CompCert definition is mirrored; every statement names the upstream
    [coq-compcert.3.18] and [coq-flocq.4.2.2] objects:

    - Section 1: the classification predicates of [FloatReal] on the
      [Floats.float] and [Floats.float32] values of CompCert, read through
      [Binary.B2BSN], and the equality of the two zeros under [Float.cmp];
    - Section 2: lifetime of CompCert blocks: [Mem.alloc] makes a block
      freeable, [Mem.free] removes the permission but keeps the block
      valid ([Mem.valid_block]), so a test on the set of allocated blocks
      cannot decide [\freeable] (the root of [freeable_ignores_free]);
    - Section 3: [loop invariant] and [loop assigns] transfer on
      [ClightBigstep.exec_stmt] for [Sloop], and contract transfer on
      [Scall] through [eval_funcall]. *)

From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memdata Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From FvalVerified Require Import FvalFloat FvalSpec.
From LogicEvalExtVerified Require Import ExtCommon FloatReal Lifetime Labels.
Import ListNotations.
Open Scope Z_scope.

Local Abbreviation True := Logic.True (only parsing).
Local Abbreviation False := Logic.False (only parsing).

(** ========================================================================= *)
(** Section 1: CompCert floats                                              *)
(** ========================================================================= *)

Lemma B2BSN_is_finite : forall prec emax (x : Binary.binary_float prec emax),
  flt_is_finite prec emax (Binary.B2BSN prec emax x) = Binary.is_finite prec emax x.
Proof. intros prec emax [s | s | s pl Hpl | s m e Hb]; reflexivity. Qed.

Lemma B2BSN_is_nan : forall prec emax (x : Binary.binary_float prec emax),
  flt_is_nan prec emax (Binary.B2BSN prec emax x) = Binary.is_nan prec emax x.
Proof. intros prec emax [s | s | s pl Hpl | s m e Hb]; reflexivity. Qed.

Definition dbl := prec_of Double.
Definition dbl_emax := emax_of Double.
Definition sgl := prec_of Single.
Definition sgl_emax := emax_of Single.

Lemma dbl_prec : 1 < dbl. Proof. unfold dbl; simpl; lia. Qed.
Lemma dbl_max : dbl < dbl_emax. Proof. unfold dbl, dbl_emax; simpl; lia. Qed.
Lemma sgl_prec : 1 < sgl. Proof. unfold sgl; simpl; lia. Qed.
Lemma sgl_max : sgl < sgl_emax. Proof. unfold sgl, sgl_emax; simpl; lia. Qed.

(** [\is_finite] on a [double] of a Clight execution. *)
Theorem bridge_is_finite_float : forall (v : fval dbl dbl_emax) (x : float),
  wf v -> gamma v (Binary.B2BSN 53 1024 x) ->
  match a_is_finite dbl dbl_emax v with
  | STrue => Binary.is_finite 53 1024 x = true
  | SFalse => Binary.is_finite 53 1024 x = false
  | SUnknown => True
  end.
Proof.
  intros v x Hwf Hg.
  pose proof (a_is_finite_sound dbl dbl_emax dbl_prec dbl_max v Hwf) as H.
  unfold c_is_finite, fset in H.
  rewrite <- (B2BSN_is_finite 53 1024 x).
  destruct (a_is_finite dbl dbl_emax v); simpl in *; auto.
  destruct (flt_is_finite _ _ (Binary.B2BSN 53 1024 x)) eqn:E; [| reflexivity].
  exfalso. exact (H _ Hg E).
Qed.

(** [\is_NaN] on a [float] of a Clight execution. *)
Theorem bridge_is_nan_float32 : forall (v : fval sgl sgl_emax) (x : float32),
  gamma v (Binary.B2BSN 24 128 x) ->
  match a_is_nan sgl sgl_emax v with
  | STrue => Binary.is_nan 24 128 x = true
  | SFalse => Binary.is_nan 24 128 x = false
  | SUnknown => True
  end.
Proof.
  intros v x Hg.
  pose proof (a_is_nan_sound sgl sgl_emax v) as H.
  unfold c_is_nan, fset in H.
  rewrite <- (B2BSN_is_nan 24 128 x).
  destruct (a_is_nan sgl sgl_emax v); simpl in *; auto.
  destruct (flt_is_nan _ _ (Binary.B2BSN 24 128 x)) eqn:E; [| reflexivity].
  exfalso. exact (H _ Hg E).
Qed.

(** [\is_finite] on a [float] of a Clight execution. *)
Theorem bridge_is_finite_float32 : forall (v : fval sgl sgl_emax) (x : float32),
  wf v -> gamma v (Binary.B2BSN 24 128 x) ->
  match a_is_finite sgl sgl_emax v with
  | STrue => Binary.is_finite 24 128 x = true
  | SFalse => Binary.is_finite 24 128 x = false
  | SUnknown => True
  end.
Proof.
  intros v x Hwf Hg.
  pose proof (a_is_finite_sound sgl sgl_emax sgl_prec sgl_max v Hwf) as H.
  unfold c_is_finite, fset in H.
  rewrite <- (B2BSN_is_finite 24 128 x).
  destruct (a_is_finite sgl sgl_emax v); simpl in *; auto.
  destruct (flt_is_finite _ _ (Binary.B2BSN 24 128 x)) eqn:E; [| reflexivity].
  exfalso. exact (H _ Hg E).
Qed.

(** The two zeros compare equal in C, and denote the same ACSL real. *)
Theorem bridge_signed_zero_equal :
  Float.cmp Ceq Float.zero (Float.neg Float.zero) = true /\
  flt_to_Q (Binary.B2BSN 53 1024 Float.zero) = flt_to_Q (Binary.B2BSN 53 1024 (Float.neg Float.zero)).
Proof. split; reflexivity. Qed.

Theorem bridge_signed_zero_equal32 :
  Float32.cmp Ceq Float32.zero (Float32.neg Float32.zero) = true /\
  flt_to_Q (Binary.B2BSN 24 128 Float32.zero) = flt_to_Q (Binary.B2BSN 24 128 (Float32.neg Float32.zero)).
Proof. split; reflexivity. Qed.

(** ========================================================================= *)
(** Section 2: CompCert block lifetime                                        *)
(** ========================================================================= *)

(** A block is freeable when its whole extent carries the [Freeable]
    permission, which [free] requires. *)
Definition cc_freeable (m : mem) (b : block) (sz : Z) : Prop :=
  Mem.range_perm m b 0 sz Cur Freeable.

Theorem bridge_alloc_freeable : forall m sz m' b,
  Mem.alloc m 0 sz = (m', b) -> cc_freeable m' b sz.
Proof.
  intros m sz m' b H ofs Hofs. eapply Mem.perm_alloc_2; eauto.
Qed.

Theorem bridge_free_not_freeable : forall m b sz m',
  0 < sz -> Mem.free m b 0 sz = Some m' -> ~ cc_freeable m' b sz.
Proof.
  intros m b sz m' Hsz Hf Hc.
  apply (Mem.perm_free_2 _ _ _ _ _ Hf 0 Cur Freeable ltac:(lia)).
  apply Hc. lia.
Qed.

(** The block of a freed pointer is still valid: the set of allocated
    blocks only grows, so it cannot tell a live block from a freed one. *)
Theorem bridge_free_keeps_valid_block : forall m b sz m',
  Mem.free m b 0 sz = Some m' -> Mem.valid_block m b -> Mem.valid_block m' b.
Proof. intros m b sz m' Hf Hv. eapply Mem.valid_block_free_1; eauto. Qed.

(** [free] maps to the lifetime of [Lifetime]: a block alive before is
    [Freed] after, and the verified [\freeable] answers [SFalse] on it. *)
Theorem bridge_free_lifetime : forall m b sz m',
  0 < sz -> Mem.free m b 0 sz = Some m' ->
  Mem.valid_block m' b /\ ~ cc_freeable m' b sz /\
  freeable_fixed (mk_astate (fun _ => KHeap) (fun _ => mk_alife false true) [1])
                 [(1, IvalVerified.IvalSpec.inject_singleton 0)] = SFalse.
Proof.
  intros m b sz m' Hsz Hf. split; [| split].
  - eapply Mem.valid_block_free_1; eauto.
    apply Mem.free_range_perm in Hf. eapply Mem.perm_valid_block. apply (Hf 0). lia.
  - exact (bridge_free_not_freeable m b sz m' Hsz Hf).
  - reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: loops and calls on Clight big-step executions                  *)
(** ========================================================================= *)

(** A [loop invariant] preserved by the body and by the increment holds
    on every terminating execution of the loop. *)
Theorem bridge_loop_invariant : forall fe ge (I : temp_env -> mem -> Prop) s1 s2,
  (forall e le m t le' m' out, I le m -> exec_stmt fe ge e le m s1 t le' m' out -> I le' m') ->
  (forall e le m t le' m' out, I le m -> exec_stmt fe ge e le m s2 t le' m' out -> I le' m') ->
  forall e le m t le' m' out,
    exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out -> I le m -> I le' m'.
Proof.
  intros fe ge I s1 s2 H1 H2 e le m t le' m' out Hx.
  remember (Sloop s1 s2) as s eqn:Es.
  induction Hx; try discriminate; inversion Es; subst; intro HI; eauto.
Qed.

(** [loop assigns]: a loop whose body and increment only write the
    temporaries of [ids] leaves every other temporary unchanged. *)
Definition only_writes (ids : list ident) (le le' : temp_env) : Prop :=
  forall id, ~ In id ids -> le' ! id = le ! id.

Theorem bridge_loop_assigns : forall fe ge ids s1 s2,
  (forall e le m t le' m' out, exec_stmt fe ge e le m s1 t le' m' out -> only_writes ids le le') ->
  (forall e le m t le' m' out, exec_stmt fe ge e le m s2 t le' m' out -> only_writes ids le le') ->
  forall e le0 m0 t le' m' out,
    exec_stmt fe ge e le0 m0 (Sloop s1 s2) t le' m' out -> only_writes ids le0 le'.
Proof.
  intros fe ge ids s1 s2 H1 H2 e le0 m0 t le' m' out Hx.
  apply (bridge_loop_invariant fe ge (fun le _ => only_writes ids le0 le) s1 s2) with
    (e := e) (le := le0) (m := m0) (t := t) (m' := m') (out := out); auto.
  - intros e' le m t' le1 m1 out' HI Hs id Hid. rewrite (H1 _ _ _ _ _ _ _ Hs id Hid). apply HI. exact Hid.
  - intros e' le m t' le1 m1 out' HI Hs id Hid. rewrite (H2 _ _ _ _ _ _ _ Hs id Hid). apply HI. exact Hid.
  - intros id Hid. reflexivity.
Qed.

(** Contract transfer at a call: a property established for every
    execution of the callee holds at the call statement, which ends
    normally with the result in the destination temporary. *)
Theorem bridge_call_contract : forall fe ge (P : mem -> list val -> mem -> val -> Prop),
  (forall m f vargs t m' vres, eval_funcall fe ge m f vargs t m' vres -> P m vargs m' vres) ->
  forall e le m optid a al t le' m' out,
    exec_stmt fe ge e le m (Scall optid a al) t le' m' out ->
    out = Out_normal /\ exists vargs vres, P m vargs m' vres /\ le' = set_opttemp optid vres le.
Proof.
  intros fe ge P HP e le m optid a al t le' m' out Hx.
  inversion Hx; subst. split; [reflexivity |].
  exists vargs, vres. split; [eapply HP; eassumption | reflexivity].
Qed.
