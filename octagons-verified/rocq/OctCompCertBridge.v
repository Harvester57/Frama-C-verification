(** Formal bridge anchoring [Octagons_core] abstract transfer functions directly
    to upstream CompCert 3.18 [compcert.lib.Integers], [compcert.lib.Floats],
    and [compcert.common.Values] C99 semantics across:
    - 32-bit signed/unsigned [Integers.Int] ([add], [sub], [neg], [cmp], [cmpu],
      [repr], [sign_ext], [zero_ext])
    - 64-bit signed/unsigned [Integers.Int64] ([add], [sub], [neg], [cmp], [cmpu],
      [repr])
    - No-overflow vs. two's-complement wraparound assignments linked to
      [oct_assign_int_checked], [oct_assign_copy_offset], and
      [oct_assign_self_shift]
    - IEEE-754 binary64 [Floats.Float] and binary32 [Floats.Float32]
      ([neg], [add], [sub], [cmp], [Float32.to_double]) linked to
      [gamma_diamond] and [gamma_oct]
    - Relational assignment and guard preservation over CompCert [Values.val]
      environments ([Vint], [Vlong], [Vfloat], [Vsingle]).

    All discrete [Int]/[Int64]/[Vint]/[Vlong] theorems are strictly axiom-free
    ([Closed under the global context]); floating-point theorems depend only on
    the 4 standard [Stdlib.Reals] axioms via Flocq. *)

From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Flocq Require IEEE754.Binary.
From compcert.lib Require Import Coqlib Integers Floats.
From compcert.common Require Import Values.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith IvalCompCertBridge.
From FvalVerified Require Import
  FvalFloat FvalSpec FvalLattice FvalArith FvalBackward FvalApi FvalCompCertBridge.
From OctagonsVerified Require Import
  OctTypes OctDiamond OctLattice OctTransfer OctCexp OctApi.

Open Scope Z_scope.

(** ========================================================================= *)
(** Part 0: Comparison translation & CompCert Int/Int64 helpers (0 axioms)    *)
(** ========================================================================= *)

Definition cc_to_oct_rel (c : Integers.comparison) : oct_rel_op :=
  match c with
  | Ceq => REq
  | Cne => RNe
  | Clt => RLt
  | Cle => RLe
  | Cgt => RGt
  | Cge => RGe
  end.

Lemma cc_to_oct_rel_eval_Z : forall c x y,
  IvalSpec.eval_rel (IvalCompCertBridge.cc_to_rel c) x y <->
  eval_rel_op_Z (cc_to_oct_rel c) x y.
Proof.
  intros [] x y; simpl; lia.
Qed.

Lemma int_cmp_iff_oct_rel : forall c (x y : Int.int),
  Int.cmp c x y = true <->
  eval_rel_op_Z (cc_to_oct_rel c) (Int.signed x) (Int.signed y).
Proof.
  intros c x y.
  rewrite int_cmp_iff_eval_rel, cc_to_oct_rel_eval_Z.
  reflexivity.
Qed.

Lemma int_cmpu_iff_oct_rel : forall c (x y : Int.int),
  Int.cmpu c x y = true <->
  eval_rel_op_Z (cc_to_oct_rel c) (Int.unsigned x) (Int.unsigned y).
Proof.
  intros c x y.
  rewrite int_cmpu_iff_eval_rel, cc_to_oct_rel_eval_Z.
  reflexivity.
Qed.

Lemma int64_eq_iff_signed : forall x y : Int64.int,
  Int64.eq x y = true <-> Int64.signed x = Int64.signed y.
Proof.
  intros x y. unfold Int64.eq.
  destruct (zeq (Int64.unsigned x) (Int64.unsigned y)) as [Heq | Hneq].
  - split; [intros _; unfold Int64.signed; rewrite Heq; reflexivity | intros _; reflexivity].
  - split; [discriminate | intros Hs; exfalso; apply Hneq].
    pose proof (Int64.unsigned_range x) as Hrx.
    pose proof (Int64.unsigned_range y) as Hry.
    unfold Int64.signed in Hs.
    destruct (zlt (Int64.unsigned x) Int64.half_modulus);
    destruct (zlt (Int64.unsigned y) Int64.half_modulus); lia.
Qed.

Lemma int64_cmp_iff_oct_rel : forall c (x y : Int64.int),
  Int64.cmp c x y = true <->
  eval_rel_op_Z (cc_to_oct_rel c) (Int64.signed x) (Int64.signed y).
Proof.
  intros c x y.
  destruct c; unfold Int64.cmp, Int64.lt, cc_to_oct_rel, eval_rel_op_Z.
  - apply int64_eq_iff_signed.
  - rewrite negb_true_iff. split.
    + intros Hf Heq. apply int64_eq_iff_signed in Heq. congruence.
    + intros Hneq. destruct (Int64.eq x y) eqn:E; [| reflexivity].
      apply int64_eq_iff_signed in E. congruence.
  - destruct (zlt (Int64.signed x) (Int64.signed y)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zlt (Int64.signed y) (Int64.signed x)); simpl; split; try lia; discriminate.
  - destruct (zlt (Int64.signed y) (Int64.signed x)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zlt (Int64.signed x) (Int64.signed y)); simpl; split; try lia; discriminate.
Qed.

Lemma int64_cmpu_iff_oct_rel : forall c (x y : Int64.int),
  Int64.cmpu c x y = true <->
  eval_rel_op_Z (cc_to_oct_rel c) (Int64.unsigned x) (Int64.unsigned y).
Proof.
  intros c x y.
  destruct c; unfold Int64.cmpu, Int64.eq, Int64.ltu, cc_to_oct_rel, eval_rel_op_Z.
  - destruct (zeq (Int64.unsigned x) (Int64.unsigned y)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zeq (Int64.unsigned x) (Int64.unsigned y)); simpl; split; try lia; discriminate.
  - destruct (zlt (Int64.unsigned x) (Int64.unsigned y)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zlt (Int64.unsigned y) (Int64.unsigned x)); simpl; split; try lia; discriminate.
  - destruct (zlt (Int64.unsigned y) (Int64.unsigned x)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zlt (Int64.unsigned x) (Int64.unsigned y)); simpl; split; try lia; discriminate.
Qed.

Lemma int64_neg_signed : forall x : Int64.int,
  Int64.neg x = Int64.repr (- Int64.signed x).
Proof.
  intros x. unfold Int64.neg. apply Int64.eqm_samerepr.
  apply Int64.eqm_neg. apply Int64.eqm_sym. apply Int64.eqm_signed_unsigned.
Qed.

Lemma gamma_oct_int_ext : forall st (e1 e2 : var_id -> Z),
  (forall v, e1 v = e2 v) ->
  gamma_oct_int st e1 -> gamma_oct_int st e2.
Proof.
  intros st e1 e2 Hext [Ho Hi].
  split.
  - intros p d Hf. rewrite <- Hext, <- Hext. exact (Ho p d Hf).
  - intros v ov Hf. rewrite <- Hext. exact (Hi v ov Hf).
Qed.

(** ========================================================================= *)
(** Part 1: CompCert 32-bit [Integers.Int] signed & unsigned bridge (0 axioms)*)
(** ========================================================================= *)

Definition env_int_signed (e : var_id -> Int.int) : var_id -> Z :=
  fun v => Int.signed (e v).

Definition env_int_unsigned (e : var_id -> Int.int) : var_id -> Z :=
  fun v => Int.unsigned (e v).

Definition env_update_int (e : var_id -> Int.int) (x : var_id) (v : Int.int)
  : var_id -> Int.int :=
  fun w => if Z.eqb w x then v else e w.

Definition gamma_oct_int32_signed (st : oct_state) (e : var_id -> Int.int) : Prop :=
  gamma_oct_int st (env_int_signed e).

Definition gamma_oct_int32_unsigned (st : oct_state) (e : var_id -> Int.int) : Prop :=
  gamma_oct_int st (env_int_unsigned e).

Theorem compcert_oct_int_add_signed_no_overflow_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  Int.min_signed <= Int.signed (e x) + Int.signed (e y) <= Int.max_signed ->
  exists t,
    api_oct_eval_add x y VKInt st = OVInt t /\
    IvalSpec.gamma t (Int.signed (Int.add (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg Hno_ovf.
  destruct (api_oct_eval_add_sound_discrete x y st (env_int_signed e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  exists t. split; [exact Heval |].
  rewrite Int.add_signed, Int.signed_repr by exact Hno_ovf.
  exact Hgt.
Qed.

Theorem compcert_oct_int_add_signed_wrap_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  exists t,
    api_oct_eval_add x y VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 32 true t) (Int.signed (Int.add (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg.
  destruct (api_oct_eval_add_sound_discrete x y st (env_int_signed e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  pose proof (oct_eval_add_wf x y VKInt st Hwf) as [Hwov _].
  unfold api_oct_eval_add in Heval. rewrite Heval in Hwov. simpl in Hwov.
  exists t. split; [exact Heval |].
  rewrite Int.add_signed, compcert_int_signed_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | exact Hwov | exact Hgt].
Qed.

Theorem compcert_oct_int_add_unsigned_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_unsigned st e ->
  exists t,
    api_oct_eval_add x y VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 32 false t) (Int.unsigned (Int.add (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg.
  destruct (api_oct_eval_add_sound_discrete x y st (env_int_unsigned e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  pose proof (oct_eval_add_wf x y VKInt st Hwf) as [Hwov _].
  unfold api_oct_eval_add in Heval. rewrite Heval in Hwov. simpl in Hwov.
  exists t. split; [exact Heval |].
  unfold Int.add. rewrite compcert_int_unsigned_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | exact Hwov | exact Hgt].
Qed.

Theorem compcert_oct_int_sub_signed_no_overflow_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  Int.min_signed <= Int.signed (e x) - Int.signed (e y) <= Int.max_signed ->
  exists t,
    api_oct_eval_sub x y VKInt st = OVInt t /\
    IvalSpec.gamma t (Int.signed (Int.sub (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg Hno_ovf.
  destruct (api_oct_eval_sub_sound_discrete x y st (env_int_signed e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  exists t. split; [exact Heval |].
  rewrite Int.sub_signed, Int.signed_repr by exact Hno_ovf.
  exact Hgt.
Qed.

Theorem compcert_oct_int_sub_signed_wrap_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  exists t,
    api_oct_eval_sub x y VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 32 true t) (Int.signed (Int.sub (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg.
  destruct (api_oct_eval_sub_sound_discrete x y st (env_int_signed e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  pose proof (oct_eval_sub_wf x y VKInt st Hwf) as [Hwov _].
  unfold api_oct_eval_sub in Heval. rewrite Heval in Hwov. simpl in Hwov.
  exists t. split; [exact Heval |].
  rewrite Int.sub_signed, compcert_int_signed_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | exact Hwov | exact Hgt].
Qed.

Theorem compcert_oct_int_sub_unsigned_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_unsigned st e ->
  exists t,
    api_oct_eval_sub x y VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 32 false t) (Int.unsigned (Int.sub (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg.
  destruct (api_oct_eval_sub_sound_discrete x y st (env_int_unsigned e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  pose proof (oct_eval_sub_wf x y VKInt st Hwf) as [Hwov _].
  unfold api_oct_eval_sub in Heval. rewrite Heval in Hwov. simpl in Hwov.
  exists t. split; [exact Heval |].
  unfold Int.sub. rewrite compcert_int_unsigned_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | exact Hwov | exact Hgt].
Qed.

Theorem compcert_oct_int_neg_signed_no_overflow_sound : forall x st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  Int.signed (e x) <> Int.min_signed ->
  exists t,
    api_oct_infer_var_interval x VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.neg t) (Int.signed (Int.neg (e x))).
Proof.
  intros x st e Hwf Hint Hg Hnotmin.
  destruct (api_oct_infer_var_interval_sound_discrete x st (env_int_signed e) Hwf Hint Hg)
    as [t [Hinf Hgt]].
  pose proof (oct_infer_var_interval_wf x VKInt st Hwf) as [Hwov _].
  unfold api_oct_infer_var_interval in Hinf. rewrite Hinf in Hwov. simpl in Hwov.
  exists t. split; [exact Hinf |].
  apply compcert_int_neg_signed_no_overflow_sound; assumption.
Qed.

Theorem compcert_oct_int_neg_unsigned_sound : forall x st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_unsigned st e ->
  exists t,
    api_oct_infer_var_interval x VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 32 false (IvalArith.neg t)) (Int.unsigned (Int.neg (e x))).
Proof.
  intros x st e Hwf Hint Hg.
  destruct (api_oct_infer_var_interval_sound_discrete x st (env_int_unsigned e) Hwf Hint Hg)
    as [t [Hinf Hgt]].
  pose proof (oct_infer_var_interval_wf x VKInt st Hwf) as [Hwov _].
  unfold api_oct_infer_var_interval in Hinf. rewrite Hinf in Hwov. simpl in Hwov.
  exists t. split; [exact Hinf |].
  apply compcert_int_neg_unsigned_sound; assumption.
Qed.

Theorem compcert_oct_int_eval_cmp_sound : forall c x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKInt st = OTrue -> Int.cmp c (e x) (e y) = true) /\
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKInt st = OFalse -> Int.cmp c (e x) (e y) = false).
Proof.
  intros c x y st e Hwf Hint Hg.
  destruct (api_oct_eval_cmp_sound_discrete (cc_to_oct_rel c) x y st (env_int_signed e) Hwf Hint Hg)
    as [Ht Hf].
  split; intro H.
  - apply int_cmp_iff_oct_rel. apply Ht. exact H.
  - destruct (Int.cmp c (e x) (e y)) eqn:Hcmp; [| reflexivity].
    exfalso. apply (Hf H). apply int_cmp_iff_oct_rel. exact Hcmp.
Qed.

Theorem compcert_oct_int_eval_cmpu_sound : forall c x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_unsigned st e ->
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKInt st = OTrue -> Int.cmpu c (e x) (e y) = true) /\
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKInt st = OFalse -> Int.cmpu c (e x) (e y) = false).
Proof.
  intros c x y st e Hwf Hint Hg.
  destruct (api_oct_eval_cmp_sound_discrete (cc_to_oct_rel c) x y st (env_int_unsigned e) Hwf Hint Hg)
    as [Ht Hf].
  split; intro H.
  - apply int_cmpu_iff_oct_rel. apply Ht. exact H.
  - destruct (Int.cmpu c (e x) (e y)) eqn:Hcmp; [| reflexivity].
    exfalso. apply (Hf H). apply int_cmpu_iff_oct_rel. exact Hcmp.
Qed.

Theorem compcert_oct_int_assume_cmp_sound : forall saturate c x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  Int.cmp c (e x) (e y) = true ->
  exists st',
    api_oct_assume_cmp saturate x y (cc_to_oct_rel c) st = OVal st' /\
    gamma_oct_int32_signed st' e.
Proof.
  intros saturate c x y st e Hwf Hint Hg Hcmp.
  apply int_cmp_iff_oct_rel in Hcmp.
  apply api_oct_assume_cmp_sound_discrete; assumption.
Qed.

Theorem compcert_oct_int_assume_cmpu_sound : forall saturate c x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_unsigned st e ->
  Int.cmpu c (e x) (e y) = true ->
  exists st',
    api_oct_assume_cmp saturate x y (cc_to_oct_rel c) st = OVal st' /\
    gamma_oct_int32_unsigned st' e.
Proof.
  intros saturate c x y st e Hwf Hint Hg Hcmp.
  apply int_cmpu_iff_oct_rel in Hcmp.
  apply api_oct_assume_cmp_sound_discrete; assumption.
Qed.

(** ========================================================================= *)
(** Part 2: CompCert 32-bit assignments & casts (checked, wrap, sign/zero_ext)*)
(** ========================================================================= *)

Theorem compcert_oct_int_assign_checked_signed_sound : forall saturate x y (neg_y : bool) c st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  let v_res := Int.repr ((if neg_y then - Int.signed (e y) else Int.signed (e y)) + c) in
  exists st',
    api_oct_assign_int_checked saturate 32 true x y neg_y c st = OVal st' /\
    gamma_oct_int32_signed st' (env_update_int e x v_res).
Proof.
  intros saturate x y neg_y c st e Hwf Hint Hg v_res.
  destruct (api_oct_assign_int_checked_sound_discrete saturate 32 true x y neg_y c st
              (env_int_signed e) ltac:(lia) Hwf Hint Hg) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int_signed, env_update_int.
  destruct (Z.eqb w x); [| reflexivity].
  subst v_res. symmetry. apply compcert_int_signed_repr_eq_z_cast.
Qed.

Theorem compcert_oct_int_assign_checked_unsigned_sound : forall saturate x y (neg_y : bool) c st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int32_unsigned st e ->
  let v_res := Int.repr ((if neg_y then - Int.unsigned (e y) else Int.unsigned (e y)) + c) in
  exists st',
    api_oct_assign_int_checked saturate 32 false x y neg_y c st = OVal st' /\
    gamma_oct_int32_unsigned st' (env_update_int e x v_res).
Proof.
  intros saturate x y neg_y c st e Hwf Hint Hg v_res.
  destruct (api_oct_assign_int_checked_sound_discrete saturate 32 false x y neg_y c st
              (env_int_unsigned e) ltac:(lia) Hwf Hint Hg) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int_unsigned, env_update_int.
  destruct (Z.eqb w x); [| reflexivity].
  subst v_res. symmetry. apply compcert_int_unsigned_repr_eq_z_cast.
Qed.

Theorem compcert_oct_int_assign_sign_ext_sound : forall saturate n x y st e,
  1 <= n <= 32 ->
  wf_oct st -> int_only_oct st -> gamma_oct_int32_signed st e ->
  exists st',
    api_oct_assign_int_checked saturate n true x y false 0 st = OVal st' /\
    gamma_oct_int32_signed st' (env_update_int e x (Int.sign_ext n (e y))).
Proof.
  intros saturate n x y st e Hn Hwf Hint Hg.
  destruct (api_oct_assign_int_checked_sound_discrete saturate n true x y false 0 st
              (env_int_signed e) ltac:(lia) Hwf Hint Hg) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int_signed, env_update_int.
  destruct (Z.eqb w x); [| reflexivity].
  rewrite Z.add_0_r.
  symmetry. apply (proj2 (compcert_int_sign_ext_eq_z_cast n (e y) Hn)).
Qed.

Theorem compcert_oct_int_assign_zero_ext_sound : forall saturate n x y st e,
  1 <= n <= 32 ->
  wf_oct st -> int_only_oct st -> gamma_oct_int32_unsigned st e ->
  exists st',
    api_oct_assign_int_checked saturate n false x y false 0 st = OVal st' /\
    gamma_oct_int32_unsigned st' (env_update_int e x (Int.zero_ext n (e y))).
Proof.
  intros saturate n x y st e Hn Hwf Hint Hg.
  destruct (api_oct_assign_int_checked_sound_discrete saturate n false x y false 0 st
              (env_int_unsigned e) ltac:(lia) Hwf Hint Hg) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int_unsigned, env_update_int.
  destruct (Z.eqb w x); [| reflexivity].
  rewrite Z.add_0_r.
  symmetry. apply (proj1 (compcert_int_zero_ext_eq_z_cast n (e y) Hn)).
Qed.

Theorem compcert_oct_int_assign_copy_offset_signed_no_overflow_sound :
  forall saturate x y (neg_y : bool) tc st e (c_int : Int.int),
  wf_oct st -> int_only_oct st -> IvalSpec.wf tc ->
  gamma_oct_int32_signed st e ->
  IvalSpec.gamma tc (Int.signed c_int) ->
  let v_math := (if neg_y then - Int.signed (e y) else Int.signed (e y)) + Int.signed c_int in
  Int.min_signed <= v_math <= Int.max_signed ->
  exists st',
    api_oct_assign_copy_offset saturate x y neg_y (OVInt tc) st = OVal st' /\
    gamma_oct_int32_signed st' (env_update_int e x (Int.repr v_math)).
Proof.
  intros saturate x y neg_y tc st e c_int Hwf Hint Htc Hg Hc v_math Hno_ovf.
  destruct (api_oct_assign_copy_offset_sound_discrete saturate x y neg_y tc st
              (env_int_signed e) (Int.signed c_int) Hwf Hint Htc Hg Hc) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int_signed, env_update_int.
  destruct (Z.eqb w x); [| reflexivity].
  symmetry. apply Int.signed_repr. exact Hno_ovf.
Qed.

Theorem compcert_oct_int_assign_self_shift_signed_no_overflow_sound :
  forall x (neg_x : bool) td st e (d_int : Int.int),
  wf_oct st -> int_only_oct st -> IvalSpec.wf td ->
  gamma_oct_int32_signed st e ->
  IvalSpec.gamma td (Int.signed d_int) ->
  let v_math := (if neg_x then - Int.signed (e x) else Int.signed (e x)) - Int.signed d_int in
  Int.min_signed <= v_math <= Int.max_signed ->
  gamma_oct_int32_signed
    (api_oct_assign_self_shift x neg_x (OVInt td) st)
    (env_update_int e x (Int.repr v_math)).
Proof.
  intros x neg_x td st e d_int Hwf Hint Htd Hg Hd v_math Hno_ovf.
  pose proof (api_oct_assign_self_shift_sound_discrete x neg_x td st
                (env_int_signed e) (Int.signed d_int) Hwf Hint Htd Hg Hd) as Hg'.
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int_signed, env_update_int.
  destruct (Z.eqb w x); [| reflexivity].
  symmetry. apply Int.signed_repr. exact Hno_ovf.
Qed.

(** ========================================================================= *)
(** Part 3: CompCert 64-bit [Integers.Int64] signed & unsigned bridge (0 ax.) *)
(** ========================================================================= *)

Definition env_int64_signed (e : var_id -> Int64.int) : var_id -> Z :=
  fun v => Int64.signed (e v).

Definition env_int64_unsigned (e : var_id -> Int64.int) : var_id -> Z :=
  fun v => Int64.unsigned (e v).

Definition env_update_int64 (e : var_id -> Int64.int) (x : var_id) (v : Int64.int)
  : var_id -> Int64.int :=
  fun w => if Z.eqb w x then v else e w.

Definition gamma_oct_int64_signed (st : oct_state) (e : var_id -> Int64.int) : Prop :=
  gamma_oct_int st (env_int64_signed e).

Definition gamma_oct_int64_unsigned (st : oct_state) (e : var_id -> Int64.int) : Prop :=
  gamma_oct_int st (env_int64_unsigned e).

Theorem compcert_oct_int64_add_signed_no_overflow_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_signed st e ->
  Int64.min_signed <= Int64.signed (e x) + Int64.signed (e y) <= Int64.max_signed ->
  exists t,
    api_oct_eval_add x y VKInt st = OVInt t /\
    IvalSpec.gamma t (Int64.signed (Int64.add (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg Hno_ovf.
  destruct (api_oct_eval_add_sound_discrete x y st (env_int64_signed e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  exists t. split; [exact Heval |].
  rewrite Int64.add_signed, Int64.signed_repr by exact Hno_ovf.
  exact Hgt.
Qed.

Theorem compcert_oct_int64_add_signed_wrap_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_signed st e ->
  exists t,
    api_oct_eval_add x y VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 64 true t) (Int64.signed (Int64.add (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg.
  destruct (api_oct_eval_add_sound_discrete x y st (env_int64_signed e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  pose proof (oct_eval_add_wf x y VKInt st Hwf) as [Hwov _].
  unfold api_oct_eval_add in Heval. rewrite Heval in Hwov. simpl in Hwov.
  exists t. split; [exact Heval |].
  rewrite Int64.add_signed, int64_signed_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | exact Hwov | exact Hgt].
Qed.

Theorem compcert_oct_int64_add_unsigned_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_unsigned st e ->
  exists t,
    api_oct_eval_add x y VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 64 false t) (Int64.unsigned (Int64.add (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg.
  destruct (api_oct_eval_add_sound_discrete x y st (env_int64_unsigned e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  pose proof (oct_eval_add_wf x y VKInt st Hwf) as [Hwov _].
  unfold api_oct_eval_add in Heval. rewrite Heval in Hwov. simpl in Hwov.
  exists t. split; [exact Heval |].
  unfold Int64.add. rewrite int64_unsigned_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | exact Hwov | exact Hgt].
Qed.

Theorem compcert_oct_int64_sub_signed_no_overflow_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_signed st e ->
  Int64.min_signed <= Int64.signed (e x) - Int64.signed (e y) <= Int64.max_signed ->
  exists t,
    api_oct_eval_sub x y VKInt st = OVInt t /\
    IvalSpec.gamma t (Int64.signed (Int64.sub (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg Hno_ovf.
  destruct (api_oct_eval_sub_sound_discrete x y st (env_int64_signed e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  exists t. split; [exact Heval |].
  rewrite Int64.sub_signed, Int64.signed_repr by exact Hno_ovf.
  exact Hgt.
Qed.

Theorem compcert_oct_int64_sub_signed_wrap_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_signed st e ->
  exists t,
    api_oct_eval_sub x y VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 64 true t) (Int64.signed (Int64.sub (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg.
  destruct (api_oct_eval_sub_sound_discrete x y st (env_int64_signed e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  pose proof (oct_eval_sub_wf x y VKInt st Hwf) as [Hwov _].
  unfold api_oct_eval_sub in Heval. rewrite Heval in Hwov. simpl in Hwov.
  exists t. split; [exact Heval |].
  rewrite Int64.sub_signed, int64_signed_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | exact Hwov | exact Hgt].
Qed.

Theorem compcert_oct_int64_sub_unsigned_sound : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_unsigned st e ->
  exists t,
    api_oct_eval_sub x y VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 64 false t) (Int64.unsigned (Int64.sub (e x) (e y))).
Proof.
  intros x y st e Hwf Hint Hg.
  destruct (api_oct_eval_sub_sound_discrete x y st (env_int64_unsigned e) Hwf Hint Hg)
    as [t [Heval Hgt]].
  pose proof (oct_eval_sub_wf x y VKInt st Hwf) as [Hwov _].
  unfold api_oct_eval_sub in Heval. rewrite Heval in Hwov. simpl in Hwov.
  exists t. split; [exact Heval |].
  unfold Int64.sub. rewrite int64_unsigned_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | exact Hwov | exact Hgt].
Qed.

Theorem compcert_oct_int64_neg_signed_no_overflow_sound : forall x st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_signed st e ->
  Int64.signed (e x) <> Int64.min_signed ->
  exists t,
    api_oct_infer_var_interval x VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.neg t) (Int64.signed (Int64.neg (e x))).
Proof.
  intros x st e Hwf Hint Hg Hnotmin.
  destruct (api_oct_infer_var_interval_sound_discrete x st (env_int64_signed e) Hwf Hint Hg)
    as [t [Hinf Hgt]].
  pose proof (oct_infer_var_interval_wf x VKInt st Hwf) as [Hwov _].
  unfold api_oct_infer_var_interval in Hinf. rewrite Hinf in Hwov. simpl in Hwov.
  exists t. split; [exact Hinf |].
  pose proof (Int64.signed_range (e x)) as Hrng.
  unfold Int64.min_signed, Int64.max_signed in *.
  rewrite int64_neg_signed, Int64.signed_repr by (unfold Int64.min_signed, Int64.max_signed; lia).
  apply IvalArith.neg_sound; assumption.
Qed.

Theorem compcert_oct_int64_neg_unsigned_sound : forall x st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_unsigned st e ->
  exists t,
    api_oct_infer_var_interval x VKInt st = OVInt t /\
    IvalSpec.gamma (IvalArith.cast 64 false (IvalArith.neg t)) (Int64.unsigned (Int64.neg (e x))).
Proof.
  intros x st e Hwf Hint Hg.
  destruct (api_oct_infer_var_interval_sound_discrete x st (env_int64_unsigned e) Hwf Hint Hg)
    as [t [Hinf Hgt]].
  pose proof (oct_infer_var_interval_wf x VKInt st Hwf) as [Hwov _].
  unfold api_oct_infer_var_interval in Hinf. rewrite Hinf in Hwov. simpl in Hwov.
  exists t. split; [exact Hinf |].
  unfold Int64.neg. rewrite int64_unsigned_repr_eq_z_cast.
  apply IvalArith.cast_sound; [lia | apply IvalArith.neg_wf; exact Hwov | apply IvalArith.neg_sound; assumption].
Qed.

Theorem compcert_oct_int64_eval_cmp_sound : forall c x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_signed st e ->
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKInt st = OTrue -> Int64.cmp c (e x) (e y) = true) /\
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKInt st = OFalse -> Int64.cmp c (e x) (e y) = false).
Proof.
  intros c x y st e Hwf Hint Hg.
  destruct (api_oct_eval_cmp_sound_discrete (cc_to_oct_rel c) x y st (env_int64_signed e) Hwf Hint Hg)
    as [Ht Hf].
  split; intro H.
  - apply int64_cmp_iff_oct_rel. apply Ht. exact H.
  - destruct (Int64.cmp c (e x) (e y)) eqn:Hcmp; [| reflexivity].
    exfalso. apply (Hf H). apply int64_cmp_iff_oct_rel. exact Hcmp.
Qed.

Theorem compcert_oct_int64_eval_cmpu_sound : forall c x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_unsigned st e ->
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKInt st = OTrue -> Int64.cmpu c (e x) (e y) = true) /\
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKInt st = OFalse -> Int64.cmpu c (e x) (e y) = false).
Proof.
  intros c x y st e Hwf Hint Hg.
  destruct (api_oct_eval_cmp_sound_discrete (cc_to_oct_rel c) x y st (env_int64_unsigned e) Hwf Hint Hg)
    as [Ht Hf].
  split; intro H.
  - apply int64_cmpu_iff_oct_rel. apply Ht. exact H.
  - destruct (Int64.cmpu c (e x) (e y)) eqn:Hcmp; [| reflexivity].
    exfalso. apply (Hf H). apply int64_cmpu_iff_oct_rel. exact Hcmp.
Qed.

Theorem compcert_oct_int64_assume_cmp_sound : forall saturate c x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_signed st e ->
  Int64.cmp c (e x) (e y) = true ->
  exists st',
    api_oct_assume_cmp saturate x y (cc_to_oct_rel c) st = OVal st' /\
    gamma_oct_int64_signed st' e.
Proof.
  intros saturate c x y st e Hwf Hint Hg Hcmp.
  apply int64_cmp_iff_oct_rel in Hcmp.
  apply api_oct_assume_cmp_sound_discrete; assumption.
Qed.

Theorem compcert_oct_int64_assume_cmpu_sound : forall saturate c x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_unsigned st e ->
  Int64.cmpu c (e x) (e y) = true ->
  exists st',
    api_oct_assume_cmp saturate x y (cc_to_oct_rel c) st = OVal st' /\
    gamma_oct_int64_unsigned st' e.
Proof.
  intros saturate c x y st e Hwf Hint Hg Hcmp.
  apply int64_cmpu_iff_oct_rel in Hcmp.
  apply api_oct_assume_cmp_sound_discrete; assumption.
Qed.

Theorem compcert_oct_int64_assign_checked_signed_sound : forall saturate x y (neg_y : bool) c st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_signed st e ->
  let v_res := Int64.repr ((if neg_y then - Int64.signed (e y) else Int64.signed (e y)) + c) in
  exists st',
    api_oct_assign_int_checked saturate 64 true x y neg_y c st = OVal st' /\
    gamma_oct_int64_signed st' (env_update_int64 e x v_res).
Proof.
  intros saturate x y neg_y c st e Hwf Hint Hg v_res.
  destruct (api_oct_assign_int_checked_sound_discrete saturate 64 true x y neg_y c st
              (env_int64_signed e) ltac:(lia) Hwf Hint Hg) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int64_signed, env_update_int64.
  destruct (Z.eqb w x); [| reflexivity].
  subst v_res. symmetry. apply int64_signed_repr_eq_z_cast.
Qed.

Theorem compcert_oct_int64_assign_checked_unsigned_sound : forall saturate x y (neg_y : bool) c st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int64_unsigned st e ->
  let v_res := Int64.repr ((if neg_y then - Int64.unsigned (e y) else Int64.unsigned (e y)) + c) in
  exists st',
    api_oct_assign_int_checked saturate 64 false x y neg_y c st = OVal st' /\
    gamma_oct_int64_unsigned st' (env_update_int64 e x v_res).
Proof.
  intros saturate x y neg_y c st e Hwf Hint Hg v_res.
  destruct (api_oct_assign_int_checked_sound_discrete saturate 64 false x y neg_y c st
              (env_int64_unsigned e) ltac:(lia) Hwf Hint Hg) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int64_unsigned, env_update_int64.
  destruct (Z.eqb w x); [| reflexivity].
  subst v_res. symmetry. apply int64_unsigned_repr_eq_z_cast.
Qed.

Theorem compcert_oct_int64_assign_copy_offset_signed_no_overflow_sound :
  forall saturate x y (neg_y : bool) tc st e (c_int : Int64.int),
  wf_oct st -> int_only_oct st -> IvalSpec.wf tc ->
  gamma_oct_int64_signed st e ->
  IvalSpec.gamma tc (Int64.signed c_int) ->
  let v_math := (if neg_y then - Int64.signed (e y) else Int64.signed (e y)) + Int64.signed c_int in
  Int64.min_signed <= v_math <= Int64.max_signed ->
  exists st',
    api_oct_assign_copy_offset saturate x y neg_y (OVInt tc) st = OVal st' /\
    gamma_oct_int64_signed st' (env_update_int64 e x (Int64.repr v_math)).
Proof.
  intros saturate x y neg_y tc st e c_int Hwf Hint Htc Hg Hc v_math Hno_ovf.
  destruct (api_oct_assign_copy_offset_sound_discrete saturate x y neg_y tc st
              (env_int64_signed e) (Int64.signed c_int) Hwf Hint Htc Hg Hc) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int64_signed, env_update_int64.
  destruct (Z.eqb w x); [| reflexivity].
  symmetry. apply Int64.signed_repr. exact Hno_ovf.
Qed.

Theorem compcert_oct_int64_assign_self_shift_signed_no_overflow_sound :
  forall x (neg_x : bool) td st e (d_int : Int64.int),
  wf_oct st -> int_only_oct st -> IvalSpec.wf td ->
  gamma_oct_int64_signed st e ->
  IvalSpec.gamma td (Int64.signed d_int) ->
  let v_math := (if neg_x then - Int64.signed (e x) else Int64.signed (e x)) - Int64.signed d_int in
  Int64.min_signed <= v_math <= Int64.max_signed ->
  gamma_oct_int64_signed
    (api_oct_assign_self_shift x neg_x (OVInt td) st)
    (env_update_int64 e x (Int64.repr v_math)).
Proof.
  intros x neg_x td st e d_int Hwf Hint Htd Hg Hd v_math Hno_ovf.
  pose proof (api_oct_assign_self_shift_sound_discrete x neg_x td st
                (env_int64_signed e) (Int64.signed d_int) Hwf Hint Htd Hg Hd) as Hg'.
  eapply gamma_oct_int_ext; [| exact Hg'].
  intro w. unfold env_update_Z, env_int64_signed, env_update_int64.
  destruct (Z.eqb w x); [| reflexivity].
  symmetry. apply Int64.signed_repr. exact Hno_ovf.
Qed.

(** ========================================================================= *)
(** Part 4: CompCert [Float] (binary64) and [Float32] (binary32) bridge       *)
(** (Flocq-backed, standard Stdlib.Reals axioms only)                         *)
(** ========================================================================= *)

Definition cval_of_cc_float (x : Floats.float) : cval :=
  CVFloat (Binary.B2BSN prec64 emax64 x).

Definition cval_of_cc_single (x : Floats.float32) : cval :=
  CVFloat (Binary.B2BSN prec64 emax64 (Float32.to_double x)).

Definition env_cc_float (e : var_id -> Floats.float) : env :=
  fun v => cval_of_cc_float (e v).

Definition env_update_float (e : var_id -> Floats.float) (x : var_id) (v : Floats.float)
  : var_id -> Floats.float :=
  fun w => if Z.eqb w x then v else e w.

Definition gamma_oct_cc_float (st : oct_state) (e : var_id -> Floats.float) : Prop :=
  gamma_oct st (env_cc_float e).

Lemma fval_rel_cc_eq : forall c,
  fval_rel_of_oct_rel (cc_to_oct_rel c) = FvalCompCertBridge.cc_to_rel c.
Proof.
  intros []; reflexivity.
Qed.

Lemma gamma_oct_ext : forall st (e1 e2 : env),
  (forall v, e1 v = e2 v) ->
  gamma_oct st e1 -> gamma_oct st e2.
Proof.
  intros st e1 e2 Hext [Ho Hi].
  split.
  - intros p d Hf. rewrite <- Hext, <- Hext. exact (Ho p d Hf).
  - intros v ov Hf. rewrite <- Hext. exact (Hi v ov Hf).
Qed.

Theorem compcert_float_diamond_from_intervals_sound : forall fx fy (x y : Floats.float),
  FvalSpec.wf fx -> FvalSpec.wf fy ->
  gamma_cc64 fx x -> gamma_cc64 fy y ->
  gamma_diamond (api_diamond_from_intervals (OVFloat fx) (OVFloat fy))
    (cval_of_cc_float x) (cval_of_cc_float y).
Proof.
  intros fx fy x y Hfx Hfy Hx Hy.
  apply diamond_from_intervals_sound; [exact Hfx | exact Hfy | reflexivity | exact Hx | exact Hy].
Qed.

Theorem compcert_float_diamond_neg_sound : forall a s (x y : Floats.float),
  FvalSpec.wf a -> FvalSpec.wf s ->
  gamma_diamond (mk_diamond (OVFloat a) (OVFloat s))
    (cval_of_cc_float x) (cval_of_cc_float y) ->
  gamma_diamond (api_diamond_neg (mk_diamond (OVFloat a) (OVFloat s)))
    (cval_of_cc_float (Float.neg x)) (cval_of_cc_float (Float.neg y)).
Proof.
  intros a s x y Ha Hs [Hadd Hsub].
  unfold api_diamond_neg, diamond_neg, gamma_diamond, gamma_oct_val_rel, cval_of_cc_float in *;
    simpl in *.
  change prec64 with (prec_of Double).
  change emax64 with (emax_of Double).
  rewrite !Float_neg_B2BSN.
  change (prec_of Double) with prec64 in *.
  change (emax_of Double) with emax64 in *.
  unfold gamma_float_rel in *.
  set (bx := Binary.B2BSN prec64 emax64 x) in *.
  set (by0 := Binary.B2BSN prec64 emax64 y) in *.
  assert (Hfnx : flt_is_finite prec64 emax64 (flt_neg prec64 emax64 bx) =
                 flt_is_finite prec64 emax64 bx).
  { destruct bx; reflexivity. }
  assert (Hfny : flt_is_finite prec64 emax64 (flt_neg prec64 emax64 by0) =
                 flt_is_finite prec64 emax64 by0).
  { destruct by0; reflexivity. }
  rewrite Hfnx, Hfny.
  destruct (flt_is_finite prec64 emax64 bx && flt_is_finite prec64 emax64 by0).
  - unfold flt_neg. rewrite !B2R_Bopp.
    split.
    + replace (- B2R bx + - B2R by0)%R with (- (B2R bx + B2R by0))%R by lra.
      apply gamma_fval_real_neg; exact Hadd.
    + replace (- B2R bx - - B2R by0)%R with (- (B2R bx - B2R by0))%R by lra.
      apply gamma_fval_real_neg; exact Hsub.
  - split; apply fval_is_top_neg; assumption.
Qed.

Theorem compcert_float_eval_cmp_sound : forall c x y st e,
  wf_oct st -> gamma_oct_cc_float st e ->
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKFloat st = OTrue ->
   Float.cmp c (e x) (e y) = true) /\
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKFloat st = OFalse ->
   Float.cmp c (e x) (e y) = false).
Proof.
  intros c x y st e Hwf Hg.
  unfold api_oct_eval_cmp, oct_eval_cmp.
  destruct (itv_find x st) as [[tx | fx] |] eqn:Hfx;
  destruct (itv_find y st) as [[ty | fy] |] eqn:Hfy;
    try (split; discriminate).
  rewrite fval_rel_cc_eq.
  destruct Hwf as [_ [_ [_ [Hif _]]]].
  rewrite Forall_forall in Hif.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfx)) as Hwfx; simpl in Hwfx.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfy)) as Hwfy; simpl in Hwfy.
  destruct Hg as [_ Hi].
  pose proof (Hi _ _ Hfx) as Hgx; simpl in Hgx.
  pose proof (Hi _ _ Hfy) as Hgy; simpl in Hgy.
  pose proof (compcert_float_forward_comp_sound c fx fy (e x) (e y) Hwfx Hwfy Hgx Hgy)
    as [Ht Hf].
  unfold FvalApi.forward_comp, default_prec, default_emax in Ht, Hf.
  change (prec_of Double) with prec64 in Ht, Hf.
  change (emax_of Double) with emax64 in Ht, Hf.
  destruct (FvalBackward.forward_comp prec64 emax64 (FvalCompCertBridge.cc_to_rel c) fx fy);
    simpl; split; try discriminate; intro; [apply Ht | apply Hf]; reflexivity.
Qed.

Theorem compcert_float_add_interval_sound : forall x y fx fy st e,
  wf_oct st -> gamma_oct_cc_float st e ->
  api_itv_find x st = Some (OVFloat fx) ->
  api_itv_find y st = Some (OVFloat fy) ->
  gamma_cc64 (FvalApi.add Double fx fy) (Float.add (e x) (e y)).
Proof.
  intros x y fx fy st e Hwf Hg Hfx Hfy.
  destruct Hwf as [_ [_ [_ [Hif _]]]].
  rewrite Forall_forall in Hif.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfx)) as Hwfx; simpl in Hwfx.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfy)) as Hwfy; simpl in Hwfy.
  destruct Hg as [_ Hi].
  pose proof (Hi _ _ Hfx) as Hgx; simpl in Hgx.
  pose proof (Hi _ _ Hfy) as Hgy; simpl in Hgy.
  apply compcert_float_add_sound; assumption.
Qed.

Theorem compcert_float_sub_interval_sound : forall x y fx fy st e,
  wf_oct st -> gamma_oct_cc_float st e ->
  api_itv_find x st = Some (OVFloat fx) ->
  api_itv_find y st = Some (OVFloat fy) ->
  gamma_cc64 (FvalApi.sub Double fx fy) (Float.sub (e x) (e y)).
Proof.
  intros x y fx fy st e Hwf Hg Hfx Hfy.
  destruct Hwf as [_ [_ [_ [Hif _]]]].
  rewrite Forall_forall in Hif.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfx)) as Hwfx; simpl in Hwfx.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfy)) as Hwfy; simpl in Hwfy.
  destruct Hg as [_ Hi].
  pose proof (Hi _ _ Hfx) as Hgx; simpl in Hgx.
  pose proof (Hi _ _ Hfy) as Hgy; simpl in Hgy.
  apply compcert_float_sub_sound; assumption.
Qed.

Theorem compcert_float_neg_interval_sound : forall x fx st e,
  wf_oct st -> gamma_oct_cc_float st e ->
  api_itv_find x st = Some (OVFloat fx) ->
  gamma_oct_val (api_ov_neg (OVFloat fx)) (cval_of_cc_float (Float.neg (e x))).
Proof.
  intros x fx st e Hwf Hg Hfx.
  destruct Hwf as [_ [_ [_ [Hif _]]]].
  rewrite Forall_forall in Hif.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfx)) as Hwfx; simpl in Hwfx.
  destruct Hg as [_ Hi].
  pose proof (Hi _ _ Hfx) as Hgx; simpl in Hgx.
  apply compcert_float_neg_sound; assumption.
Qed.

Theorem compcert_float32_to_double_diamond_sound : forall fx fy (x y : Floats.float32),
  FvalSpec.wf fx -> FvalSpec.wf fy ->
  gamma_cc32 fx x -> gamma_cc32 fy y ->
  gamma_diamond
    (api_diamond_from_intervals
       (OVFloat (FvalApi.forward_cast Single Double fx))
       (OVFloat (FvalApi.forward_cast Single Double fy)))
    (cval_of_cc_single x) (cval_of_cc_single y).
Proof.
  intros fx fy x y Hfx Hfy Hx Hy.
  apply diamond_from_intervals_sound.
  - apply FvalApi.forward_cast_wf; exact Hfx.
  - apply FvalApi.forward_cast_wf; exact Hfy.
  - reflexivity.
  - exact (compcert_float32_to_double_forward_sound fx x Hx).
  - exact (compcert_float32_to_double_forward_sound fy y Hy).
Qed.

Theorem compcert_float_oct_add_diamond_sound : forall saturate x y d st e,
  wf_oct st -> wf_diamond d ->
  gamma_oct_cc_float st e ->
  gamma_diamond d (cval_of_cc_float (e x)) (cval_of_cc_float (e y)) ->
  exists st',
    api_oct_add_diamond saturate x y d st = OVal st' /\
    gamma_oct_cc_float st' e.
Proof.
  intros saturate x y d st e Hwf Hwd Hg Hgd.
  apply oct_add_diamond_sound; assumption.
Qed.

Theorem compcert_float_oct_assign_const_sound : forall x fv st e (v : Floats.float),
  wf_oct st -> FvalSpec.wf fv -> gamma_oct_cc_float st e ->
  gamma_cc64 fv v ->
  gamma_oct_cc_float
    (api_oct_assign_const x (OVFloat fv) st)
    (env_update_float e x v).
Proof.
  intros x fv st e v Hwf Hfv Hg Hv.
  pose proof (oct_assign_const_sound x (OVFloat fv) st (env_cc_float e) (cval_of_cc_float v) Hwf Hfv Hg Hv)
    as Hg'.
  eapply gamma_oct_ext; [| exact Hg'].
  intro w. unfold env_update, env_cc_float, env_update_float.
  destruct (Z.eqb w x); reflexivity.
Qed.

(** ========================================================================= *)
(** Part 5: CompCert [Values.val] environment bridge                          *)
(**         ([Vint], [Vlong], [Vfloat], [Vsingle])                            *)
(** ========================================================================= *)

Definition val_env : Type := var_id -> Values.val.

Definition env_update_val (ve : val_env) (x : var_id) (v : Values.val) : val_env :=
  fun w => if Z.eqb w x then v else ve w.

(** Purely discrete integer extraction from CompCert [Vint]/[Vlong] (0 axioms). *)
Definition int_of_val (signed : bool) (v : Values.val) : option Z :=
  match v with
  | Vint i => Some (if signed then Int.signed i else Int.unsigned i)
  | Vlong l => Some (if signed then Int64.signed l else Int64.unsigned l)
  | _ => None
  end.

Definition val_env_int_matches (signed_of : var_id -> bool) (ve : val_env) (e : var_id -> Z) : Prop :=
  forall v, int_of_val (signed_of v) (ve v) = Some (e v).

Definition gamma_oct_val_int (signed_of : var_id -> bool) (st : oct_state) (ve : val_env) : Prop :=
  exists e : var_id -> Z, val_env_int_matches signed_of ve e /\ gamma_oct_int st e.

(** General [Values.val] conversion covering [Vint], [Vlong], [Vfloat], [Vsingle]. *)
Definition cval_of_val (signed : bool) (v : Values.val) : option cval :=
  match v with
  | Vint i => Some (CVInt (if signed then Int.signed i else Int.unsigned i))
  | Vlong l => Some (CVInt (if signed then Int64.signed l else Int64.unsigned l))
  | Vfloat f => Some (cval_of_cc_float f)
  | Vsingle f => Some (cval_of_cc_single f)
  | _ => None
  end.

Definition val_env_matches (signed_of : var_id -> bool) (ve : val_env) (e : env) : Prop :=
  forall v, cval_of_val (signed_of v) (ve v) = Some (e v).

Definition gamma_oct_val_env (signed_of : var_id -> bool) (st : oct_state) (ve : val_env) : Prop :=
  exists e : env, val_env_matches signed_of ve e /\ gamma_oct st e.

(** Discrete [Values.val] theorems for [Vint] and [Vlong] (ZERO axioms). *)

Theorem compcert_val_env_vint_assign_checked_sound :
  forall saturate signed_of x y (neg_y : bool) c st ve (vy : Int.int),
  wf_oct st -> int_only_oct st ->
  gamma_oct_val_int signed_of st ve ->
  ve y = Vint vy ->
  let sy := signed_of y in
  let sx := signed_of x in
  let v_math := (if neg_y then - (if sy then Int.signed vy else Int.unsigned vy)
                 else (if sy then Int.signed vy else Int.unsigned vy)) + c in
  exists st',
    api_oct_assign_int_checked saturate 32 sx x y neg_y c st = OVal st' /\
    gamma_oct_val_int signed_of st' (env_update_val ve x (Vint (Int.repr v_math))).
Proof.
  intros saturate signed_of x y neg_y c st ve vy Hwf Hint [e [Hmatch Hg]] Hvy sy sx v_math.
  assert (Hey : e y = if sy then Int.signed vy else Int.unsigned vy).
  { specialize (Hmatch y). rewrite Hvy in Hmatch. unfold int_of_val in Hmatch.
    inversion Hmatch. reflexivity. }
  destruct (api_oct_assign_int_checked_sound_discrete saturate 32 sx x y neg_y c st e
              ltac:(lia) Hwf Hint Hg) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  exists (env_update_Z e x (IvalSpec.z_cast 32 sx ((if neg_y then - e y else e y) + c))).
  split; [| exact Hg'].
  intro w. unfold env_update_val, env_update_Z.
  destruct (Z.eqb_spec w x) as [-> | Hne]; [| exact (Hmatch w)].
  unfold int_of_val. f_equal.
  subst sx v_math. rewrite Hey.
  destruct (signed_of x).
  - apply compcert_int_signed_repr_eq_z_cast.
  - apply compcert_int_unsigned_repr_eq_z_cast.
Qed.

Theorem compcert_val_env_vlong_assign_checked_sound :
  forall saturate signed_of x y (neg_y : bool) c st ve (vy : Int64.int),
  wf_oct st -> int_only_oct st ->
  gamma_oct_val_int signed_of st ve ->
  ve y = Vlong vy ->
  let sy := signed_of y in
  let sx := signed_of x in
  let v_math := (if neg_y then - (if sy then Int64.signed vy else Int64.unsigned vy)
                 else (if sy then Int64.signed vy else Int64.unsigned vy)) + c in
  exists st',
    api_oct_assign_int_checked saturate 64 sx x y neg_y c st = OVal st' /\
    gamma_oct_val_int signed_of st' (env_update_val ve x (Vlong (Int64.repr v_math))).
Proof.
  intros saturate signed_of x y neg_y c st ve vy Hwf Hint [e [Hmatch Hg]] Hvy sy sx v_math.
  assert (Hey : e y = if sy then Int64.signed vy else Int64.unsigned vy).
  { specialize (Hmatch y). rewrite Hvy in Hmatch. unfold int_of_val in Hmatch.
    inversion Hmatch. reflexivity. }
  destruct (api_oct_assign_int_checked_sound_discrete saturate 64 sx x y neg_y c st e
              ltac:(lia) Hwf Hint Hg) as [st' [Hass Hg']].
  exists st'. split; [exact Hass |].
  exists (env_update_Z e x (IvalSpec.z_cast 64 sx ((if neg_y then - e y else e y) + c))).
  split; [| exact Hg'].
  intro w. unfold env_update_val, env_update_Z.
  destruct (Z.eqb_spec w x) as [-> | Hne]; [| exact (Hmatch w)].
  unfold int_of_val. f_equal.
  subst sx v_math. rewrite Hey.
  destruct (signed_of x).
  - apply int64_signed_repr_eq_z_cast.
  - apply int64_unsigned_repr_eq_z_cast.
Qed.

Theorem compcert_val_env_vint_guard_signed_sound :
  forall saturate signed_of c x y st ve (vx vy : Int.int),
  wf_oct st -> int_only_oct st ->
  gamma_oct_val_int signed_of st ve ->
  signed_of x = true -> signed_of y = true ->
  ve x = Vint vx -> ve y = Vint vy ->
  Val.cmp c (Vint vx) (Vint vy) = Vtrue ->
  exists st',
    api_oct_assume_cmp saturate x y (cc_to_oct_rel c) st = OVal st' /\
    gamma_oct_val_int signed_of st' ve.
Proof.
  intros saturate signed_of c x y st ve vx vy Hwf Hint [e [Hmatch Hg]] Hsx Hsy Hvx Hvy Hcmp.
  assert (Hex : e x = Int.signed vx).
  { pose proof (Hmatch x) as Hmx. rewrite Hsx, Hvx in Hmx. inversion Hmx. reflexivity. }
  assert (Hey : e y = Int.signed vy).
  { pose proof (Hmatch y) as Hmy. rewrite Hsy, Hvy in Hmy. inversion Hmy. reflexivity. }
  assert (Hic : Int.cmp c vx vy = true).
  { unfold Val.cmp, Val.cmp_bool, Val.of_optbool, Val.of_bool in Hcmp.
    destruct (Int.cmp c vx vy); [reflexivity | discriminate]. }
  apply int_cmp_iff_oct_rel in Hic.
  destruct (api_oct_assume_cmp_sound_discrete saturate x y (cc_to_oct_rel c) st e Hwf Hint Hg
              ltac:(rewrite Hex, Hey; exact Hic)) as [st' [Hass Hg']].
  exists st'. split; [exact Hass | exists e; split; assumption].
Qed.

Theorem compcert_val_env_vlong_guard_signed_sound :
  forall saturate signed_of c x y st ve (vx vy : Int64.int),
  wf_oct st -> int_only_oct st ->
  gamma_oct_val_int signed_of st ve ->
  signed_of x = true -> signed_of y = true ->
  ve x = Vlong vx -> ve y = Vlong vy ->
  Val.cmpl c (Vlong vx) (Vlong vy) = Some Vtrue ->
  exists st',
    api_oct_assume_cmp saturate x y (cc_to_oct_rel c) st = OVal st' /\
    gamma_oct_val_int signed_of st' ve.
Proof.
  intros saturate signed_of c x y st ve vx vy Hwf Hint [e [Hmatch Hg]] Hsx Hsy Hvx Hvy Hcmp.
  assert (Hex : e x = Int64.signed vx).
  { pose proof (Hmatch x) as Hmx. rewrite Hsx, Hvx in Hmx. inversion Hmx. reflexivity. }
  assert (Hey : e y = Int64.signed vy).
  { pose proof (Hmatch y) as Hmy. rewrite Hsy, Hvy in Hmy. inversion Hmy. reflexivity. }
  assert (Hic : Int64.cmp c vx vy = true).
  { unfold Val.cmpl, Val.cmpl_bool, Val.of_bool in Hcmp.
    destruct (Int64.cmp c vx vy); [reflexivity | discriminate]. }
  apply int64_cmp_iff_oct_rel in Hic.
  destruct (api_oct_assume_cmp_sound_discrete saturate x y (cc_to_oct_rel c) st e Hwf Hint Hg
              ltac:(rewrite Hex, Hey; exact Hic)) as [st' [Hass Hg']].
  exists st'. split; [exact Hass | exists e; split; assumption].
Qed.

(** General [Values.val] theorems for [Vfloat] and [Vsingle] (Flocq-backed). *)

Theorem compcert_val_env_vfloat_assign_const_sound :
  forall signed_of x fv st ve (f : Floats.float),
  wf_oct st -> FvalSpec.wf fv ->
  gamma_oct_val_env signed_of st ve ->
  gamma_cc64 fv f ->
  gamma_oct_val_env signed_of
    (api_oct_assign_const x (OVFloat fv) st)
    (env_update_val ve x (Vfloat f)).
Proof.
  intros signed_of x fv st ve f Hwf Hfv [e [Hmatch Hg]] Hf.
  exists (env_update e x (cval_of_cc_float f)).
  split.
  - intro w. unfold env_update_val, env_update.
    destruct (Z.eqb w x); [reflexivity | exact (Hmatch w)].
  - apply oct_assign_const_sound; assumption.
Qed.

Theorem compcert_val_env_vsingle_assign_const_sound :
  forall signed_of x fv st ve (f : Floats.float32),
  wf_oct st -> FvalSpec.wf fv ->
  gamma_oct_val_env signed_of st ve ->
  gamma_cc32 fv f ->
  gamma_oct_val_env signed_of
    (api_oct_assign_const x (OVFloat (FvalApi.forward_cast Single Double fv)) st)
    (env_update_val ve x (Vsingle f)).
Proof.
  intros signed_of x fv st ve f Hwf Hfv [e [Hmatch Hg]] Hf.
  exists (env_update e x (cval_of_cc_single f)).
  split.
  - intro w. unfold env_update_val, env_update.
    destruct (Z.eqb w x); [reflexivity | exact (Hmatch w)].
  - apply oct_assign_const_sound; [exact Hwf | apply FvalApi.forward_cast_wf; exact Hfv | exact Hg |].
    exact (compcert_float32_to_double_forward_sound fv f Hf).
Qed.

Theorem compcert_val_env_vfloat_eval_cmp_sound :
  forall signed_of c x y st ve (fx fy : Floats.float),
  wf_oct st ->
  gamma_oct_val_env signed_of st ve ->
  ve x = Vfloat fx -> ve y = Vfloat fy ->
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKFloat st = OTrue -> Float.cmp c fx fy = true) /\
  (api_oct_eval_cmp (cc_to_oct_rel c) x y VKFloat st = OFalse -> Float.cmp c fx fy = false).
Proof.
  intros signed_of c x y st ve fx fy Hwf [e [Hmatch Hg]] Hvx Hvy.
  assert (Hex : e x = cval_of_cc_float fx).
  { pose proof (Hmatch x) as Hmx. rewrite Hvx in Hmx. inversion Hmx. reflexivity. }
  assert (Hey : e y = cval_of_cc_float fy).
  { pose proof (Hmatch y) as Hmy. rewrite Hvy in Hmy. inversion Hmy. reflexivity. }
  unfold api_oct_eval_cmp, oct_eval_cmp.
  destruct (itv_find x st) as [[tx | fvx] |] eqn:Hfx;
  destruct (itv_find y st) as [[ty | fvy] |] eqn:Hfy;
    try (split; discriminate).
  rewrite fval_rel_cc_eq.
  destruct Hwf as [_ [_ [_ [Hif _]]]].
  rewrite Forall_forall in Hif.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfx)) as Hwfx; simpl in Hwfx.
  pose proof (Hif _ (itv_find_aux_In _ _ _ Hfy)) as Hwfy; simpl in Hwfy.
  destruct Hg as [_ Hi].
  pose proof (Hi _ _ Hfx) as Hgx; rewrite Hex in Hgx; simpl in Hgx.
  pose proof (Hi _ _ Hfy) as Hgy; rewrite Hey in Hgy; simpl in Hgy.
  pose proof (compcert_float_forward_comp_sound c fvx fvy fx fy Hwfx Hwfy Hgx Hgy)
    as [Ht Hf].
  unfold FvalApi.forward_comp, default_prec, default_emax in Ht, Hf.
  change (prec_of Double) with prec64 in Ht, Hf.
  change (emax_of Double) with emax64 in Ht, Hf.
  destruct (FvalBackward.forward_comp prec64 emax64 (FvalCompCertBridge.cc_to_rel c) fvx fvy);
    simpl; split; try discriminate; intro; [apply Ht | apply Hf]; reflexivity.
Qed.

(** ========================================================================= *)
(** Part 6: CompCert 3.18 [Int]/[Int64] bridge for [OctCexp] overflow guards  *)
(** (ZERO axioms — [Closed under the global context]).                        *)
(** ========================================================================= *)

Theorem compcert_int32_signed_may_overflow_no_wrap : forall is_cast ovf dc v z,
  oct_may_overflow is_cast (OTInt Int.min_signed Int.max_signed ovf dc) v = false ->
  ov_int_contains v z ->
  oct_ctyp_no_wrap is_cast (OTInt Int.min_signed Int.max_signed ovf dc) z ->
  Int.signed (Int.repr z) = z.
Proof.
  intros is_cast ovf dc v z Hno Hv Hnw.
  apply Int.signed_repr.
  eapply oct_may_overflow_sound; [| exact Hno | exact Hv | exact Hnw].
  unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus; simpl; lia.
Qed.

Theorem compcert_int32_unsigned_may_overflow_no_wrap : forall is_cast ovf dc v z,
  oct_may_overflow is_cast (OTInt 0 Int.max_unsigned ovf dc) v = false ->
  ov_int_contains v z ->
  oct_ctyp_no_wrap is_cast (OTInt 0 Int.max_unsigned ovf dc) z ->
  Int.unsigned (Int.repr z) = z.
Proof.
  intros is_cast ovf dc v z Hno Hv Hnw.
  apply Int.unsigned_repr.
  eapply oct_may_overflow_sound; [| exact Hno | exact Hv | exact Hnw].
  unfold Int.max_unsigned, Int.modulus; simpl; lia.
Qed.

Theorem compcert_int64_signed_may_overflow_no_wrap : forall is_cast ovf dc v z,
  oct_may_overflow is_cast (OTInt Int64.min_signed Int64.max_signed ovf dc) v = false ->
  ov_int_contains v z ->
  oct_ctyp_no_wrap is_cast (OTInt Int64.min_signed Int64.max_signed ovf dc) z ->
  Int64.signed (Int64.repr z) = z.
Proof.
  intros is_cast ovf dc v z Hno Hv Hnw.
  apply Int64.signed_repr.
  eapply oct_may_overflow_sound; [| exact Hno | exact Hv | exact Hnw].
  unfold Int64.min_signed, Int64.max_signed, Int64.half_modulus, Int64.modulus; simpl; lia.
Qed.

Theorem compcert_int32_add_cexp_rewrite_sound :
  forall (e : var_id -> Z) (x y : var_id) (ix iy : Int.int) ovx ovy ovf dc,
  e x = Int.signed ix ->
  e y = Int.signed iy ->
  ov_int_contains ovx (Int.signed ix) ->
  ov_int_contains ovy (Int.signed iy) ->
  let ty := OTInt Int.min_signed Int.max_signed ovf dc in
  let ce := OBinop OBPlusA
              (OLval x (ov_singleton_int 0) (Some ovx) ty)
              (OLval y (ov_singleton_int 0) (Some ovy) ty)
              None ty in
  oct_ctyp_no_wrap false ty (Int.signed ix + Int.signed iy) ->
  forall l, In l (api_oct_rewrite_exp ce) ->
    oct_lin_holds e (Int.signed (Int.add ix iy)) l.
Proof.
  intros e x y ix iy ovx ovy ovf dc Hx Hy Hvx Hvy ty ce Hnw l Hin.
  assert (Hsum_range : Int.min_signed <= Int.signed ix + Int.signed iy <= Int.max_signed).
  { unfold api_oct_rewrite_exp, ce, oct_rewrite_exp, oct_binop_arith_op, oct_binop_guard,
           oct_ctyp_is_ptr, oct_cexp_val, ov_apply in Hin.
    destruct (oct_may_overflow false ty (ov_add ovx ovy)) eqn:Eovf; [contradiction |].
    eapply oct_may_overflow_sound; [| exact Eovf | apply ov_int_contains_add; eassumption | exact Hnw].
    unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus; simpl; lia. }
  rewrite Int.add_signed, Int.signed_repr by exact Hsum_range.
  apply (api_oct_rewrite_exp_sound e ce (Int.signed ix + Int.signed iy)); [| exact Hin].
  eapply EBinopArithInt with (op := OpAdd); try reflexivity; try exact Hnw; try exact I.
  - left; split; reflexivity.
  - rewrite <- Hx. replace (e x) with (e x + 0) by lia.
    apply ELvalInt; [apply ov_int_contains_singleton |].
    replace (e x + 0) with (Int.signed ix) by lia. exact Hvx.
  - rewrite <- Hy. replace (e y) with (e y + 0) by lia.
    apply ELvalInt; [apply ov_int_contains_singleton |].
    replace (e y + 0) with (Int.signed iy) by lia. exact Hvy.
Qed.
