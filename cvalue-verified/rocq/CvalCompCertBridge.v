(** Formal bridge anchoring [Cvalue_core] abstract transfer functions directly to
    upstream CompCert 3.18 [compcert.common.Values], [compcert.lib.Integers],
    [compcert.lib.Floats], [compcert.lib.IEEE754_extra], [compcert.common.Memdata],
    and [compcert.common.Memory].

    Zero manual CompCert mirrors: every theorem targets the actual upstream
    [Values.val] and [Val.*] definitions from [coq-compcert.3.18], composing
    [IvalVerified.IvalCompCertBridge] and [FvalVerified.FvalCompCertBridge]
    directly with [CvalSpec], [CvalLattice], [CvalPointerArith], and [IvalUnified]. *)

From Stdlib Require Import ZArith Lia Bool List Eqdep_dec.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN IEEE754.Bits.
From Flocq Require IEEE754.Binary.
From compcert.lib Require Import Coqlib Integers Floats IEEE754_extra.
From compcert.common Require Import Values Memdata Memory.
From IvalVerified Require Import
  IvalSpec IvalLattice IvalArith IvalBitwise IvalBackward IvalCompCertBridge.
From FvalVerified Require Import
  FvalFloat FvalSpec FvalLattice FvalArith FvalBackward FvalCast FvalApi FvalCompCertBridge.
From CvalueVerified Require Import
  CvalTypes IntSet IvalUnified CvalSpec CvalLattice CvalPointerArith.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: Block map, CompCert value concretization, and relation mapping    *)
(** ========================================================================= *)

(** Mapping from CompCert memory blocks to positive [Cvalue_core] base IDs. *)
Definition block_map : Type := Values.block -> base_id.

Definition wf_block_map (bm : block_map) : Prop :=
  (forall b, 0 < bm b) /\
  (forall b1 b2, bm b1 = bm b2 -> b1 = b2).

(** Concrete interpretation of a [cval] at an upstream CompCert [Values.val].
    [signed = true] interprets [Vint]/[Vlong] as signed two's-complement;
    [signed = false] interprets them as unsigned machine integers.
    [Vundef] is excluded (guarded by C99 no-UB preconditions). *)
Definition gamma_cc_val (bm : block_map) (signed : bool) (cv : cval) (v : Values.val) : Prop :=
  match v with
  | Values.Vundef => Logic.False
  | Values.Vint i =>
      gamma_cval cv (CCInt (if signed then Int.signed i else Int.unsigned i))
  | Values.Vlong l =>
      gamma_cval cv (CCInt (if signed then Int64.signed l else Int64.unsigned l))
  | Values.Vfloat f =>
      gamma_cval cv (CCFloat64 (Binary.B2BSN 53 1024 f))
  | Values.Vsingle f =>
      gamma_cval cv (CCFloat32 (Binary.B2BSN 24 128 f))
  | Values.Vptr b ofs =>
      gamma_cval cv (CCPtr (bm b) (Ptrofs.unsigned ofs))
  end.

Definition gamma_cc_val_s (bm : block_map) (cv : cval) (v : Values.val) : Prop :=
  gamma_cc_val bm true cv v.

Definition gamma_cc_val_u (bm : block_map) (cv : cval) (v : Values.val) : Prop :=
  gamma_cc_val bm false cv v.

Definition cc_to_crel (c : Integers.comparison) : crel :=
  match c with
  | Ceq => CEq
  | Cne => CNe
  | Clt => CLt
  | Cle => CLe
  | Cgt => CGt
  | Cge => CGe
  end.

Lemma cc_to_crel_ival : forall c,
  crel_to_ival (cc_to_crel c) = IvalCompCertBridge.cc_to_rel c.
Proof. intros []; reflexivity. Qed.

Lemma cc_to_crel_fval : forall c,
  crel_to_fval (cc_to_crel c) = FvalCompCertBridge.cc_to_rel c.
Proof. intros []; reflexivity. Qed.

Lemma eval_crel_int_cmp : forall c (x y : Int.int),
  eval_crel (cc_to_crel c) (Int.signed x) (Int.signed y) <->
  Int.cmp c x y = true.
Proof.
  intros [] x y; unfold eval_crel, cc_to_crel, crel_to_ival, IvalSpec.eval_rel,
    Int.cmp, Int.lt; simpl.
  - unfold Int.eq. destruct (zeq (Int.unsigned x) (Int.unsigned y)) as [Heq | Hne]; simpl.
    + split; [intros _; reflexivity | intros _; unfold Int.signed; rewrite Heq; reflexivity].
    + split; [intro H; exfalso; apply Hne;
              unfold Int.signed in H;
              pose proof (Int.unsigned_range x); pose proof (Int.unsigned_range y);
              destruct (zlt (Int.unsigned x) Int.half_modulus);
              destruct (zlt (Int.unsigned y) Int.half_modulus); lia
            | discriminate].
  - unfold Int.eq. destruct (zeq (Int.unsigned x) (Int.unsigned y)) as [Heq | Hne]; simpl.
    + split; [intro H; exfalso; apply H; unfold Int.signed; rewrite Heq; reflexivity | discriminate].
    + split; [intros _; reflexivity | intros _ Heq].
      apply Hne.
      unfold Int.signed in Heq.
      pose proof (Int.unsigned_range x); pose proof (Int.unsigned_range y).
      destruct (zlt (Int.unsigned x) Int.half_modulus);
      destruct (zlt (Int.unsigned y) Int.half_modulus); lia.
  - destruct (zlt (Int.signed x) (Int.signed y)); split; intro H; try lia; try discriminate; reflexivity.
  - destruct (zlt (Int.signed y) (Int.signed x)); simpl; split; intro H; try lia; try discriminate; reflexivity.
  - destruct (zlt (Int.signed y) (Int.signed x)); split; intro H; try lia; try discriminate; reflexivity.
  - destruct (zlt (Int.signed x) (Int.signed y)); simpl; split; intro H; try lia; try discriminate; reflexivity.
Qed.

Lemma eval_crel_int_cmpu : forall c (x y : Int.int),
  eval_crel (cc_to_crel c) (Int.unsigned x) (Int.unsigned y) <->
  Int.cmpu c x y = true.
Proof.
  intros [] x y; unfold eval_crel, cc_to_crel, crel_to_ival, IvalSpec.eval_rel,
    Int.cmpu, Int.ltu, Int.eq; simpl;
    try (destruct (zeq (Int.unsigned x) (Int.unsigned y)); simpl; split; intro H; try lia; try discriminate; reflexivity);
    try (destruct (zlt (Int.unsigned x) (Int.unsigned y)); simpl; split; intro H; try lia; try discriminate; reflexivity);
    try (destruct (zlt (Int.unsigned y) (Int.unsigned x)); simpl; split; intro H; try lia; try discriminate; reflexivity).
Qed.

Lemma eval_crel_ptrofs_cmpu : forall c (x y : ptrofs),
  eval_crel (cc_to_crel c) (Ptrofs.unsigned x) (Ptrofs.unsigned y) <->
  Ptrofs.cmpu c x y = true.
Proof.
  intros [] x y; unfold eval_crel, cc_to_crel, crel_to_ival, IvalSpec.eval_rel,
    Ptrofs.cmpu, Ptrofs.ltu, Ptrofs.eq; simpl;
    try (destruct (zeq (Ptrofs.unsigned x) (Ptrofs.unsigned y)); simpl; split; intro H; try lia; try discriminate; reflexivity);
    try (destruct (zlt (Ptrofs.unsigned x) (Ptrofs.unsigned y)); simpl; split; intro H; try lia; try discriminate; reflexivity);
    try (destruct (zlt (Ptrofs.unsigned y) (Ptrofs.unsigned x)); simpl; split; intro H; try lia; try discriminate; reflexivity).
Qed.

(** ========================================================================= *)
(** Part 2: Integer & pointer arithmetic: Val.add / Val.addl / Val.sub / subl *)
(** ========================================================================= *)

(** Helper: wrap integer cval to 32-bit or 64-bit CompCert representation. *)
Lemma int_unsigned_repr_z_cast : forall z,
  Int.unsigned (Int.repr z) = IvalSpec.z_cast 32 false z.
Proof. exact IvalCompCertBridge.compcert_int_unsigned_repr_eq_z_cast. Qed.

Lemma int_signed_repr_z_cast : forall z,
  Int.signed (Int.repr z) = IvalSpec.z_cast 32 true z.
Proof. exact IvalCompCertBridge.compcert_int_signed_repr_eq_z_cast. Qed.

Lemma int64_unsigned_repr_z_cast : forall z,
  Int64.unsigned (Int64.repr z) = IvalSpec.z_cast 64 false z.
Proof. exact IvalCompCertBridge.int64_unsigned_repr_eq_z_cast. Qed.

Lemma int64_signed_repr_z_cast : forall z,
  Int64.signed (Int64.repr z) = IvalSpec.z_cast 64 true z.
Proof. exact IvalCompCertBridge.int64_signed_repr_eq_z_cast. Qed.

(** 2A. Val.add: int + int (unsigned wrap & signed no-overflow) and ptr + int *)

Theorem compcert_val_add_int_unsigned_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  gamma_cc_val_u bm (cv_cast_int_to_int 32 false (cv_add_untyped 1 v1 v2))
                    (Val.add (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *. unfold Int.add.
  rewrite int_unsigned_repr_z_cast.
  apply (cv_cast_int_to_int_sound_int sc 32 false); [apply cv_add_untyped_wf; assumption | lia |].
  replace (Int.unsigned x + Int.unsigned y) with (Int.unsigned x + 1 * Int.unsigned y) by lia.
  apply (cv_add_untyped_sound_int sc 1); assumption.
Qed.

Theorem compcert_val_add_int_signed_no_overflow_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  Int.min_signed <= Int.signed x + Int.signed y <= Int.max_signed ->
  gamma_cc_val_s bm (cv_add_untyped 1 v1 v2) (Val.add (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2 Hrng.
  simpl in *.
  rewrite Int.add_signed, Int.signed_repr by exact Hrng.
  replace (Int.signed x + Int.signed y) with (Int.signed x + 1 * Int.signed y) by lia.
  apply (cv_add_untyped_sound_int sc 1); assumption.
Qed.

Theorem compcert_val_add_ptr_int_unsigned_sound : forall sc bm v1 v2 b (ofs : ptrofs) (i : Int.int),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vptr b ofs) ->
  gamma_cc_val_u bm v2 (Vint i) ->
  0 <= Ptrofs.unsigned ofs + Int.unsigned i <= Ptrofs.max_unsigned ->
  gamma_cc_val_u bm (cv_add_untyped 1 v1 v2)
                    (Val.addl (Vptr b ofs) (Val.longofintu (Vint i))).
Proof.
  intros sc bm v1 v2 b ofs i Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_u, gamma_cc_val in *. simpl in *. rewrite Hptr. simpl.
  unfold Ptrofs.add, Ptrofs.of_int64.
  rewrite (Int64.unsigned_repr (Int.unsigned i))
    by (pose proof (Int.unsigned_range i); change Int.modulus with 4294967296 in *;
        change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite (Ptrofs.unsigned_repr (Int.unsigned i))
    by (pose proof (Int.unsigned_range i); unfold Ptrofs.max_unsigned;
        pose proof (Ptrofs.modulus_eq64 Hptr);
        change Int.modulus with 4294967296 in *;
        change Int64.modulus with 18446744073709551616 in *; lia).
  rewrite Ptrofs.unsigned_repr by exact Hrng.
  replace (Ptrofs.unsigned ofs + Int.unsigned i) with (Ptrofs.unsigned ofs + 1 * Int.unsigned i) by lia.
  apply (cv_add_untyped_sound_ptr_int sc 1); assumption.
Qed.

Theorem compcert_val_add_ptr_int_signed_sound : forall sc bm v1 v2 b (ofs : ptrofs) (i : Int.int),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vptr b ofs) ->
  gamma_cc_val_s bm v2 (Vint i) ->
  0 <= Ptrofs.unsigned ofs + Int.signed i <= Ptrofs.max_unsigned ->
  gamma_cc_val_s bm (cv_add_untyped 1 v1 v2)
                    (Val.addl (Vptr b ofs) (Val.longofint (Vint i))).
Proof.
  intros sc bm v1 v2 b ofs i Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_s, gamma_cc_val in *. simpl in *. rewrite Hptr. simpl.
  replace (Ptrofs.add ofs (Ptrofs.of_int64 (Int64.repr (Int.signed i))))
    with (Ptrofs.repr (Ptrofs.unsigned ofs + Int.signed i)).
  - rewrite Ptrofs.unsigned_repr by exact Hrng.
    replace (Ptrofs.unsigned ofs + Int.signed i) with (Ptrofs.unsigned ofs + 1 * Int.signed i) by lia.
    apply (cv_add_untyped_sound_ptr_int sc 1); assumption.
  - unfold Ptrofs.add, Ptrofs.of_int64.
    apply Ptrofs.eqm_samerepr.
    apply Ptrofs.eqm_add; [apply Ptrofs.eqm_refl |].
    eapply Ptrofs.eqm_trans; [| apply Ptrofs.eqm_unsigned_repr].
    unfold Ptrofs.eqm. rewrite (Ptrofs.modulus_eq64 Hptr).
    apply Int64.eqm_unsigned_repr.
Qed.

Theorem compcert_val_add_int_ptr_unsigned_sound : forall sc bm v1 v2 (i : Int.int) b (ofs : ptrofs),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint i) ->
  gamma_cc_val_u bm v2 (Vptr b ofs) ->
  0 <= Int.unsigned i + Ptrofs.unsigned ofs <= Ptrofs.max_unsigned ->
  gamma_cc_val_u bm (cv_add_untyped 1 v1 v2)
                    (Val.addl (Val.longofintu (Vint i)) (Vptr b ofs)).
Proof.
  intros sc bm v1 v2 i b ofs Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_u, gamma_cc_val in *. simpl in *. rewrite Hptr. simpl.
  unfold Ptrofs.add, Ptrofs.of_int64.
  rewrite (Int64.unsigned_repr (Int.unsigned i))
    by (pose proof (Int.unsigned_range i); change Int.modulus with 4294967296 in *;
        change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite (Ptrofs.unsigned_repr (Int.unsigned i))
    by (pose proof (Int.unsigned_range i); unfold Ptrofs.max_unsigned;
        pose proof (Ptrofs.modulus_eq64 Hptr);
        change Int.modulus with 4294967296 in *;
        change Int64.modulus with 18446744073709551616 in *; lia).
  rewrite Ptrofs.unsigned_repr by lia.
  replace (Ptrofs.unsigned ofs + Int.unsigned i) with (Int.unsigned i + Ptrofs.unsigned ofs) by lia.
  apply (cv_add_untyped_sound_int_ptr sc); assumption.
Qed.

(** 2B. Val.addl: int64 + int64 and 64-bit ptr + int64 *)

Theorem compcert_val_addl_long_unsigned_sound : forall sc bm v1 v2 (x y : Int64.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vlong x) ->
  gamma_cc_val_u bm v2 (Vlong y) ->
  gamma_cc_val_u bm (cv_cast_int_to_int 64 false (cv_add_untyped 1 v1 v2))
                    (Val.addl (Vlong x) (Vlong y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *. unfold Int64.add.
  rewrite int64_unsigned_repr_z_cast.
  apply (cv_cast_int_to_int_sound_int sc 64 false); [apply cv_add_untyped_wf; assumption | lia |].
  replace (Int64.unsigned x + Int64.unsigned y) with (Int64.unsigned x + 1 * Int64.unsigned y) by lia.
  apply (cv_add_untyped_sound_int sc 1); assumption.
Qed.

Theorem compcert_val_addl_long_signed_no_overflow_sound : forall sc bm v1 v2 (x y : Int64.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vlong x) ->
  gamma_cc_val_s bm v2 (Vlong y) ->
  Int64.min_signed <= Int64.signed x + Int64.signed y <= Int64.max_signed ->
  gamma_cc_val_s bm (cv_add_untyped 1 v1 v2) (Val.addl (Vlong x) (Vlong y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2 Hrng.
  simpl in *.
  rewrite Int64.add_signed, Int64.signed_repr by exact Hrng.
  replace (Int64.signed x + Int64.signed y) with (Int64.signed x + 1 * Int64.signed y) by lia.
  apply (cv_add_untyped_sound_int sc 1); assumption.
Qed.

Theorem compcert_val_addl_ptr_long_unsigned_sound : forall sc bm v1 v2 b (ofs : ptrofs) (l : Int64.int),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vptr b ofs) ->
  gamma_cc_val_u bm v2 (Vlong l) ->
  0 <= Ptrofs.unsigned ofs + Int64.unsigned l <= Ptrofs.max_unsigned ->
  gamma_cc_val_u bm (cv_add_untyped 1 v1 v2) (Val.addl (Vptr b ofs) (Vlong l)).
Proof.
  intros sc bm v1 v2 b ofs l Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_u, gamma_cc_val in *. simpl in *. rewrite Hptr. simpl.
  unfold Ptrofs.add, Ptrofs.of_int64.
  rewrite (Ptrofs.unsigned_repr (Int64.unsigned l)) by (pose proof (Int64.unsigned_range l); unfold Ptrofs.max_unsigned;
    pose proof (Ptrofs.modulus_eq64 Hptr); change Int64.modulus with 18446744073709551616 in *; lia).
  rewrite Ptrofs.unsigned_repr by exact Hrng.
  replace (Ptrofs.unsigned ofs + Int64.unsigned l) with (Ptrofs.unsigned ofs + 1 * Int64.unsigned l) by lia.
  apply (cv_add_untyped_sound_ptr_int sc 1); assumption.
Qed.

Theorem compcert_val_addl_ptr_long_signed_sound : forall sc bm v1 v2 b (ofs : ptrofs) (l : Int64.int),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vptr b ofs) ->
  gamma_cc_val_s bm v2 (Vlong l) ->
  0 <= Ptrofs.unsigned ofs + Int64.signed l <= Ptrofs.max_unsigned ->
  gamma_cc_val_s bm (cv_add_untyped 1 v1 v2) (Val.addl (Vptr b ofs) (Vlong l)).
Proof.
  intros sc bm v1 v2 b ofs l Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_s, gamma_cc_val in *. simpl in *. rewrite Hptr. simpl.
  replace (Ptrofs.add ofs (Ptrofs.of_int64 l))
    with (Ptrofs.repr (Ptrofs.unsigned ofs + Int64.signed l)).
  - rewrite Ptrofs.unsigned_repr by exact Hrng.
    replace (Ptrofs.unsigned ofs + Int64.signed l) with (Ptrofs.unsigned ofs + 1 * Int64.signed l) by lia.
    apply (cv_add_untyped_sound_ptr_int sc 1); assumption.
  - unfold Ptrofs.add, Ptrofs.of_int64.
    apply Ptrofs.eqm_samerepr.
    apply Ptrofs.eqm_add; [apply Ptrofs.eqm_refl |].
    eapply Ptrofs.eqm_trans; [| apply Ptrofs.eqm_unsigned_repr].
    unfold Ptrofs.eqm. rewrite (Ptrofs.modulus_eq64 Hptr).
    apply Int64.eqm_signed_unsigned.
Qed.

Theorem compcert_val_addl_long_ptr_unsigned_sound : forall sc bm v1 v2 (l : Int64.int) b (ofs : ptrofs),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vlong l) ->
  gamma_cc_val_u bm v2 (Vptr b ofs) ->
  0 <= Int64.unsigned l + Ptrofs.unsigned ofs <= Ptrofs.max_unsigned ->
  gamma_cc_val_u bm (cv_add_untyped 1 v1 v2) (Val.addl (Vlong l) (Vptr b ofs)).
Proof.
  intros sc bm v1 v2 l b ofs Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_u, gamma_cc_val in *. simpl in *. rewrite Hptr. simpl.
  unfold Ptrofs.add, Ptrofs.of_int64.
  rewrite (Ptrofs.unsigned_repr (Int64.unsigned l))
    by (pose proof (Int64.unsigned_range l); unfold Ptrofs.max_unsigned;
        pose proof (Ptrofs.modulus_eq64 Hptr);
        change Int64.modulus with 18446744073709551616 in *; lia).
  rewrite Ptrofs.unsigned_repr by lia.
  replace (Ptrofs.unsigned ofs + Int64.unsigned l) with (Int64.unsigned l + Ptrofs.unsigned ofs) by lia.
  apply (cv_add_untyped_sound_int_ptr sc); assumption.
Qed.

(** 2C. Val.sub / Val.subl: int-int, ptr-int, same-block ptr-ptr *)

Theorem compcert_val_sub_int_unsigned_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  gamma_cc_val_u bm (cv_cast_int_to_int 32 false (cv_sub_untyped_pointwise 1 v1 v2))
                    (Val.sub (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *. unfold Int.sub.
  rewrite int_unsigned_repr_z_cast.
  apply (cv_cast_int_to_int_sound_int sc 32 false); [apply cv_sub_untyped_pointwise_wf; assumption | lia |].
  rewrite <- (Z.quot_1_r (Int.unsigned x - Int.unsigned y)).
  apply (cv_sub_untyped_pointwise_sound_int sc 1); try assumption; lia.
Qed.

Theorem compcert_val_sub_int_signed_no_overflow_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  Int.min_signed <= Int.signed x - Int.signed y <= Int.max_signed ->
  gamma_cc_val_s bm (cv_sub_untyped_pointwise 1 v1 v2) (Val.sub (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2 Hrng.
  simpl in *.
  rewrite Int.sub_signed, Int.signed_repr by exact Hrng.
  rewrite <- (Z.quot_1_r (Int.signed x - Int.signed y)).
  apply (cv_sub_untyped_pointwise_sound_int sc 1); try assumption; lia.
Qed.

Theorem compcert_val_sub_ptr_int_unsigned_sound : forall sc bm v1 v2 b (ofs : ptrofs) (i : Int.int),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vptr b ofs) ->
  gamma_cc_val_u bm v2 (Vint i) ->
  0 <= Ptrofs.unsigned ofs - Int.unsigned i <= Ptrofs.max_unsigned ->
  gamma_cc_val_u bm (cv_sub_untyped_pointwise 1 v1 v2)
                    (Val.subl (Vptr b ofs) (Val.longofintu (Vint i))).
Proof.
  intros sc bm v1 v2 b ofs i Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_u, gamma_cc_val in *. simpl in *. rewrite Hptr. simpl.
  unfold Ptrofs.sub, Ptrofs.of_int64.
  rewrite (Int64.unsigned_repr (Int.unsigned i))
    by (pose proof (Int.unsigned_range i); change Int.modulus with 4294967296 in *;
        change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite (Ptrofs.unsigned_repr (Int.unsigned i))
    by (pose proof (Int.unsigned_range i); unfold Ptrofs.max_unsigned;
        pose proof (Ptrofs.modulus_eq64 Hptr);
        change Int.modulus with 4294967296 in *;
        change Int64.modulus with 18446744073709551616 in *; lia).
  rewrite Ptrofs.unsigned_repr by exact Hrng.
  replace (Ptrofs.unsigned ofs - Int.unsigned i) with (Ptrofs.unsigned ofs - 1 * Int.unsigned i) by lia.
  apply (cv_sub_untyped_pointwise_sound_ptr_int sc 1); try assumption; lia.
Qed.

Theorem compcert_val_sub_same_ptr_signed_sound : forall sc bm v1 v2 b (o1 o2 : ptrofs),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vptr b o1) ->
  gamma_cc_val_s bm v2 (Vptr b o2) ->
  Int.min_signed <= Ptrofs.unsigned o1 - Ptrofs.unsigned o2 <= Int.max_signed ->
  gamma_cc_val_s bm (cv_sub_untyped_pointwise 1 v1 v2)
                    (Val.loword (Val.subl (Vptr b o1) (Vptr b o2))).
Proof.
  intros sc bm v1 v2 b o1 o2 Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_s, gamma_cc_val in *. simpl in *. rewrite Hptr, dec_eq_true. simpl.
  unfold Int64.loword, Ptrofs.to_int64, Ptrofs.sub.
  replace (Int.repr (Int64.unsigned (Int64.repr (Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned o1 - Ptrofs.unsigned o2))))))
    with (Int.repr (Ptrofs.unsigned o1 - Ptrofs.unsigned o2)).
  - rewrite Int.signed_repr by exact Hrng.
    rewrite <- (Z.quot_1_r (Ptrofs.unsigned o1 - Ptrofs.unsigned o2)).
    apply (cv_sub_untyped_pointwise_sound_same_ptr sc 1 v1 v2 (bm b)); try assumption; lia.
  - apply Int.eqm_samerepr.
    assert (H64 : Int64.eqm (Ptrofs.unsigned o1 - Ptrofs.unsigned o2)
                            (Int64.unsigned (Int64.repr (Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned o1 - Ptrofs.unsigned o2)))))).
    { eapply Int64.eqm_trans; [| apply Int64.eqm_unsigned_repr].
      pose proof (Ptrofs.eqm_unsigned_repr (Ptrofs.unsigned o1 - Ptrofs.unsigned o2)) as Heqm.
      unfold Ptrofs.eqm in Heqm. rewrite (Ptrofs.modulus_eq64 Hptr) in Heqm. exact Heqm. }
    unfold Int64.eqm, Int.eqm in *.
    destruct H64 as [k Hk].
    exists (k * 4294967296).
    change Int64.modulus with (4294967296 * Int.modulus) in Hk. lia.
Qed.

Theorem compcert_val_subl_long_unsigned_sound : forall sc bm v1 v2 (x y : Int64.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vlong x) ->
  gamma_cc_val_u bm v2 (Vlong y) ->
  gamma_cc_val_u bm (cv_cast_int_to_int 64 false (cv_sub_untyped_pointwise 1 v1 v2))
                    (Val.subl (Vlong x) (Vlong y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *. unfold Int64.sub.
  rewrite int64_unsigned_repr_z_cast.
  apply (cv_cast_int_to_int_sound_int sc 64 false); [apply cv_sub_untyped_pointwise_wf; assumption | lia |].
  rewrite <- (Z.quot_1_r (Int64.unsigned x - Int64.unsigned y)).
  apply (cv_sub_untyped_pointwise_sound_int sc 1); try assumption; lia.
Qed.

Theorem compcert_val_subl_long_signed_no_overflow_sound : forall sc bm v1 v2 (x y : Int64.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vlong x) ->
  gamma_cc_val_s bm v2 (Vlong y) ->
  Int64.min_signed <= Int64.signed x - Int64.signed y <= Int64.max_signed ->
  gamma_cc_val_s bm (cv_sub_untyped_pointwise 1 v1 v2) (Val.subl (Vlong x) (Vlong y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2 Hrng.
  simpl in *.
  rewrite Int64.sub_signed, Int64.signed_repr by exact Hrng.
  rewrite <- (Z.quot_1_r (Int64.signed x - Int64.signed y)).
  apply (cv_sub_untyped_pointwise_sound_int sc 1); try assumption; lia.
Qed.

Theorem compcert_val_subl_ptr_long_unsigned_sound : forall sc bm v1 v2 b (ofs : ptrofs) (l : Int64.int),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vptr b ofs) ->
  gamma_cc_val_u bm v2 (Vlong l) ->
  0 <= Ptrofs.unsigned ofs - Int64.unsigned l <= Ptrofs.max_unsigned ->
  gamma_cc_val_u bm (cv_sub_untyped_pointwise 1 v1 v2) (Val.subl (Vptr b ofs) (Vlong l)).
Proof.
  intros sc bm v1 v2 b ofs l Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_u, gamma_cc_val in *. simpl in *. rewrite Hptr. simpl.
  unfold Ptrofs.sub, Ptrofs.of_int64.
  rewrite (Ptrofs.unsigned_repr (Int64.unsigned l)) by (pose proof (Int64.unsigned_range l); unfold Ptrofs.max_unsigned;
    pose proof (Ptrofs.modulus_eq64 Hptr); change Int64.modulus with 18446744073709551616 in *; lia).
  rewrite Ptrofs.unsigned_repr by exact Hrng.
  replace (Ptrofs.unsigned ofs - Int64.unsigned l) with (Ptrofs.unsigned ofs - 1 * Int64.unsigned l) by lia.
  apply (cv_sub_untyped_pointwise_sound_ptr_int sc 1); try assumption; lia.
Qed.

Theorem compcert_val_subl_same_ptr_signed_sound : forall sc bm v1 v2 b (o1 o2 : ptrofs),
  Archi.ptr64 = true ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vptr b o1) ->
  gamma_cc_val_s bm v2 (Vptr b o2) ->
  Int64.min_signed <= Ptrofs.unsigned o1 - Ptrofs.unsigned o2 <= Int64.max_signed ->
  gamma_cc_val_s bm (cv_sub_untyped_pointwise 1 v1 v2) (Val.subl (Vptr b o1) (Vptr b o2)).
Proof.
  intros sc bm v1 v2 b o1 o2 Hptr H1 H2 Hg1 Hg2 Hrng.
  unfold gamma_cc_val_s, gamma_cc_val in *. simpl in *. rewrite Hptr, dec_eq_true. simpl.
  unfold Ptrofs.to_int64, Ptrofs.sub.
  replace (Int64.repr (Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned o1 - Ptrofs.unsigned o2))))
    with (Int64.repr (Ptrofs.unsigned o1 - Ptrofs.unsigned o2)).
  - rewrite Int64.signed_repr by exact Hrng.
    rewrite <- (Z.quot_1_r (Ptrofs.unsigned o1 - Ptrofs.unsigned o2)).
    apply (cv_sub_untyped_pointwise_sound_same_ptr sc 1 v1 v2 (bm b)); try assumption; lia.
  - apply Int64.eqm_samerepr.
    pose proof (Ptrofs.eqm_unsigned_repr (Ptrofs.unsigned o1 - Ptrofs.unsigned o2)) as Heqm.
    unfold Ptrofs.eqm in Heqm. rewrite (Ptrofs.modulus_eq64 Hptr) in Heqm.
    exact Heqm.
Qed.

(** ========================================================================= *)
(** Part 3: Val.mul / Val.divs / Val.divu / Val.mods / Val.modu               *)
(** ========================================================================= *)

Theorem compcert_val_mul_unsigned_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  gamma_cc_val_u bm (cv_cast_int_to_int 32 false (cv_mul v1 v2))
                    (Val.mul (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *. unfold Int.mul.
  rewrite int_unsigned_repr_z_cast.
  apply (cv_cast_int_to_int_sound_int sc 32 false); [apply cv_mul_wf; assumption | lia |].
  apply (cv_mul_sound_int sc); assumption.
Qed.

Theorem compcert_val_mul_signed_no_overflow_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  Int.min_signed <= Int.signed x * Int.signed y <= Int.max_signed ->
  gamma_cc_val_s bm (cv_mul v1 v2) (Val.mul (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2 Hrng.
  simpl in *.
  rewrite Int.mul_signed, Int.signed_repr by exact Hrng.
  apply (cv_mul_sound_int sc); assumption.
Qed.

Theorem compcert_val_divs_sound : forall sc bm v1 v2 (x y : Int.int) vres,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  Val.divs (Vint x) (Vint y) = Some vres ->
  gamma_cc_val_s bm (cv_div v1 v2) vres.
Proof.
  intros sc bm v1 v2 x y vres H1 H2 Hg1 Hg2 Hdiv.
  simpl in *.
  destruct (Int.eq y Int.zero || Int.eq x (Int.repr Int.min_signed) && Int.eq y Int.mone) eqn:Eub;
    [discriminate |].
  inversion Hdiv; subst vres. simpl.
  rewrite orb_false_iff, andb_false_iff in Eub.
  destruct Eub as [Hy0 Hmin].
  assert (Hy_nz : Int.signed y <> 0).
  { intro Hz. apply (f_equal Int.repr) in Hz. rewrite Int.repr_signed in Hz.
    change (Int.repr 0) with Int.zero in Hz. subst y. rewrite Int.eq_true in Hy0. discriminate. }
  assert (Hno_ovf : ~ (Int.signed x = Int.min_signed /\ Int.signed y = -1)).
  { intros [Hx Hy].
    assert (Hx_eq : x = Int.repr Int.min_signed) by (rewrite <- (Int.repr_signed x), Hx; reflexivity).
    assert (Hy_eq : y = Int.mone) by (rewrite <- (Int.repr_signed y), Hy; reflexivity).
    subst x y. rewrite !Int.eq_true in Hmin. destruct Hmin; discriminate. }
  unfold Int.divs.
  rewrite Int.signed_repr.
  - apply (cv_div_sound_int sc); assumption.
  - pose proof (Int.signed_range x) as Hxr.
    pose proof (Int.signed_range y) as Hyr.
    apply IvalCompCertBridge.signed_quot_no_overflow;
      change Int.min_signed with (- Int.half_modulus) in *;
      change Int.max_signed with (Int.half_modulus - 1) in *;
      change Int.half_modulus with 2147483648 in *; lia.
Qed.

Theorem compcert_val_divu_sound : forall sc bm v1 v2 (x y : Int.int) vres,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  Val.divu (Vint x) (Vint y) = Some vres ->
  gamma_cc_val_u bm (cv_div v1 v2) vres.
Proof.
  intros sc bm v1 v2 x y vres H1 H2 Hg1 Hg2 Hdiv.
  simpl in *.
  destruct (Int.eq y Int.zero) eqn:Hy0; [discriminate |].
  inversion Hdiv; subst vres. simpl.
  assert (Hy_nz : Int.unsigned y <> 0).
  { intro Hz. apply (f_equal Int.repr) in Hz. rewrite Int.repr_unsigned in Hz.
    change (Int.repr 0) with Int.zero in Hz. subst y. rewrite Int.eq_true in Hy0. discriminate. }
  unfold Int.divu.
  pose proof (Int.unsigned_range x) as Hxr.
  pose proof (Int.unsigned_range y) as Hyr.
  rewrite <- Z.quot_div_nonneg by lia.
  rewrite Int.unsigned_repr.
  - apply (cv_div_sound_int sc); assumption.
  - rewrite Z.quot_div_nonneg by lia.
    apply IvalCompCertBridge.unsigned_div_range;
      unfold Int.max_unsigned in *; lia.
Qed.

Theorem compcert_val_mods_sound : forall sc bm v1 v2 (x y : Int.int) vres,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  Val.mods (Vint x) (Vint y) = Some vres ->
  gamma_cc_val_s bm (cv_c_rem v1 v2) vres.
Proof.
  intros sc bm v1 v2 x y vres H1 H2 Hg1 Hg2 Hmod.
  simpl in *.
  destruct (Int.eq y Int.zero || Int.eq x (Int.repr Int.min_signed) && Int.eq y Int.mone) eqn:Eub;
    [discriminate |].
  inversion Hmod; subst vres. simpl.
  rewrite orb_false_iff, andb_false_iff in Eub.
  destruct Eub as [Hy0 _].
  assert (Hy_nz : Int.signed y <> 0).
  { intro Hz. apply (f_equal Int.repr) in Hz. rewrite Int.repr_signed in Hz.
    change (Int.repr 0) with Int.zero in Hz. subst y. rewrite Int.eq_true in Hy0. discriminate. }
  unfold Int.mods.
  rewrite Int.signed_repr.
  - apply (cv_c_rem_sound_int sc); assumption.
  - pose proof (Int.signed_range x) as Hxr.
    pose proof (Int.signed_range y) as Hyr.
    pose proof (Z.rem_bound_abs (Int.signed x) (Int.signed y) Hy_nz) as Hrb.
    assert (Habs_x : Z.abs (Int.signed x) <= Int.half_modulus).
    { change Int.min_signed with (- Int.half_modulus) in Hxr.
      change Int.max_signed with (Int.half_modulus - 1) in Hxr.
      lia. }
    assert (Habs_y : Z.abs (Int.signed y) <= Int.half_modulus).
    { change Int.min_signed with (- Int.half_modulus) in Hyr.
      change Int.max_signed with (Int.half_modulus - 1) in Hyr.
      lia. }
    change Int.min_signed with (- Int.half_modulus).
    change Int.max_signed with (Int.half_modulus - 1).
    lia.
Qed.

Theorem compcert_val_modu_sound : forall sc bm v1 v2 (x y : Int.int) vres,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  Val.modu (Vint x) (Vint y) = Some vres ->
  gamma_cc_val_u bm (cv_c_rem v1 v2) vres.
Proof.
  intros sc bm v1 v2 x y vres H1 H2 Hg1 Hg2 Hmod.
  simpl in *.
  destruct (Int.eq y Int.zero) eqn:Hy0; [discriminate |].
  inversion Hmod; subst vres. simpl.
  assert (Hy_nz : Int.unsigned y <> 0).
  { intro Hz. apply (f_equal Int.repr) in Hz. rewrite Int.repr_unsigned in Hz.
    change (Int.repr 0) with Int.zero in Hz. subst y. rewrite Int.eq_true in Hy0. discriminate. }
  unfold Int.modu.
  pose proof (Int.unsigned_range x) as Hxr.
  pose proof (Int.unsigned_range y) as Hyr.
  rewrite <- Z.rem_mod_nonneg by lia.
  rewrite Int.unsigned_repr.
  - apply (cv_c_rem_sound_int sc); assumption.
  - rewrite Z.rem_mod_nonneg by lia.
    pose proof (Z.mod_pos_bound (Int.unsigned x) (Int.unsigned y) (ltac:(lia))).
    unfold Int.max_unsigned in *; lia.
Qed.

(** ========================================================================= *)
(** Part 4: Shifts (Val.shl / Val.shr / Val.shru)                             *)
(** ========================================================================= *)

Theorem compcert_val_shl_unsigned_sound : forall sc bm v1 v2 (x s : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint s) ->
  Int.ltu s Int.iwordsize = true ->
  gamma_cc_val_u bm (cv_cast_int_to_int 32 false (cv_shift_left v1 v2))
                    (Val.shl (Vint x) (Vint s)).
Proof.
  intros sc bm v1 v2 x s H1 H2 Hg1 Hg2 Hlt.
  simpl in *. rewrite Hlt. simpl.
  unfold Int.shl.
  rewrite int_unsigned_repr_z_cast.
  apply (cv_cast_int_to_int_sound_int sc 32 false); [apply cv_shift_left_wf; assumption | lia |].
  apply (cv_shift_left_sound_int sc); try assumption.
  pose proof (Int.unsigned_range s). lia.
Qed.

Theorem compcert_val_shl_signed_no_overflow_sound : forall sc bm v1 v2 (x s : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint s) ->
  Int.ltu s Int.iwordsize = true ->
  Int.min_signed <= Z.shiftl (Int.signed x) (Int.signed s) <= Int.max_signed ->
  gamma_cc_val_s bm (cv_shift_left v1 v2) (Val.shl (Vint x) (Vint s)).
Proof.
  intros sc bm v1 v2 x s H1 H2 Hg1 Hg2 Hlt Hrng.
  simpl in *. rewrite Hlt. simpl.
  assert (Hs_lt : Int.unsigned s < 32).
  { unfold Int.ltu in Hlt. destruct (zlt (Int.unsigned s) (Int.unsigned Int.iwordsize)); [| discriminate].
    change (Int.unsigned Int.iwordsize) with 32 in l. exact l. }
  assert (Hs_eq : Int.signed s = Int.unsigned s).
  { apply Int.signed_eq_unsigned. pose proof (Int.unsigned_range s).
    change Int.max_signed with 2147483647. lia. }
  replace (Int.shl x s) with (Int.repr (Z.shiftl (Int.signed x) (Int.signed s))).
  - rewrite Int.signed_repr by exact Hrng.
    apply (cv_shift_left_sound_int sc); try assumption.
    pose proof (Int.unsigned_range s). lia.
  - unfold Int.shl. rewrite Hs_eq.
    apply Int.eqm_samerepr.
    rewrite !Z.shiftl_mul_pow2 by (pose proof (Int.unsigned_range s); lia).
    apply Int.eqm_mult; [apply Int.eqm_signed_unsigned | apply Int.eqm_refl].
Qed.

Theorem compcert_val_shr_sound : forall sc bm v1 v2 (x s : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint s) ->
  Int.ltu s Int.iwordsize = true ->
  gamma_cc_val_s bm (cv_shift_right v1 v2) (Val.shr (Vint x) (Vint s)).
Proof.
  intros sc bm v1 v2 x s H1 H2 Hg1 Hg2 Hlt.
  simpl in *. rewrite Hlt. simpl.
  assert (Hs_lt : Int.unsigned s < 32).
  { unfold Int.ltu in Hlt. destruct (zlt (Int.unsigned s) (Int.unsigned Int.iwordsize)); [| discriminate].
    change (Int.unsigned Int.iwordsize) with 32 in l. exact l. }
  assert (Hs_eq : Int.signed s = Int.unsigned s).
  { apply Int.signed_eq_unsigned. pose proof (Int.unsigned_range s).
    change Int.max_signed with 2147483647. lia. }
  unfold Int.shr. rewrite <- Hs_eq.
  rewrite Int.signed_repr.
  - apply (cv_shift_right_sound_int sc); try assumption.
    pose proof (Int.unsigned_range s). lia.
  - pose proof (Int.signed_range x) as Hxr.
    pose proof (Int.unsigned_range s) as Hsr.
    apply IvalCompCertBridge.z_shr_range;
      change Int.min_signed with (- Int.half_modulus) in *;
      change Int.max_signed with (Int.half_modulus - 1) in *;
      change Int.half_modulus with 2147483648 in *; lia.
Qed.

Theorem compcert_val_shru_sound : forall sc bm v1 v2 (x s : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint s) ->
  Int.ltu s Int.iwordsize = true ->
  gamma_cc_val_u bm (cv_shift_right v1 v2) (Val.shru (Vint x) (Vint s)).
Proof.
  intros sc bm v1 v2 x s H1 H2 Hg1 Hg2 Hlt.
  simpl in *. rewrite Hlt. simpl.
  unfold Int.shru.
  pose proof (Int.unsigned_range x) as Hxr.
  pose proof (Int.unsigned_range s) as Hsr.
  rewrite Int.unsigned_repr.
  - apply (cv_shift_right_sound_int sc); try assumption; lia.
  - apply IvalCompCertBridge.z_shru_range;
      unfold Int.max_unsigned in *; lia.
Qed.

(** ========================================================================= *)
(** Part 5: Bitwise operations (Val.and / Val.or / Val.xor)                   *)
(** ========================================================================= *)

Theorem compcert_val_and_unsigned_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  gamma_cc_val_u bm (cv_bitwise_and v1 v2) (Val.and (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *. unfold Int.and.
  rewrite Int.unsigned_repr.
  - apply (cv_bitwise_and_sound_int sc); assumption.
  - pose proof (Int.unsigned_range x). pose proof (Int.unsigned_range y).
    pose proof (IvalCompCertBridge.z_land_unsigned_range 32 (Int.unsigned x) (Int.unsigned y)).
    unfold Int.max_unsigned; change Int.modulus with (Z.pow 2 32) in *; lia.
Qed.

Lemma eqm_of_mod_eq : forall a b,
  a mod (Z.pow 2 32) = b mod (Z.pow 2 32) -> Int.eqm a b.
Proof.
  intros a b H.
  unfold Int.eqm, Zbits.eqmod.
  change Int.modulus with (Z.pow 2 32).
  pose proof (Z.div_mod a (Z.pow 2 32) ltac:(lia)) as Ha.
  pose proof (Z.div_mod b (Z.pow 2 32) ltac:(lia)) as Hb.
  exists (a / Z.pow 2 32 - b / Z.pow 2 32). nia.
Qed.

Theorem compcert_val_and_signed_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  gamma_cc_val_s bm (cv_bitwise_and v1 v2) (Val.and (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *.
  replace (Int.and x y) with (Int.repr (Z.land (Int.signed x) (Int.signed y))).
  - rewrite Int.signed_repr.
    + apply (cv_bitwise_and_sound_int sc); assumption.
    + pose proof (Int.signed_range x). pose proof (Int.signed_range y).
      pose proof (IvalCompCertBridge.z_land_signed_range 32 (Int.signed x) (Int.signed y)).
      change Int.min_signed with (- Z.pow 2 (32 - 1)) in *.
      change Int.max_signed with (Z.pow 2 (32 - 1) - 1) in *.
      lia.
  - unfold Int.and. apply Int.eqm_samerepr.
    apply eqm_of_mod_eq.
    apply IvalCompCertBridge.z_land_mod_compat;
      [lia | apply IvalCompCertBridge.int_signed_mod_unsigned | apply IvalCompCertBridge.int_signed_mod_unsigned].
Qed.

Theorem compcert_val_or_unsigned_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  gamma_cc_val_u bm (cv_bitwise_or v1 v2) (Val.or (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *. unfold Int.or.
  rewrite Int.unsigned_repr.
  - apply (cv_bitwise_or_sound_int sc); assumption.
  - pose proof (Int.unsigned_range x). pose proof (Int.unsigned_range y).
    pose proof (IvalCompCertBridge.z_lor_unsigned_range 32 (Int.unsigned x) (Int.unsigned y)).
    unfold Int.max_unsigned; change Int.modulus with (Z.pow 2 32) in *; lia.
Qed.

Theorem compcert_val_or_signed_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  gamma_cc_val_s bm (cv_bitwise_or v1 v2) (Val.or (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *.
  replace (Int.or x y) with (Int.repr (Z.lor (Int.signed x) (Int.signed y))).
  - rewrite Int.signed_repr.
    + apply (cv_bitwise_or_sound_int sc); assumption.
    + pose proof (Int.signed_range x). pose proof (Int.signed_range y).
      pose proof (IvalCompCertBridge.z_lor_signed_range 32 (Int.signed x) (Int.signed y)).
      change Int.min_signed with (- Z.pow 2 (32 - 1)) in *.
      change Int.max_signed with (Z.pow 2 (32 - 1) - 1) in *.
      lia.
  - unfold Int.or. apply Int.eqm_samerepr.
    apply eqm_of_mod_eq.
    apply IvalCompCertBridge.z_lor_mod_compat;
      [lia | apply IvalCompCertBridge.int_signed_mod_unsigned | apply IvalCompCertBridge.int_signed_mod_unsigned].
Qed.

Theorem compcert_val_xor_unsigned_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  gamma_cc_val_u bm (cv_bitwise_xor v1 v2) (Val.xor (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *. unfold Int.xor.
  rewrite Int.unsigned_repr.
  - apply (cv_bitwise_xor_sound_int sc); assumption.
  - pose proof (Int.unsigned_range x). pose proof (Int.unsigned_range y).
    pose proof (IvalCompCertBridge.z_lxor_unsigned_range 32 (Int.unsigned x) (Int.unsigned y)).
    unfold Int.max_unsigned; change Int.modulus with (Z.pow 2 32) in *; lia.
Qed.

Theorem compcert_val_xor_signed_sound : forall sc bm v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  gamma_cc_val_s bm (cv_bitwise_xor v1 v2) (Val.xor (Vint x) (Vint y)).
Proof.
  intros sc bm v1 v2 x y H1 H2 Hg1 Hg2.
  simpl in *.
  replace (Int.xor x y) with (Int.repr (Z.lxor (Int.signed x) (Int.signed y))).
  - rewrite Int.signed_repr.
    + apply (cv_bitwise_xor_sound_int sc); assumption.
    + pose proof (Int.signed_range x). pose proof (Int.signed_range y).
      pose proof (IvalCompCertBridge.z_lxor_signed_range 32 (Int.signed x) (Int.signed y)).
      change Int.min_signed with (- Z.pow 2 (32 - 1)) in *.
      change Int.max_signed with (Z.pow 2 (32 - 1) - 1) in *.
      lia.
  - unfold Int.xor. apply Int.eqm_samerepr.
    apply eqm_of_mod_eq.
    apply IvalCompCertBridge.z_lxor_mod_compat;
      [lia | apply IvalCompCertBridge.int_signed_mod_unsigned | apply IvalCompCertBridge.int_signed_mod_unsigned].
Qed.

(** ========================================================================= *)
(** Part 6: Comparisons: Val.cmp and Val.cmpu (ints + pointers with Mem)      *)
(** ========================================================================= *)

Definition ctruth_agrees_bool (t : ctruth) (b : bool) : Prop :=
  match t with
  | CTTrue => b = true
  | CTFalse => b = false
  | CTUnknown => Logic.True
  end.

Theorem compcert_val_cmp_sound : forall sc bm c v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vint x) ->
  gamma_cc_val_s bm v2 (Vint y) ->
  ctruth_agrees_bool (cv_forward_comp_int (cc_to_crel c) v1 v2) (Int.cmp c x y) /\
  (match cv_forward_comp_int (cc_to_crel c) v1 v2 with
   | CTTrue => Val.cmp c (Vint x) (Vint y) = Vtrue
   | CTFalse => Val.cmp c (Vint x) (Vint y) = Vfalse
   | CTUnknown => Logic.True
   end).
Proof.
  intros sc bm c v1 v2 x y H1 H2 Hg1 Hg2.
  pose proof (cv_forward_comp_int_sound sc (cc_to_crel c) v1 v2 (Int.signed x) (Int.signed y) H1 H2 Hg1 Hg2) as Hs.
  unfold Val.cmp, Val.cmp_bool, Val.of_optbool, Val.of_bool.
  destruct (cv_forward_comp_int (cc_to_crel c) v1 v2); simpl in *.
  - apply eval_crel_int_cmp in Hs. rewrite Hs. split; reflexivity.
  - destruct (Int.cmp c x y) eqn:Ec.
    + exfalso. apply Hs. apply eval_crel_int_cmp; exact Ec.
    + split; reflexivity.
  - split; exact I.
Qed.

Theorem compcert_val_cmpu_int_sound : forall sc bm valid_ptr c v1 v2 (x y : Int.int),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vint x) ->
  gamma_cc_val_u bm v2 (Vint y) ->
  ctruth_agrees_bool (cv_forward_comp_int (cc_to_crel c) v1 v2) (Int.cmpu c x y) /\
  (match cv_forward_comp_int (cc_to_crel c) v1 v2 with
   | CTTrue => Val.cmpu valid_ptr c (Vint x) (Vint y) = Vtrue
   | CTFalse => Val.cmpu valid_ptr c (Vint x) (Vint y) = Vfalse
   | CTUnknown => Logic.True
   end).
Proof.
  intros sc bm valid_ptr c v1 v2 x y H1 H2 Hg1 Hg2.
  pose proof (cv_forward_comp_int_sound sc (cc_to_crel c) v1 v2 (Int.unsigned x) (Int.unsigned y) H1 H2 Hg1 Hg2) as Hs.
  unfold Val.cmpu, Val.cmpu_bool, Val.of_optbool, Val.of_bool.
  destruct (cv_forward_comp_int (cc_to_crel c) v1 v2); simpl in *.
  - apply eval_crel_int_cmpu in Hs. rewrite Hs. split; reflexivity.
  - destruct (Int.cmpu c x y) eqn:Ec.
    + exfalso. apply Hs. apply eval_crel_int_cmpu; exact Ec.
    + split; reflexivity.
  - split; exact I.
Qed.

(** Pointer comparison lifted on [cval]:
    - Single same positive base [b1 = b2 > 0]: delegate offsets to [cv_forward_comp_int].
    - Single distinct positive bases [b1 <> b2]: [CEq => CTFalse], [CNe => CTTrue].
    - Otherwise: [CTUnknown]. *)
Definition cv_forward_comp_ptr (op : crel) (v1 v2 : cval) : ctruth :=
  match v1, v2 with
  | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
      if Z.ltb 0 b1 && Z.ltb 0 b2 then
        if Z.eqb b1 b2 then
          cv_forward_comp_int op (CVMap [(base_null, iv1)]) (CVMap [(base_null, iv2)])
        else
          match op with
          | CEq => CTFalse
          | CNe => CTTrue
          | _ => CTUnknown
          end
      else CTUnknown
  | _, _ => CTUnknown
  end.

Theorem compcert_val_cmplu_ptr_sound : forall sc bm (m : Mem.mem) c v1 v2 b1 o1 b2 o2 res,
  wf_block_map bm ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_u bm v1 (Vptr b1 o1) ->
  gamma_cc_val_u bm v2 (Vptr b2 o2) ->
  Val.cmplu_bool (Mem.valid_pointer m) c (Vptr b1 o1) (Vptr b2 o2) = Some res ->
  ctruth_agrees_bool (cv_forward_comp_ptr (cc_to_crel c) v1 v2) res /\
  (match cv_forward_comp_ptr (cc_to_crel c) v1 v2 with
   | CTTrue => Val.cmplu (Mem.valid_pointer m) c (Vptr b1 o1) (Vptr b2 o2) = Some Vtrue
   | CTFalse => Val.cmplu (Mem.valid_pointer m) c (Vptr b1 o1) (Vptr b2 o2) = Some Vfalse
   | CTUnknown => Logic.True
   end).
Proof.
  intros sc bm m c v1 v2 b1 o1 b2 o2 res [Hbm_pos Hbm_inj] H1 H2 Hg1 Hg2 Hcmp.
  unfold Val.cmplu. rewrite Hcmp. simpl.
  destruct v1 as [bs1 org1 | [| [k1 iv1] [| p1 r1]]]; try (simpl; split; exact I).
  destruct v2 as [bs2 org2 | [| [k2 iv2] [| p2 r2]]]; try (simpl; split; exact I).
  destruct (Z.ltb 0 k1 && Z.ltb 0 k2) eqn:Hpos;
    [| unfold cv_forward_comp_ptr; rewrite Hpos; simpl; split; exact I].
  rewrite andb_true_iff, !Z.ltb_lt in Hpos. destruct Hpos as [Hk1 Hk2].
  simpl in Hg1, Hg2.
  destruct Hg1 as [_ Hg1]. destruct Hg2 as [_ Hg2].
  destruct (Z.eqb_spec k1 (bm b1)) as [-> | Hne1];
    [| destruct (Z.ltb (bm b1) k1); contradiction].
  destruct (Z.eqb_spec k2 (bm b2)) as [-> | Hne2];
    [| destruct (Z.ltb (bm b2) k2); contradiction].
  destruct (Z.eqb_spec (bm b1) (bm b2)) as [Heq_bm | Hne_bm].
  - apply Hbm_inj in Heq_bm. subst b2.
    assert (Hptr_eq : cv_forward_comp_ptr (cc_to_crel c) (CVMap [(bm b1, iv1)]) (CVMap [(bm b1, iv2)]) =
                      cv_forward_comp_int (cc_to_crel c) (CVMap [(base_null, iv1)]) (CVMap [(base_null, iv2)])).
    { unfold cv_forward_comp_ptr.
      rewrite (proj2 (Z.ltb_lt 0 (bm b1)) Hk1), Z.eqb_refl. reflexivity. }
    rewrite Hptr_eq.
    unfold Val.cmplu_bool in Hcmp. cbv zeta in Hcmp.
    destruct Archi.ptr64; [| discriminate].
    rewrite dec_eq_true in Hcmp.
    destruct ((Mem.valid_pointer m b1 (Ptrofs.unsigned o1) || Mem.valid_pointer m b1 (Ptrofs.unsigned o1 - 1)) &&
              (Mem.valid_pointer m b1 (Ptrofs.unsigned o2) || Mem.valid_pointer m b1 (Ptrofs.unsigned o2 - 1))) eqn:Hwvp; [| discriminate].
    inversion Hcmp; subst res.
    destruct H1 as [_ Hf1], H2 as [_ Hf2].
    inversion Hf1 as [| ? ? Hkv1 _]; subst.
    inversion Hf2 as [| ? ? Hkv2 _]; subst.
    destruct Hkv1 as (_ & Hw1 & Hnb1 & _), Hkv2 as (_ & Hw2 & Hnb2 & _). simpl in Hw1, Hw2, Hnb1, Hnb2.
    assert (Hwf_n1 : wf_cval sc (CVMap [(base_null, iv1)])).
    { split; [exact I | constructor; [| constructor]]; unfold wf_cval_entry, base_null; simpl;
      repeat split; try lia; assumption. }
    assert (Hwf_n2 : wf_cval sc (CVMap [(base_null, iv2)])).
    { split; [exact I | constructor; [| constructor]]; unfold wf_cval_entry, base_null; simpl;
      repeat split; try lia; assumption. }
    pose proof (cv_forward_comp_int_sound sc (cc_to_crel c)
                  (CVMap [(base_null, iv1)]) (CVMap [(base_null, iv2)])
                  (Ptrofs.unsigned o1) (Ptrofs.unsigned o2)
                  Hwf_n1 Hwf_n2 Hg1 Hg2) as Hs.
    destruct (cv_forward_comp_int (cc_to_crel c) (CVMap [(base_null, iv1)]) (CVMap [(base_null, iv2)]));
      unfold ctruth_agrees_bool, Val.of_bool; simpl in *.
    + apply eval_crel_ptrofs_cmpu in Hs. split; [exact Hs | rewrite Hs; reflexivity].
    + destruct (Ptrofs.cmpu c o1 o2) eqn:Ec.
      * exfalso. apply Hs. apply eval_crel_ptrofs_cmpu; exact Ec.
      * split; reflexivity.
    + split; exact I.
  - assert (Hb_ne : b1 <> b2) by (intro Heq; subst; contradiction).
    assert (Hptr_ne : cv_forward_comp_ptr (cc_to_crel c) (CVMap [(bm b1, iv1)]) (CVMap [(bm b2, iv2)]) =
                      match cc_to_crel c with CEq => CTFalse | CNe => CTTrue | _ => CTUnknown end).
    { unfold cv_forward_comp_ptr.
      rewrite (proj2 (Z.ltb_lt 0 (bm b1)) Hk1), (proj2 (Z.ltb_lt 0 (bm b2)) Hk2),
              (proj2 (Z.eqb_neq _ _) Hne_bm). reflexivity. }
    rewrite Hptr_ne.
    unfold Val.cmplu_bool in Hcmp.
    destruct Archi.ptr64; [| discriminate].
    destruct (eq_block b1 b2) as [Heq | _]; [contradiction |].
    destruct (Mem.valid_pointer m b1 (Ptrofs.unsigned o1) &&
              Mem.valid_pointer m b2 (Ptrofs.unsigned o2)) eqn:Hvp; [| discriminate].
    destruct c; simpl in Hcmp; try discriminate; inversion Hcmp; subst res; simpl; split; reflexivity.
Qed.

(** ========================================================================= *)
(** Part 7: Floating-point arithmetic and comparisons (binary64 & binary32)   *)
(** ========================================================================= *)

Definition cv_extract_f64 (v : cval) : option (FvalSpec.fval 53 1024) :=
  match v with
  | CVMap [(b, IFloat64 fv)] => if Z.eqb b base_null then Some fv else None
  | _ => None
  end.

Definition cv_extract_f32 (v : cval) : option (FvalSpec.fval 24 128) :=
  match v with
  | CVMap [(b, IFloat32 fv)] => if Z.eqb b base_null then Some fv else None
  | _ => None
  end.

Definition cv_lift_binop_f64
  (f : FvalSpec.fval 53 1024 -> FvalSpec.fval 53 1024 -> FvalSpec.fval 53 1024)
  (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match cv_extract_f64 v1, cv_extract_f64 v2 with
    | Some fv1, Some fv2 => CVMap [(base_null, IFloat64 (f fv1 fv2))]
    | _, _ => cv_top
    end.

Definition cv_lift_binop_f32
  (f : FvalSpec.fval 24 128 -> FvalSpec.fval 24 128 -> FvalSpec.fval 24 128)
  (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match cv_extract_f32 v1, cv_extract_f32 v2 with
    | Some fv1, Some fv2 => CVMap [(base_null, IFloat32 (f fv1 fv2))]
    | _, _ => cv_top
    end.

Definition cv_add_f64 : cval -> cval -> cval :=
  cv_lift_binop_f64 (FvalApi.add Double).
Definition cv_sub_f64 : cval -> cval -> cval :=
  cv_lift_binop_f64 (FvalApi.sub Double).
Definition cv_mul_f64 : cval -> cval -> cval :=
  cv_lift_binop_f64 (FvalApi.mul Double).
Definition cv_div_f64 : cval -> cval -> cval :=
  cv_lift_binop_f64 (FvalApi.div Double).

Definition cv_add_f32 : cval -> cval -> cval :=
  cv_lift_binop_f32 (FvalApi.add Single).
Definition cv_sub_f32 : cval -> cval -> cval :=
  cv_lift_binop_f32 (FvalApi.sub Single).
Definition cv_mul_f32 : cval -> cval -> cval :=
  cv_lift_binop_f32 (FvalApi.mul Single).
Definition cv_div_f32 : cval -> cval -> cval :=
  cv_lift_binop_f32 (FvalApi.div Single).

Definition cv_forward_comp_f64 (op : crel) (v1 v2 : cval) : ctruth :=
  match cv_extract_f64 v1, cv_extract_f64 v2 with
  | Some fv1, Some fv2 =>
      ctruth_of_fval (FvalApi.forward_comp (crel_to_fval op) fv1 fv2)
  | _, _ => CTUnknown
  end.

Definition cv_forward_comp_f32 (op : crel) (v1 v2 : cval) : ctruth :=
  match cv_extract_f32 v1, cv_extract_f32 v2 with
  | Some fv1, Some fv2 =>
      ctruth_of_fval (FvalBackward.forward_comp 24 128 (crel_to_fval op) fv1 fv2)
  | _, _ => CTUnknown
  end.

Lemma cv_extract_f64_spec : forall sc v fv x,
  wf_cval sc v ->
  cv_extract_f64 v = Some fv ->
  gamma_cval v (CCFloat64 (Binary.B2BSN 53 1024 x)) ->
  FvalSpec.wf fv /\ gamma_cc64 fv x.
Proof.
  intros sc v fv x Hwf Hext Hg.
  unfold cv_extract_f64 in Hext.
  destruct v as [bs org | [| [b [s | fv' | fv' | it]] [| p r]]]; try discriminate.
  destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| discriminate].
  inversion Hext; subst fv'.
  destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
  destruct Hkv as (_ & Hw & _ & _). simpl in Hw, Hg.
  split; assumption.
Qed.

Lemma cv_extract_f32_spec : forall sc v fv x,
  wf_cval sc v ->
  cv_extract_f32 v = Some fv ->
  gamma_cval v (CCFloat32 (Binary.B2BSN 24 128 x)) ->
  FvalSpec.wf fv /\ gamma_cc32 fv x.
Proof.
  intros sc v fv x Hwf Hext Hg.
  unfold cv_extract_f32 in Hext.
  destruct v as [bs org | [| [b [s | fv' | fv' | it]] [| p r]]]; try discriminate.
  destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| discriminate].
  inversion Hext; subst fv'.
  destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
  destruct Hkv as (_ & Hw & _ & _). simpl in Hw, Hg.
  split; assumption.
Qed.

Lemma cv_lift_binop_f64_sound : forall sc bm f op v1 v2 (x y : float),
  (forall fv1 fv2 a b,
      FvalSpec.wf fv1 -> FvalSpec.wf fv2 ->
      gamma_cc64 fv1 a -> gamma_cc64 fv2 b ->
      gamma_cc64 (f fv1 fv2) (op a b)) ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vfloat x) ->
  gamma_cc_val_s bm v2 (Vfloat y) ->
  gamma_cc_val_s bm (cv_lift_binop_f64 f v1 v2) (Vfloat (op x y)).
Proof.
  intros sc bm f op v1 v2 x y Hsound H1 H2 Hg1 Hg2.
  unfold cv_lift_binop_f64.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct (cv_extract_f64 v1) as [fv1|] eqn:E1; [| simpl; exact I].
  destruct (cv_extract_f64 v2) as [fv2|] eqn:E2; [| simpl; exact I].
  destruct (cv_extract_f64_spec sc v1 fv1 x H1 E1 Hg1) as [Hw1 Hx].
  destruct (cv_extract_f64_spec sc v2 fv2 y H2 E2 Hg2) as [Hw2 Hy].
  simpl. apply Hsound; assumption.
Qed.

Lemma cv_lift_binop_f32_sound : forall sc bm f op v1 v2 (x y : float32),
  (forall fv1 fv2 a b,
      FvalSpec.wf fv1 -> FvalSpec.wf fv2 ->
      gamma_cc32 fv1 a -> gamma_cc32 fv2 b ->
      gamma_cc32 (f fv1 fv2) (op a b)) ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vsingle x) ->
  gamma_cc_val_s bm v2 (Vsingle y) ->
  gamma_cc_val_s bm (cv_lift_binop_f32 f v1 v2) (Vsingle (op x y)).
Proof.
  intros sc bm f op v1 v2 x y Hsound H1 H2 Hg1 Hg2.
  unfold cv_lift_binop_f32.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct (cv_extract_f32 v1) as [fv1|] eqn:E1; [| simpl; exact I].
  destruct (cv_extract_f32 v2) as [fv2|] eqn:E2; [| simpl; exact I].
  destruct (cv_extract_f32_spec sc v1 fv1 x H1 E1 Hg1) as [Hw1 Hx].
  destruct (cv_extract_f32_spec sc v2 fv2 y H2 E2 Hg2) as [Hw2 Hy].
  simpl. apply Hsound; assumption.
Qed.

Theorem compcert_val_addf_sound : forall sc bm v1 v2 (x y : float),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vfloat x) ->
  gamma_cc_val_s bm v2 (Vfloat y) ->
  gamma_cc_val_s bm (cv_add_f64 v1 v2) (Val.addf (Vfloat x) (Vfloat y)).
Proof.
  intros sc bm v1 v2 x y.
  apply (cv_lift_binop_f64_sound sc bm _ Float.add).
  intros fv1 fv2 a b Hw1 Hw2 Ha Hb.
  exact (FvalCompCertBridge.compcert_float_add_sound fv1 fv2 a b Hw1 Hw2 Ha Hb).
Qed.

Theorem compcert_val_subf_sound : forall sc bm v1 v2 (x y : float),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vfloat x) ->
  gamma_cc_val_s bm v2 (Vfloat y) ->
  gamma_cc_val_s bm (cv_sub_f64 v1 v2) (Val.subf (Vfloat x) (Vfloat y)).
Proof.
  intros sc bm v1 v2 x y.
  apply (cv_lift_binop_f64_sound sc bm _ Float.sub).
  intros fv1 fv2 a b Hw1 Hw2 Ha Hb.
  exact (FvalCompCertBridge.compcert_float_sub_sound fv1 fv2 a b Hw1 Hw2 Ha Hb).
Qed.

Theorem compcert_val_mulf_sound : forall sc bm v1 v2 (x y : float),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vfloat x) ->
  gamma_cc_val_s bm v2 (Vfloat y) ->
  gamma_cc_val_s bm (cv_mul_f64 v1 v2) (Val.mulf (Vfloat x) (Vfloat y)).
Proof.
  intros sc bm v1 v2 x y.
  apply (cv_lift_binop_f64_sound sc bm _ Float.mul).
  intros fv1 fv2 a b Hw1 Hw2 Ha Hb.
  exact (FvalCompCertBridge.compcert_float_mul_sound fv1 fv2 a b Hw1 Hw2 Ha Hb).
Qed.

Theorem compcert_val_divf_sound : forall sc bm v1 v2 (x y : float),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vfloat x) ->
  gamma_cc_val_s bm v2 (Vfloat y) ->
  gamma_cc_val_s bm (cv_div_f64 v1 v2) (Val.divf (Vfloat x) (Vfloat y)).
Proof.
  intros sc bm v1 v2 x y.
  apply (cv_lift_binop_f64_sound sc bm _ Float.div).
  intros fv1 fv2 a b Hw1 Hw2 Ha Hb.
  exact (FvalCompCertBridge.compcert_float_div_sound fv1 fv2 a b Hw1 Hw2 Ha Hb).
Qed.

Theorem compcert_val_cmpf_sound : forall sc bm c v1 v2 (x y : float),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vfloat x) ->
  gamma_cc_val_s bm v2 (Vfloat y) ->
  ctruth_agrees_bool (cv_forward_comp_f64 (cc_to_crel c) v1 v2) (Float.cmp c x y) /\
  (match cv_forward_comp_f64 (cc_to_crel c) v1 v2 with
   | CTTrue => Val.cmpf c (Vfloat x) (Vfloat y) = Vtrue
   | CTFalse => Val.cmpf c (Vfloat x) (Vfloat y) = Vfalse
   | CTUnknown => Logic.True
   end).
Proof.
  intros sc bm c v1 v2 x y H1 H2 Hg1 Hg2.
  unfold Val.cmpf, Val.cmpf_bool, Val.of_optbool, Val.of_bool, cv_forward_comp_f64.
  destruct (cv_extract_f64 v1) as [fv1|] eqn:E1; [| simpl; split; exact I].
  destruct (cv_extract_f64 v2) as [fv2|] eqn:E2; [| simpl; split; exact I].
  destruct (cv_extract_f64_spec sc v1 fv1 x H1 E1 Hg1) as [Hw1 Hx].
  destruct (cv_extract_f64_spec sc v2 fv2 y H2 E2 Hg2) as [Hw2 Hy].
  rewrite cc_to_crel_fval.
  pose proof (FvalCompCertBridge.compcert_float_forward_comp_sound c fv1 fv2 x y Hw1 Hw2 Hx Hy) as [Ht Hf].
  destruct (FvalApi.forward_comp (FvalCompCertBridge.cc_to_rel c) fv1 fv2) eqn:Efc;
    simpl in *.
  - rewrite (Ht eq_refl). split; reflexivity.
  - rewrite (Hf eq_refl). split; reflexivity.
  - split; exact I.
Qed.

Theorem compcert_val_addfs_sound : forall sc bm v1 v2 (x y : float32),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vsingle x) ->
  gamma_cc_val_s bm v2 (Vsingle y) ->
  gamma_cc_val_s bm (cv_add_f32 v1 v2) (Val.addfs (Vsingle x) (Vsingle y)).
Proof.
  intros sc bm v1 v2 x y.
  apply (cv_lift_binop_f32_sound sc bm _ Float32.add).
  intros fv1 fv2 a b Hw1 Hw2 Ha Hb.
  exact (FvalCompCertBridge.compcert_float32_add_sound fv1 fv2 a b Hw1 Hw2 Ha Hb).
Qed.

Theorem compcert_val_subfs_sound : forall sc bm v1 v2 (x y : float32),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vsingle x) ->
  gamma_cc_val_s bm v2 (Vsingle y) ->
  gamma_cc_val_s bm (cv_sub_f32 v1 v2) (Val.subfs (Vsingle x) (Vsingle y)).
Proof.
  intros sc bm v1 v2 x y.
  apply (cv_lift_binop_f32_sound sc bm _ Float32.sub).
  intros fv1 fv2 a b Hw1 Hw2 Ha Hb.
  exact (FvalCompCertBridge.compcert_float32_sub_sound fv1 fv2 a b Hw1 Hw2 Ha Hb).
Qed.

Theorem compcert_val_mulfs_sound : forall sc bm v1 v2 (x y : float32),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vsingle x) ->
  gamma_cc_val_s bm v2 (Vsingle y) ->
  gamma_cc_val_s bm (cv_mul_f32 v1 v2) (Val.mulfs (Vsingle x) (Vsingle y)).
Proof.
  intros sc bm v1 v2 x y.
  apply (cv_lift_binop_f32_sound sc bm _ Float32.mul).
  intros fv1 fv2 a b Hw1 Hw2 Ha Hb.
  exact (FvalCompCertBridge.compcert_float32_mul_sound fv1 fv2 a b Hw1 Hw2 Ha Hb).
Qed.

Theorem compcert_val_divfs_sound : forall sc bm v1 v2 (x y : float32),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vsingle x) ->
  gamma_cc_val_s bm v2 (Vsingle y) ->
  gamma_cc_val_s bm (cv_div_f32 v1 v2) (Val.divfs (Vsingle x) (Vsingle y)).
Proof.
  intros sc bm v1 v2 x y.
  apply (cv_lift_binop_f32_sound sc bm _ Float32.div).
  intros fv1 fv2 a b Hw1 Hw2 Ha Hb.
  exact (FvalCompCertBridge.compcert_float32_div_sound fv1 fv2 a b Hw1 Hw2 Ha Hb).
Qed.

Theorem compcert_val_cmpfs_sound : forall sc bm c v1 v2 (x y : float32),
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cc_val_s bm v1 (Vsingle x) ->
  gamma_cc_val_s bm v2 (Vsingle y) ->
  ctruth_agrees_bool (cv_forward_comp_f32 (cc_to_crel c) v1 v2) (Float32.cmp c x y) /\
  (match cv_forward_comp_f32 (cc_to_crel c) v1 v2 with
   | CTTrue => Val.cmpfs c (Vsingle x) (Vsingle y) = Vtrue
   | CTFalse => Val.cmpfs c (Vsingle x) (Vsingle y) = Vfalse
   | CTUnknown => Logic.True
   end).
Proof.
  intros sc bm c v1 v2 x y H1 H2 Hg1 Hg2.
  unfold Val.cmpfs, Val.cmpfs_bool, Val.of_optbool, Val.of_bool, cv_forward_comp_f32.
  destruct (cv_extract_f32 v1) as [fv1|] eqn:E1; [| simpl; split; exact I].
  destruct (cv_extract_f32 v2) as [fv2|] eqn:E2; [| simpl; split; exact I].
  destruct (cv_extract_f32_spec sc v1 fv1 x H1 E1 Hg1) as [Hw1 Hx].
  destruct (cv_extract_f32_spec sc v2 fv2 y H2 E2 Hg2) as [Hw2 Hy].
  rewrite cc_to_crel_fval.
  pose proof (FvalCompCertBridge.compcert_float32_forward_comp_sound c fv1 fv2 x y Hw1 Hw2 Hx Hy) as [Ht Hf].
  destruct (FvalBackward.forward_comp 24 128 (FvalCompCertBridge.cc_to_rel c) fv1 fv2) eqn:Efc;
    simpl in *.
  - rewrite (Ht Efc). split; reflexivity.
  - rewrite (Hf Efc). split; reflexivity.
  - split; exact I.
Qed.

(** ========================================================================= *)
(** Part 8: IEEE-754 bit-level reinterpretation                               *)
(**         Val.bits_of_single / single_of_bits / bits_of_float / float_of_bits *)
(** ========================================================================= *)

Definition cv_reinterpret_as_int (sc : Z) (signed : bool) (size : Z) (v : cval) : cval :=
  match v with
  | CVMap [(b, iv)] =>
      if Z.eqb b base_null then
        cv_inject_ival (iv_reinterpret_as_int sc signed size iv)
      else cv_top
  | CVMap [] => cv_bottom
  | _ => cv_top
  end.

Definition cv_reinterpret_as_float (p : fprec) (v : cval) : cval :=
  match v with
  | CVMap [(b, iv)] =>
      if Z.eqb b base_null then
        cv_inject_ival (iv_reinterpret_as_float (fkind_of_fprec p) iv)
      else cv_top
  | CVMap [] => cv_bottom
  | _ => cv_top
  end.

Lemma B2BSN_b32_of_bits_of_b32 : forall (x : float32),
  flt32_of_bits (bits_of_b32 x) = Binary.B2BSN 24 128 x.
Proof.
  intro x. unfold flt32_of_bits, bits_of_b32, b32_of_bits.
  rewrite binary_float_of_bits_of_binary_float. reflexivity.
Qed.

Lemma B2BSN_b64_of_bits_of_b64 : forall (x : float),
  flt64_of_bits (bits_of_b64 x) = Binary.B2BSN 53 1024 x.
Proof.
  intro x. unfold flt64_of_bits, bits_of_b64, b64_of_bits.
  rewrite binary_float_of_bits_of_binary_float. reflexivity.
Qed.

Local Transparent Float32.to_bits Float32.of_bits Float.to_bits Float.of_bits.

Definition val_bits_of_single (v : Values.val) : Values.val :=
  match v with
  | Vsingle f => Vint (Float32.to_bits f)
  | _ => Vundef
  end.

Definition val_single_of_bits (v : Values.val) : Values.val :=
  match v with
  | Vint i => Vsingle (Float32.of_bits i)
  | _ => Vundef
  end.

Definition val_bits_of_float (v : Values.val) : Values.val :=
  match v with
  | Vfloat f => Vlong (Float.to_bits f)
  | _ => Vundef
  end.

Definition val_float_of_bits (v : Values.val) : Values.val :=
  match v with
  | Vlong l => Vfloat (Float.of_bits l)
  | _ => Vundef
  end.

Theorem compcert_val_bits_of_single_sound : forall sc bm signed v (f : float32),
  0 <= sc -> wf_cval sc v ->
  gamma_cc_val bm signed v (Vsingle f) ->
  gamma_cc_val bm signed (cv_reinterpret_as_int sc signed 32 v) (val_bits_of_single (Vsingle f)).
Proof.
  intros sc bm signed v f Hsc Hwf Hg.
  simpl in *.
  unfold cv_reinterpret_as_int.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_int.
    unfold Float32.to_bits.
    pose proof (bits_of_binary_float_range 23 8 (ltac:(lia)) (ltac:(lia)) f) as Hbd.
    change (2 ^ (23 + 8 + 1)) with f32_mod_bits in Hbd.
    destruct signed.
    + rewrite int_signed_repr_z_cast.
      eapply iv_reinterpret_as_int_sound_f32;
        [exact Hsc | lia | exact Hwiv | exact Hg | exact Hbd | apply B2BSN_b32_of_bits_of_b32].
    + rewrite int_unsigned_repr_z_cast.
      eapply iv_reinterpret_as_int_sound_f32;
        [exact Hsc | lia | exact Hwiv | exact Hg | exact Hbd | apply B2BSN_b32_of_bits_of_b32].
Qed.

Theorem compcert_val_single_of_bits_sound : forall sc bm v (i : Int.int),
  wf_cval sc v ->
  gamma_cc_val_u bm v (Vint i) ->
  gamma_cc_val_u bm (cv_reinterpret_as_float Single v) (val_single_of_bits (Vint i)).
Proof.
  intros sc bm v i Hwf Hg.
  simpl in *.
  unfold cv_reinterpret_as_float.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_f32.
    unfold Float32.of_bits.
    pose proof (Int.unsigned_range i) as Hrg.
    replace (Binary.B2BSN 24 128 (b32_of_bits (Int.unsigned i)))
      with (flt32_of_bits (IvalSpec.z_cast 32 false (Int.unsigned i))).
    + apply (iv_reinterpret_as_float32_sound sc iv (Int.unsigned i) Hwiv Hg).
    + unfold flt32_of_bits, IvalSpec.z_cast.
      rewrite Z.mod_small by (change (Z.pow 2 32) with Int.modulus; exact Hrg).
      reflexivity.
Qed.

Theorem compcert_val_bits_of_float_sound : forall sc bm signed v (f : float),
  0 <= sc -> wf_cval sc v ->
  gamma_cc_val bm signed v (Vfloat f) ->
  gamma_cc_val bm signed (cv_reinterpret_as_int sc signed 64 v) (val_bits_of_float (Vfloat f)).
Proof.
  intros sc bm signed v f Hsc Hwf Hg.
  simpl in *.
  unfold cv_reinterpret_as_int.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_int.
    unfold Float.to_bits.
    pose proof (bits_of_binary_float_range 52 11 (ltac:(lia)) (ltac:(lia)) f) as Hbd.
    change (2 ^ (52 + 11 + 1)) with f64_mod_bits in Hbd.
    destruct signed.
    + rewrite int64_signed_repr_z_cast.
      eapply iv_reinterpret_as_int_sound_f64;
        [exact Hsc | lia | exact Hwiv | exact Hg | exact Hbd | apply B2BSN_b64_of_bits_of_b64].
    + rewrite int64_unsigned_repr_z_cast.
      eapply iv_reinterpret_as_int_sound_f64;
        [exact Hsc | lia | exact Hwiv | exact Hg | exact Hbd | apply B2BSN_b64_of_bits_of_b64].
Qed.

Theorem compcert_val_float_of_bits_sound : forall sc bm v (l : Int64.int),
  wf_cval sc v ->
  gamma_cc_val_u bm v (Vlong l) ->
  gamma_cc_val_u bm (cv_reinterpret_as_float Double v) (val_float_of_bits (Vlong l)).
Proof.
  intros sc bm v l Hwf Hg.
  simpl in *.
  unfold cv_reinterpret_as_float.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_f64.
    unfold Float.of_bits.
    pose proof (Int64.unsigned_range l) as Hrg.
    replace (Binary.B2BSN 53 1024 (b64_of_bits (Int64.unsigned l)))
      with (flt64_of_bits (IvalSpec.z_cast 64 false (Int64.unsigned l))).
    + apply (iv_reinterpret_as_float64_sound sc iv (Int64.unsigned l) Hwiv Hg).
    + unfold flt64_of_bits, IvalSpec.z_cast.
      rewrite Z.mod_small by (change (Z.pow 2 64) with Int64.modulus; exact Hrg).
      reflexivity.
Qed.

(** ========================================================================= *)
(** Part 9: Float <-> Float casts: Val.singleoffloat / Val.floatofsingle      *)
(** ========================================================================= *)

Definition cv_singleoffloat (v : cval) : cval :=
  if cv_is_bottom v then cv_bottom
  else
    match cv_extract_f64 v with
    | Some fv =>
        CVMap [(base_null,
                IFloat32 (FvalApi.forward_cast Double Single fv))]
    | None => cv_top
    end.

Definition cv_floatofsingle (v : cval) : cval :=
  if cv_is_bottom v then cv_bottom
  else
    match cv_extract_f32 v with
    | Some fv =>
        CVMap [(base_null,
                IFloat64 (FvalApi.forward_cast Single Double fv))]
    | None => cv_top
    end.

Theorem compcert_val_singleoffloat_sound : forall sc bm v (f : float),
  wf_cval sc v ->
  gamma_cc_val_s bm v (Vfloat f) ->
  gamma_cc_val_s bm (cv_singleoffloat v) (Val.singleoffloat (Vfloat f)).
Proof.
  intros sc bm v f Hwf Hg.
  unfold cv_singleoffloat.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_extract_f64 v) as [fv|] eqn:E; [| simpl; exact I].
  destruct (cv_extract_f64_spec sc v fv f Hwf E Hg) as [Hw Hf].
  simpl.
  exact (FvalCompCertBridge.compcert_float_to_single_forward_sound fv f Hf).
Qed.

Theorem compcert_val_floatofsingle_sound : forall sc bm v (f : float32),
  wf_cval sc v ->
  gamma_cc_val_s bm v (Vsingle f) ->
  gamma_cc_val_s bm (cv_floatofsingle v) (Val.floatofsingle (Vsingle f)).
Proof.
  intros sc bm v f Hwf Hg.
  unfold cv_floatofsingle.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_extract_f32 v) as [fv|] eqn:E; [| simpl; exact I].
  destruct (cv_extract_f32_spec sc v fv f Hwf E Hg) as [Hw Hf].
  simpl.
  exact (FvalCompCertBridge.compcert_float_of_single_forward_sound fv f Hf).
Qed.

(** ========================================================================= *)
(** Part 10: Float <-> Int casts:                                             *)
(**          Val.intoffloat / intuoffloat / floatofint / floatofintu          *)
(**          (plus single-precision counterparts)                             *)
(** ========================================================================= *)

Definition cv_cast_float_to_int (sc : Z) (signed : bool) (size : Z) (v : cval) : cval :=
  match v with
  | CVMap [(b, iv)] =>
      if Z.eqb b base_null then
        cv_inject_ival (iv_cast_float_to_int sc signed size iv)
      else cv_top
  | CVMap [] => cv_bottom
  | _ => cv_top
  end.

Definition cv_cast_int_to_float (p : fprec) (v : cval) : cval :=
  match v with
  | CVMap [(b, iv)] =>
      if Z.eqb b base_null then
        cv_inject_ival (iv_cast_int_to_float (fkind_of_fprec p) iv)
      else cv_top
  | CVMap [] => cv_bottom
  | _ => cv_top
  end.

Theorem compcert_val_intoffloat_sound : forall sc bm v (f : float) vres,
  wf_cval sc v ->
  gamma_cc_val_s bm v (Vfloat f) ->
  Val.intoffloat (Vfloat f) = Some vres ->
  gamma_cc_val_s bm (cv_cast_float_to_int sc true 32 v) vres.
Proof.
  intros sc bm v f vres Hwf Hg Hcast.
  simpl in Hcast.
  destruct (Float.to_int f) as [n|] eqn:Eto; [| discriminate].
  inversion Hcast; subst vres. simpl.
  unfold cv_cast_float_to_int.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_int.
    pose proof (FvalCompCertBridge.Float_to_int_spec f n Eto) as [Htz Hrg].
    apply (iv_cast_float_to_int_sound_f64 sc true 32 iv (Binary.B2BSN 53 1024 f) (Int.signed n));
      try assumption; try lia.
Qed.

Theorem compcert_val_intuoffloat_sound : forall sc bm v (f : float) vres,
  wf_cval sc v ->
  gamma_cc_val_u bm v (Vfloat f) ->
  Val.intuoffloat (Vfloat f) = Some vres ->
  gamma_cc_val_u bm (cv_cast_float_to_int sc false 32 v) vres.
Proof.
  intros sc bm v f vres Hwf Hg Hcast.
  simpl in Hcast.
  destruct (Float.to_intu f) as [n|] eqn:Eto; [| discriminate].
  inversion Hcast; subst vres. simpl.
  unfold cv_cast_float_to_int.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_int.
    pose proof (FvalCompCertBridge.Float_to_intu_spec f n Eto) as [Htz Hrg].
    apply (iv_cast_float_to_int_sound_f64 sc false 32 iv (Binary.B2BSN 53 1024 f) (Int.unsigned n));
      try assumption; try lia.
Qed.

Theorem compcert_val_floatofint_sound : forall sc bm v (n : Int.int) vres,
  wf_cval sc v ->
  gamma_cc_val_s bm v (Vint n) ->
  Val.floatofint (Vint n) = Some vres ->
  gamma_cc_val_s bm (cv_cast_int_to_float Double v) vres.
Proof.
  intros sc bm v n vres Hwf Hg Hcast.
  simpl in Hcast. inversion Hcast; subst vres. simpl.
  unfold cv_cast_int_to_float.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_f64.
    pose proof (FvalCompCertBridge.Float_of_int_B2BSN n) as Hconv.
    change (prec_of Double) with 53 in Hconv.
    change (emax_of Double) with 1024 in Hconv.
    rewrite Hconv.
    replace (flt_of_Z 53 1024 (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int.signed n))
      with (flt_of_Z 53 1024 IvalUnified.f64_prec_gt_1 IvalUnified.f64_prec_lt_emax mode_NE (Int.signed n)).
    + apply (iv_cast_int_to_float_sound_f64 sc iv (Int.signed n) Hwiv Hg).
    + unfold flt_of_Z.
      rewrite (FvalCompCertBridge.prec_gt_0_uip 53
                 (prec_gt_0_of_gt_1 53 IvalUnified.f64_prec_gt_1)
                 (prec_gt_0_of_gt_1 53 (prec_of_gt_1 Double))).
      rewrite (FvalCompCertBridge.prec_lt_emax_uip 53 1024
                 (prec_lt_emax_of_lt 53 1024 IvalUnified.f64_prec_lt_emax)
                 (prec_lt_emax_of_lt 53 1024 (prec_of_lt_emax Double))).
      reflexivity.
Qed.

Theorem compcert_val_floatofintu_sound : forall sc bm v (n : Int.int) vres,
  wf_cval sc v ->
  gamma_cc_val_u bm v (Vint n) ->
  Val.floatofintu (Vint n) = Some vres ->
  gamma_cc_val_u bm (cv_cast_int_to_float Double v) vres.
Proof.
  intros sc bm v n vres Hwf Hg Hcast.
  simpl in Hcast. inversion Hcast; subst vres. simpl.
  unfold cv_cast_int_to_float.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_f64.
    pose proof (FvalCompCertBridge.Float_of_intu_B2BSN n) as Hconv.
    change (prec_of Double) with 53 in Hconv.
    change (emax_of Double) with 1024 in Hconv.
    rewrite Hconv.
    replace (flt_of_Z 53 1024 (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int.unsigned n))
      with (flt_of_Z 53 1024 IvalUnified.f64_prec_gt_1 IvalUnified.f64_prec_lt_emax mode_NE (Int.unsigned n)).
    + apply (iv_cast_int_to_float_sound_f64 sc iv (Int.unsigned n) Hwiv Hg).
    + unfold flt_of_Z.
      rewrite (FvalCompCertBridge.prec_gt_0_uip 53
                 (prec_gt_0_of_gt_1 53 IvalUnified.f64_prec_gt_1)
                 (prec_gt_0_of_gt_1 53 (prec_of_gt_1 Double))).
      rewrite (FvalCompCertBridge.prec_lt_emax_uip 53 1024
                 (prec_lt_emax_of_lt 53 1024 IvalUnified.f64_prec_lt_emax)
                 (prec_lt_emax_of_lt 53 1024 (prec_of_lt_emax Double))).
      reflexivity.
Qed.

Theorem compcert_val_intofsingle_sound : forall sc bm v (f : float32) vres,
  wf_cval sc v ->
  gamma_cc_val_s bm v (Vsingle f) ->
  Val.intofsingle (Vsingle f) = Some vres ->
  gamma_cc_val_s bm (cv_cast_float_to_int sc true 32 v) vres.
Proof.
  intros sc bm v f vres Hwf Hg Hcast.
  simpl in Hcast.
  destruct (Float32.to_int f) as [n|] eqn:Eto; [| discriminate].
  inversion Hcast; subst vres. simpl.
  unfold cv_cast_float_to_int.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_int.
    pose proof (FvalCompCertBridge.Float32_to_int_spec f n Eto) as [Htz Hrg].
    apply (iv_cast_float_to_int_sound_f32 sc true 32 iv (Binary.B2BSN 24 128 f) (Int.signed n));
      try assumption; try lia.
Qed.

Theorem compcert_val_intuofsingle_sound : forall sc bm v (f : float32) vres,
  wf_cval sc v ->
  gamma_cc_val_u bm v (Vsingle f) ->
  Val.intuofsingle (Vsingle f) = Some vres ->
  gamma_cc_val_u bm (cv_cast_float_to_int sc false 32 v) vres.
Proof.
  intros sc bm v f vres Hwf Hg Hcast.
  simpl in Hcast.
  destruct (Float32.to_intu f) as [n|] eqn:Eto; [| discriminate].
  inversion Hcast; subst vres. simpl.
  unfold cv_cast_float_to_int.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_int.
    pose proof (FvalCompCertBridge.Float32_to_intu_spec f n Eto) as [Htz Hrg].
    apply (iv_cast_float_to_int_sound_f32 sc false 32 iv (Binary.B2BSN 24 128 f) (Int.unsigned n));
      try assumption; try lia.
Qed.

Theorem compcert_val_singleofint_sound : forall sc bm v (n : Int.int) vres,
  wf_cval sc v ->
  gamma_cc_val_s bm v (Vint n) ->
  Val.singleofint (Vint n) = Some vres ->
  gamma_cc_val_s bm (cv_cast_int_to_float Single v) vres.
Proof.
  intros sc bm v n vres Hwf Hg Hcast.
  simpl in Hcast. inversion Hcast; subst vres. simpl.
  unfold cv_cast_int_to_float.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_f32.
    pose proof (FvalCompCertBridge.Float32_of_int_B2BSN n) as Hconv.
    change (prec_of Single) with 24 in Hconv.
    change (emax_of Single) with 128 in Hconv.
    rewrite Hconv.
    replace (flt_of_Z 24 128 (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int.signed n))
      with (flt_of_Z 24 128 IvalUnified.f32_prec_gt_1 IvalUnified.f32_prec_lt_emax mode_NE (Int.signed n)).
    + apply (iv_cast_int_to_float_sound_f32 sc iv (Int.signed n) Hwiv Hg).
    + unfold flt_of_Z.
      rewrite (FvalCompCertBridge.prec_gt_0_uip 24
                 (prec_gt_0_of_gt_1 24 IvalUnified.f32_prec_gt_1)
                 (prec_gt_0_of_gt_1 24 (prec_of_gt_1 Single))).
      rewrite (FvalCompCertBridge.prec_lt_emax_uip 24 128
                 (prec_lt_emax_of_lt 24 128 IvalUnified.f32_prec_lt_emax)
                 (prec_lt_emax_of_lt 24 128 (prec_of_lt_emax Single))).
      reflexivity.
Qed.

Theorem compcert_val_singleofintu_sound : forall sc bm v (n : Int.int) vres,
  wf_cval sc v ->
  gamma_cc_val_u bm v (Vint n) ->
  Val.singleofintu (Vint n) = Some vres ->
  gamma_cc_val_u bm (cv_cast_int_to_float Single v) vres.
Proof.
  intros sc bm v n vres Hwf Hg Hcast.
  simpl in Hcast. inversion Hcast; subst vres. simpl.
  unfold cv_cast_int_to_float.
  destruct v as [bs org | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact Hg.
  - destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hwiv & _ & _). simpl in Hwiv, Hg.
    apply cv_inject_ival_sound_f32.
    pose proof (FvalCompCertBridge.Float32_of_intu_B2BSN n) as Hconv.
    change (prec_of Single) with 24 in Hconv.
    change (emax_of Single) with 128 in Hconv.
    rewrite Hconv.
    replace (flt_of_Z 24 128 (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int.unsigned n))
      with (flt_of_Z 24 128 IvalUnified.f32_prec_gt_1 IvalUnified.f32_prec_lt_emax mode_NE (Int.unsigned n)).
    + apply (iv_cast_int_to_float_sound_f32 sc iv (Int.unsigned n) Hwiv Hg).
    + unfold flt_of_Z.
      rewrite (FvalCompCertBridge.prec_gt_0_uip 24
                 (prec_gt_0_of_gt_1 24 IvalUnified.f32_prec_gt_1)
                 (prec_gt_0_of_gt_1 24 (prec_of_gt_1 Single))).
      rewrite (FvalCompCertBridge.prec_lt_emax_uip 24 128
                 (prec_lt_emax_of_lt 24 128 IvalUnified.f32_prec_lt_emax)
                 (prec_lt_emax_of_lt 24 128 (prec_of_lt_emax Single))).
      reflexivity.
Qed.

(** ========================================================================= *)
(** Part 9: Concrete x86_64 positive witnesses for pointer arithmetic/cmplu   *)
(** ========================================================================= *)

Definition witness_bm : block_map := fun b => Z.pos b.

Lemma witness_bm_wf : wf_block_map witness_bm.
Proof.
  unfold wf_block_map, witness_bm. split.
  - intro b; lia.
  - intros b1 b2 H; inversion H; reflexivity.
Qed.

Lemma witness_wf_ptr1_4 : wf_cval 8 (CVMap [(1, ISet [4])]).
Proof.
  split; [exact I |].
  constructor; [| constructor].
  unfold wf_cval_entry; simpl; repeat split; try (cbn; lia); intros; exact I.
Qed.

Lemma witness_wf_int_2 : wf_cval 8 (CVMap [(base_null, ISet [2])]).
Proof.
  split; [exact I |].
  constructor; [| constructor].
  unfold wf_cval_entry, base_null; simpl; repeat split; try (cbn; lia); intros; exact I.
Qed.

Lemma witness_wf_ptr1_1 : wf_cval 8 (CVMap [(1, ISet [1])]).
Proof.
  split; [exact I |].
  constructor; [| constructor].
  unfold wf_cval_entry; simpl; repeat split; try (cbn; lia); intros; exact I.
Qed.

Example witness_compcert_val_add_ptr_int_unsigned_sound :
  gamma_cc_val_u witness_bm
    (cv_add_untyped 1 (CVMap [(1, ISet [4])]) (CVMap [(base_null, ISet [2])]))
    (Val.addl (Vptr 1%positive (Ptrofs.repr 4)) (Val.longofintu (Vint (Int.repr 2)))).
Proof.
  apply (compcert_val_add_ptr_int_unsigned_sound 8 witness_bm
           (CVMap [(1, ISet [4])]) (CVMap [(base_null, ISet [2])])
           1%positive (Ptrofs.repr 4) (Int.repr 2)).
  - reflexivity.
  - exact witness_wf_ptr1_4.
  - exact witness_wf_int_2.
  - unfold gamma_cc_val_u, gamma_cc_val, witness_bm; simpl.
    split; [lia | left; reflexivity].
  - unfold gamma_cc_val_u, gamma_cc_val, base_null; simpl.
    left; reflexivity.
  - vm_compute; split; discriminate.
Qed.

Example witness_compcert_val_add_ptr_int_signed_sound :
  gamma_cc_val_s witness_bm
    (cv_add_untyped 1 (CVMap [(1, ISet [4])]) (CVMap [(base_null, ISet [2])]))
    (Val.addl (Vptr 1%positive (Ptrofs.repr 4)) (Val.longofint (Vint (Int.repr 2)))).
Proof.
  apply (compcert_val_add_ptr_int_signed_sound 8 witness_bm
           (CVMap [(1, ISet [4])]) (CVMap [(base_null, ISet [2])])
           1%positive (Ptrofs.repr 4) (Int.repr 2)).
  - reflexivity.
  - exact witness_wf_ptr1_4.
  - exact witness_wf_int_2.
  - unfold gamma_cc_val_s, gamma_cc_val, witness_bm; simpl.
    split; [lia | left; reflexivity].
  - unfold gamma_cc_val_s, gamma_cc_val, base_null; simpl.
    left; reflexivity.
  - vm_compute; split; discriminate.
Qed.

Example witness_compcert_val_add_int_ptr_unsigned_sound :
  gamma_cc_val_u witness_bm
    (cv_add_untyped 1 (CVMap [(base_null, ISet [2])]) (CVMap [(1, ISet [4])]))
    (Val.addl (Val.longofintu (Vint (Int.repr 2))) (Vptr 1%positive (Ptrofs.repr 4))).
Proof.
  apply (compcert_val_add_int_ptr_unsigned_sound 8 witness_bm
           (CVMap [(base_null, ISet [2])]) (CVMap [(1, ISet [4])])
           (Int.repr 2) 1%positive (Ptrofs.repr 4)).
  - reflexivity.
  - exact witness_wf_int_2.
  - exact witness_wf_ptr1_4.
  - unfold gamma_cc_val_u, gamma_cc_val, base_null; simpl.
    left; reflexivity.
  - unfold gamma_cc_val_u, gamma_cc_val, witness_bm; simpl.
    split; [lia | left; reflexivity].
  - vm_compute; split; discriminate.
Qed.

Example witness_compcert_val_addl_long_ptr_unsigned_sound :
  gamma_cc_val_u witness_bm
    (cv_add_untyped 1 (CVMap [(base_null, ISet [2])]) (CVMap [(1, ISet [4])]))
    (Val.addl (Vlong (Int64.repr 2)) (Vptr 1%positive (Ptrofs.repr 4))).
Proof.
  apply (compcert_val_addl_long_ptr_unsigned_sound 8 witness_bm
           (CVMap [(base_null, ISet [2])]) (CVMap [(1, ISet [4])])
           (Int64.repr 2) 1%positive (Ptrofs.repr 4)).
  - reflexivity.
  - exact witness_wf_int_2.
  - exact witness_wf_ptr1_4.
  - unfold gamma_cc_val_u, gamma_cc_val, base_null; simpl.
    left; reflexivity.
  - unfold gamma_cc_val_u, gamma_cc_val, witness_bm; simpl.
    split; [lia | left; reflexivity].
  - vm_compute; split; discriminate.
Qed.

Example witness_compcert_val_sub_ptr_int_unsigned_sound :
  gamma_cc_val_u witness_bm
    (cv_sub_untyped_pointwise 1 (CVMap [(1, ISet [4])]) (CVMap [(base_null, ISet [2])]))
    (Val.subl (Vptr 1%positive (Ptrofs.repr 4)) (Val.longofintu (Vint (Int.repr 2)))).
Proof.
  apply (compcert_val_sub_ptr_int_unsigned_sound 8 witness_bm
           (CVMap [(1, ISet [4])]) (CVMap [(base_null, ISet [2])])
           1%positive (Ptrofs.repr 4) (Int.repr 2)).
  - reflexivity.
  - exact witness_wf_ptr1_4.
  - exact witness_wf_int_2.
  - unfold gamma_cc_val_u, gamma_cc_val, witness_bm; simpl.
    split; [lia | left; reflexivity].
  - unfold gamma_cc_val_u, gamma_cc_val, base_null; simpl.
    left; reflexivity.
  - vm_compute; split; discriminate.
Qed.

Example witness_compcert_val_sub_same_ptr_signed_sound :
  gamma_cc_val_s witness_bm
    (cv_sub_untyped_pointwise 1 (CVMap [(1, ISet [4])]) (CVMap [(1, ISet [1])]))
    (Val.loword (Val.subl (Vptr 1%positive (Ptrofs.repr 4)) (Vptr 1%positive (Ptrofs.repr 1)))).
Proof.
  apply (compcert_val_sub_same_ptr_signed_sound 8 witness_bm
           (CVMap [(1, ISet [4])]) (CVMap [(1, ISet [1])])
           1%positive (Ptrofs.repr 4) (Ptrofs.repr 1)).
  - reflexivity.
  - exact witness_wf_ptr1_4.
  - exact witness_wf_ptr1_1.
  - unfold gamma_cc_val_s, gamma_cc_val, witness_bm; simpl.
    split; [lia | left; reflexivity].
  - unfold gamma_cc_val_s, gamma_cc_val, witness_bm; simpl.
    split; [lia | left; reflexivity].
  - vm_compute; split; discriminate.
Qed.

Example witness_compcert_val_cmplu_ptr_sound :
  exists m b,
    ctruth_agrees_bool
      (cv_forward_comp_ptr (cc_to_crel Clt)
         (CVMap [(witness_bm b, ISet [1])]) (CVMap [(witness_bm b, ISet [4])]))
      true /\
    Val.cmplu (Mem.valid_pointer m) Clt
      (Vptr b (Ptrofs.repr 1)) (Vptr b (Ptrofs.repr 4)) = Some Vtrue.
Proof.
  destruct (Mem.alloc Mem.empty 0 8) as [m b] eqn:Halloc.
  exists m, b.
  assert (Hwf1 : wf_cval 8 (CVMap [(witness_bm b, ISet [1])])).
  { split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry, witness_bm; simpl; repeat split; try (cbn; lia); intros; exact I. }
  assert (Hwf4 : wf_cval 8 (CVMap [(witness_bm b, ISet [4])])).
  { split; [exact I |]. constructor; [| constructor].
    unfold wf_cval_entry, witness_bm; simpl; repeat split; try (cbn; lia); intros; exact I. }
  assert (Hv1 : Mem.valid_pointer m b 1 = true).
  { apply Mem.valid_pointer_nonempty_perm.
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Halloc | lia] | constructor]. }
  assert (Hv4 : Mem.valid_pointer m b 4 = true).
  { apply Mem.valid_pointer_nonempty_perm.
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Halloc | lia] | constructor]. }
  assert (Hcmp : Val.cmplu_bool (Mem.valid_pointer m) Clt
                   (Vptr b (Ptrofs.repr 1)) (Vptr b (Ptrofs.repr 4)) = Some true).
  { unfold Val.cmplu_bool; simpl.
    rewrite dec_eq_true.
    change (Ptrofs.unsigned (Ptrofs.repr 1)) with 1.
    change (Ptrofs.unsigned (Ptrofs.repr 4)) with 4.
    rewrite Hv1, Hv4. reflexivity. }
  pose proof (compcert_val_cmplu_ptr_sound 8 witness_bm m Clt
                (CVMap [(witness_bm b, ISet [1])]) (CVMap [(witness_bm b, ISet [4])])
                b (Ptrofs.repr 1) b (Ptrofs.repr 4) true
                witness_bm_wf Hwf1 Hwf4) as Hthm.
  destruct Hthm as [Hag Hval].
  - unfold gamma_cc_val_u, gamma_cc_val, witness_bm; simpl.
    rewrite Pos.eqb_refl. split; [lia | left; reflexivity].
  - unfold gamma_cc_val_u, gamma_cc_val, witness_bm; simpl.
    rewrite Pos.eqb_refl. split; [lia | left; reflexivity].
  - exact Hcmp.
  - split; [exact Hag |].
    assert (Hct : cv_forward_comp_ptr (cc_to_crel Clt)
                    (CVMap [(witness_bm b, ISet [1])]) (CVMap [(witness_bm b, ISet [4])]) = CTTrue).
    { unfold cv_forward_comp_ptr, witness_bm.
      assert (Hp : (0 <? Z.pos b) = true) by (apply Z.ltb_lt; lia).
      rewrite Hp, Z.eqb_refl. reflexivity. }
    rewrite Hct in Hval. exact Hval.
Qed.
