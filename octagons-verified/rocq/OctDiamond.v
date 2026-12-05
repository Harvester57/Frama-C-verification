From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith.
From OctagonsVerified Require Import OctTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Scalar [oct_val] operations                                               *)
(** ========================================================================= *)

Definition ov_is_included (v1 v2 : oct_val) : bool :=
  match v1, v2 with
  | OVInt t1, OVInt t2 => IvalSpec.is_included t1 t2
  | OVFloat f1, OVFloat f2 => FvalLattice.is_included prec64 emax64 f1 f2
  | _, _ => false
  end.

Definition ov_join (v1 v2 : oct_val) : oct_val :=
  match v1, v2 with
  | OVInt t1, OVInt t2 => OVInt (IvalLattice.join t1 t2)
  | OVFloat f1, OVFloat f2 => OVFloat (FvalLattice.join prec64 emax64 f1 f2)
  | _, _ => ov_top (ov_kind v1)
  end.

(** Real-sound narrowing on [fval64]: agrees with [FvalLattice.narrow] on all
    IEEE-754 intervals except when the narrowed bounds are [+0.0, -0.0], where
    both endpoints represent real [0] so we return [[-0.0, +0.0]] to preserve
    soundness of [gamma_fval_real]. *)
Definition fval_narrow_real (v1 v2 : fval64) : oct_result fval64 :=
  match v1, v2 with
  | FNaN, FNaN => OVal FNaN
  | FNaN, FItv _ _ n2 => if n2 then OVal FNaN else OBot
  | FItv _ _ n1, FNaN => if n1 then OVal FNaN else OBot
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      let lo := flt_max prec64 emax64 lo1 lo2 in
      let hi := flt_min prec64 emax64 hi1 hi2 in
      let hn := n1 && n2 in
      if flt_leb prec64 emax64 lo hi then OVal (FItv lo hi hn)
      else if flt_eqb prec64 emax64 lo (flt_pos_zero prec64 emax64) &&
              flt_eqb prec64 emax64 hi (flt_neg_zero prec64 emax64) then
        OVal (FItv (flt_neg_zero prec64 emax64) (flt_pos_zero prec64 emax64) hn)
      else if hn then OVal FNaN
      else OBot
  end.

Definition ov_narrow (v1 v2 : oct_val) : oct_result oct_val :=
  match v1, v2 with
  | OVInt t1, OVInt t2 =>
      match IvalLattice.narrow t1 t2 with
      | IvalSpec.Bottom => OBot
      | IvalSpec.Value t => OVal (OVInt t)
      end
  | OVFloat f1, OVFloat f2 =>
      match fval_narrow_real f1 f2 with
      | OBot => OBot
      | OVal f => OVal (OVFloat f)
      end
  | _, _ => OBot
  end.

Definition ov_widen (hints : list Z) (v1 v2 : oct_val) : oct_val :=
  match v1, v2 with
  | OVInt t1, OVInt t2 => OVInt (IvalLattice.widen hints t1 t2)
  | OVFloat f1, OVFloat f2 =>
      OVFloat (FvalLattice.widen prec64 emax64 prec64_gt_1 prec64_lt_emax64 [] f1 f2)
  | _, _ => ov_top (ov_kind v1)
  end.

Definition ov_neg (v : oct_val) : oct_val :=
  match v with
  | OVInt t => OVInt (IvalArith.neg t)
  | OVFloat f => OVFloat (FvalArith.neg prec64 emax64 f)
  end.

(** Directed-rounding real-valued addition on [fval64]:
    rounds lower bound down ([mode_DN]) and upper bound up ([mode_UP]) on
    finite intervals, and falls back to [FvalSpec.top] whenever any endpoint
    is infinite or NaN may be present. *)
Definition fval_add_real (v1 v2 : fval64) : fval64 :=
  match v1, v2 with
  | FItv b1 e1 false, FItv b2 e2 false =>
      if flt_is_finite prec64 emax64 b1 && flt_is_finite prec64 emax64 e1 &&
         flt_is_finite prec64 emax64 b2 && flt_is_finite prec64 emax64 e2 then
        let lo := flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_DN b1 b2 in
        let hi := flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_UP e1 e2 in
        FItv lo hi false
      else
        FvalSpec.top prec64 emax64
  | _, _ => FvalSpec.top prec64 emax64
  end.

Definition fval_sub_real (v1 v2 : fval64) : fval64 :=
  fval_add_real v1 (FvalArith.neg prec64 emax64 v2).

Definition ov_add (v1 v2 : oct_val) : oct_val :=
  match v1, v2 with
  | OVInt t1, OVInt t2 => OVInt (IvalArith.add t1 t2)
  | OVFloat f1, OVFloat f2 => OVFloat (fval_add_real f1 f2)
  | _, _ => ov_top (ov_kind v1)
  end.

Definition ov_sub (v1 v2 : oct_val) : oct_val :=
  match v1, v2 with
  | OVInt t1, OVInt t2 => OVInt (IvalArith.sub t1 t2)
  | OVFloat f1, OVFloat f2 => OVFloat (fval_sub_real f1 f2)
  | _, _ => ov_top (ov_kind v1)
  end.

Definition ov_apply (op : operation) (v1 v2 : oct_val) : oct_val :=
  match op with
  | OpAdd => ov_add v1 v2
  | OpSub => ov_sub v1 v2
  end.

Definition ov_singleton_int (z : Z) : oct_val :=
  OVInt (IvalSpec.inject_singleton z).

Definition ov_range_int (mn mx : option Z) : oct_val :=
  OVInt (IvalSpec.inject_range mn mx).

Definition ov_singleton_float (f : flt64) : oct_val :=
  OVFloat (FvalSpec.singleton prec64 emax64 f).

(** ========================================================================= *)
(** Diamond operations                                                        *)
(** ========================================================================= *)

Definition diamond_top (k : var_kind) : diamond :=
  mk_diamond (ov_top k) (ov_top k).

Definition diamond_is_top (d : diamond) : bool :=
  ov_is_top d.(d_add) && ov_is_top d.(d_sub).

Definition diamond_make (op : operation) (v : oct_val) : diamond :=
  match op with
  | OpAdd => mk_diamond v (ov_top (ov_kind v))
  | OpSub => mk_diamond (ov_top (ov_kind v)) v
  end.

Definition diamond_swap (sw : bool) (d : diamond) : diamond :=
  if sw then mk_diamond d.(d_add) (ov_neg d.(d_sub)) else d.

Definition diamond_neg (d : diamond) : diamond :=
  mk_diamond (ov_neg d.(d_add)) (ov_neg d.(d_sub)).

Definition diamond_is_included (d1 d2 : diamond) : bool :=
  ov_is_included d1.(d_add) d2.(d_add) && ov_is_included d1.(d_sub) d2.(d_sub).

Definition diamond_join (d1 d2 : diamond) : diamond :=
  mk_diamond (ov_join d1.(d_add) d2.(d_add)) (ov_join d1.(d_sub) d2.(d_sub)).

Definition diamond_narrow (d1 d2 : diamond) : oct_result diamond :=
  match ov_narrow d1.(d_add) d2.(d_add), ov_narrow d1.(d_sub) d2.(d_sub) with
  | OVal a, OVal s => OVal (mk_diamond a s)
  | _, _ => OBot
  end.

Definition diamond_widen (hints : list Z) (d1 d2 : diamond) : diamond :=
  mk_diamond (ov_widen hints d1.(d_add) d2.(d_add)) (ov_widen hints d1.(d_sub) d2.(d_sub)).

Definition diamond_from_intervals (v1 v2 : oct_val) : diamond :=
  mk_diamond (ov_add v1 v2) (ov_sub v1 v2).

Definition diamond_transitive (d_xy d_yz : diamond) : oct_result diamond :=
  let xz_add_1 := ov_sub d_xy.(d_add) d_yz.(d_sub) in
  let xz_add_2 := ov_add d_xy.(d_sub) d_yz.(d_add) in
  let xz_sub_1 := ov_sub d_xy.(d_add) d_yz.(d_add) in
  let xz_sub_2 := ov_add d_xy.(d_sub) d_yz.(d_sub) in
  match ov_narrow xz_add_1 xz_add_2, ov_narrow xz_sub_1 xz_sub_2 with
  | OVal a, OVal s => OVal (mk_diamond a s)
  | _, _ => OBot
  end.

(** ========================================================================= *)
(** Real-valued helper lemmas for [fval64] (Flocq / Stdlib.Reals)             *)
(** ========================================================================= *)

Lemma fval_is_top_iff : forall fv,
  FvalSpec.wf fv ->
  fval_is_top fv = true <-> fv = FvalSpec.top prec64 emax64.
Proof.
  intros [| lo hi hn] Hwf; unfold fval_is_top, FvalSpec.top; simpl.
  - split; intro H; discriminate.
  - destruct Hwf as [Hlo [Hhi _]].
    rewrite !andb_true_iff, !flt_eqb_eq by (try exact prec64_gt_1; try exact prec64_lt_emax64; assumption).
    split.
    + intros [[-> ->] ->]. reflexivity.
    + intro H. inversion H; subst. repeat split; reflexivity.
Qed.

Lemma gamma_fval_real_top : forall r,
  gamma_fval_real (FvalSpec.top prec64 emax64) r.
Proof.
  intros r. unfold gamma_fval_real, FvalSpec.top, flt_le_R, R_le_flt.
  simpl. split; exact I.
Qed.

Lemma gamma_float_rel_top : forall op fx fy,
  gamma_float_rel (FvalSpec.top prec64 emax64) op fx fy.
Proof.
  intros op fx fy. unfold gamma_float_rel.
  destruct (flt_is_finite prec64 emax64 fx && flt_is_finite prec64 emax64 fy).
  - apply gamma_fval_real_top.
  - reflexivity.
Qed.

Lemma flt_le_R_mono : forall x y r,
  flt_le x y -> flt_le_R y r -> flt_le_R x r.
Proof.
  intros x y r Hxy Hyr.
  pose proof Hxy as [Hnx [Hny _]].
  destruct x as [sx | [] | | sx mx ex Hx]; destruct y as [sy | [] | | sy my ey Hy];
    cbn [flt_le_R] in *; try exact I; try contradiction; try discriminate;
    try (apply flt_le_B2R in Hxy; [lra | exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity]);
    (unfold flt_le, flt_total_compare in Hxy; destruct Hxy as [_ [_ Hc]]; exfalso; try destruct sx; try destruct sy; apply Hc; reflexivity).
Qed.

Lemma R_le_flt_mono : forall x y r,
  flt_le x y -> R_le_flt r x -> R_le_flt r y.
Proof.
  intros x y r Hxy Hrx.
  pose proof Hxy as [Hnx [Hny _]].
  destruct x as [sx | [] | | sx mx ex Hx]; destruct y as [sy | [] | | sy my ey Hy];
    cbn [R_le_flt] in *; try exact I; try contradiction; try discriminate;
    try (apply flt_le_B2R in Hxy; [lra | exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity]);
    (unfold flt_le, flt_total_compare in Hxy; destruct Hxy as [_ [_ Hc]]; exfalso; try destruct sx; try destruct sy; apply Hc; reflexivity).
Qed.

Lemma flt_le_R_trans : forall x r1 r2,
  flt_le_R x r1 -> (r1 <= r2)%R -> flt_le_R x r2.
Proof.
  intros [s | [] | | s m e H] r1 r2 H1 Hle; simpl in *; try exact I; try contradiction; lra.
Qed.

Lemma R_le_flt_trans : forall r1 r2 x,
  (r1 <= r2)%R -> R_le_flt r2 x -> R_le_flt r1 x.
Proof.
  intros r1 r2 [s | [] | | s m e H] Hle H2; simpl in *; try exact I; try contradiction; lra.
Qed.

Lemma gamma_fval_implies_real : forall fv x,
  FvalSpec.gamma fv x ->
  flt_is_finite prec64 emax64 x = true ->
  gamma_fval_real fv (B2R x).
Proof.
  intros [| lo hi hn] x Hx Hfin; unfold FvalSpec.gamma, gamma_fval_real in *.
  - apply flt_is_finite_spec in Hfin. destruct Hfin as [Hnn _]. congruence.
  - apply flt_is_finite_spec in Hfin. destruct Hfin as [Hnn Hninf].
    rewrite Hnn in Hx. destruct Hx as [Hlo Hhi].
    assert (Hfx : flt_is_finite prec64 emax64 x = true) by (apply flt_is_finite_spec; auto).
    split.
    + destruct lo as [s | [] | | s m e H]; simpl; try exact I.
      * apply flt_le_B2R in Hlo; [exact Hlo | exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | exact Hfx].
      * pose proof (flt_le_antisym prec64 emax64 _ _ prec64_gt_1 prec64_lt_emax64
                      (flt_le_pos_inf prec64 emax64 x prec64_gt_1 prec64_lt_emax64 Hnn) Hlo) as Heq.
        subst x. discriminate.
      * destruct Hlo as [Hbad _]; discriminate.
      * apply flt_le_B2R in Hlo; [exact Hlo | exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | exact Hfx].
    + destruct hi as [s | [] | | s m e H]; simpl; try exact I.
      * apply flt_le_B2R in Hhi; [exact Hhi | exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hfx | reflexivity].
      * pose proof (flt_le_antisym prec64 emax64 _ _ prec64_gt_1 prec64_lt_emax64
                      Hhi (flt_neg_inf_le prec64 emax64 x prec64_gt_1 prec64_lt_emax64 Hnn)) as Heq.
        subst x. discriminate.
      * destruct Hhi as [_ [Hbad _]]; discriminate.
      * apply flt_le_B2R in Hhi; [exact Hhi | exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hfx | reflexivity].
Qed.

Lemma flt_le_R_neg : forall x r,
  R_le_flt r x -> flt_le_R (flt_neg prec64 emax64 x) (- r)%R.
Proof.
  intros [s | [] | | s m e H] r Hrx; cbn [flt_neg Bopp flt_le_R R_le_flt] in *;
    try exact I; try contradiction.
  - cbn [B2R] in *. lra.
  - change (B754_finite (negb s) m e H) with (Bopp (B754_finite s m e H)).
    rewrite B2R_Bopp. lra.
Qed.

Lemma R_le_flt_neg : forall x r,
  flt_le_R x r -> R_le_flt (- r)%R (flt_neg prec64 emax64 x).
Proof.
  intros [s | [] | | s m e H] r Hxr; cbn [flt_neg Bopp flt_le_R R_le_flt] in *;
    try exact I; try contradiction.
  - cbn [B2R] in *. lra.
  - change (B754_finite (negb s) m e H) with (Bopp (B754_finite s m e H)).
    rewrite B2R_Bopp. lra.
Qed.

Lemma gamma_fval_real_neg : forall fv r,
  gamma_fval_real fv r ->
  gamma_fval_real (FvalArith.neg prec64 emax64 fv) (- r)%R.
Proof.
  intros [| lo hi hn] r Hr; unfold gamma_fval_real, FvalArith.neg in *; [contradiction |].
  destruct Hr as [Hlo Hhi].
  split; [apply flt_le_R_neg; exact Hhi | apply R_le_flt_neg; exact Hlo].
Qed.

Lemma fval_is_top_neg : forall fv,
  fval_is_top fv = true ->
  fval_is_top (FvalArith.neg prec64 emax64 fv) = true.
Proof.
  intros [| lo hi hn] H; unfold fval_is_top, FvalArith.neg in *; [discriminate |].
  rewrite !andb_true_iff in H. destruct H as [[-> Hlo] Hhi].
  apply flt_eqb_eq in Hlo; try exact prec64_gt_1; try exact prec64_lt_emax64.
  apply flt_eqb_eq in Hhi; try exact prec64_gt_1; try exact prec64_lt_emax64.
  subst lo hi. reflexivity.
Qed.

Lemma B2R_flt_le_R : forall x r,
  flt_is_finite prec64 emax64 x = true ->
  (B2R x <= r)%R -> flt_le_R x r.
Proof.
  intros [s | [] | | s m e H] r Hfin Hle; simpl in *; try discriminate; exact Hle.
Qed.

Lemma R_le_B2R_flt : forall r x,
  flt_is_finite prec64 emax64 x = true ->
  (r <= B2R x)%R -> R_le_flt r x.
Proof.
  intros r [s | [] | | s m e H] Hfin Hle; simpl in *; try discriminate; exact Hle.
Qed.

Lemma flt_add_DN_le_R : forall x y,
  flt_is_finite prec64 emax64 x = true ->
  flt_is_finite prec64 emax64 y = true ->
  flt_le_R (flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_DN x y) (B2R x + B2R y)%R.
Proof.
  intros x y Hfx Hfy.
  pose proof (Bplus_is_flocq_rounded prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_DN x y Hfx Hfy) as Hr.
  unfold is_flocq_rounded in Hr.
  set (res := flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_DN x y) in *.
  set (rnd := Generic_fmt.round radix2 (SpecFloat.fexp prec64 emax64) (round_mode mode_DN) (B2R x + B2R y)) in *.
  pose proof (valid_exp_fexp prec64 emax64 prec64_gt_1 prec64_lt_emax64) as Hve.
  assert (Hrnd_le : (rnd <= B2R x + B2R y)%R).
  { subst rnd. simpl. apply Generic_fmt.round_DN_pt. exact Hve. }
  destruct (Rlt_bool_spec (Rabs rnd) (bpow radix2 emax64)) as [Hb | Hb].
  - destruct Hr as [Hres [Hfin _]].
    apply B2R_flt_le_R; [exact Hfin | lra].
  - apply binary_overflow_eq with (Hprec := prec64_gt_1) (Hmax := prec64_lt_emax64) in Hr.
    rewrite Hr.
    destruct (Rlt_bool_spec (B2R x + B2R y) 0) as [Hneg | Hpos].
    + exact I.
    + cbn [overflow_to_inf].
      apply B2R_flt_le_R; [reflexivity |].
      assert (Hmax_lt : (B2R (flt_max_fin prec64 emax64 prec64_gt_1 prec64_lt_emax64) < bpow radix2 emax64)%R).
      { pose proof (abs_B2R_lt_emax _ _ (flt_max_fin prec64 emax64 prec64_gt_1 prec64_lt_emax64)) as Hlt.
        unfold Rabs in Hlt. destruct (Rcase_abs _); lra. }
      assert (Hrnd_ge0 : (0 <= rnd)%R).
      { subst rnd. rewrite <- (Generic_fmt.round_0 radix2 (SpecFloat.fexp prec64 emax64) (round_mode mode_DN)).
        apply Generic_fmt.round_le; [exact Hve | apply valid_rnd_round_mode | exact Hpos]. }
      rewrite Rabs_pos_eq in Hb by exact Hrnd_ge0.
      lra.
Qed.

Lemma R_le_flt_add_UP : forall x y,
  flt_is_finite prec64 emax64 x = true ->
  flt_is_finite prec64 emax64 y = true ->
  R_le_flt (B2R x + B2R y)%R (flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_UP x y).
Proof.
  intros x y Hfx Hfy.
  pose proof (Bplus_is_flocq_rounded prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_UP x y Hfx Hfy) as Hr.
  unfold is_flocq_rounded in Hr.
  set (res := flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_UP x y) in *.
  set (rnd := Generic_fmt.round radix2 (SpecFloat.fexp prec64 emax64) (round_mode mode_UP) (B2R x + B2R y)) in *.
  pose proof (valid_exp_fexp prec64 emax64 prec64_gt_1 prec64_lt_emax64) as Hve.
  assert (Hrnd_ge : (B2R x + B2R y <= rnd)%R).
  { subst rnd. simpl. apply Generic_fmt.round_UP_pt. exact Hve. }
  destruct (Rlt_bool_spec (Rabs rnd) (bpow radix2 emax64)) as [Hb | Hb].
  - destruct Hr as [Hres [Hfin _]].
    apply R_le_B2R_flt; [exact Hfin | lra].
  - apply binary_overflow_eq with (Hprec := prec64_gt_1) (Hmax := prec64_lt_emax64) in Hr.
    rewrite Hr.
    destruct (Rlt_bool_spec (B2R x + B2R y) 0) as [Hneg | Hpos].
    + cbn [overflow_to_inf].
      apply R_le_B2R_flt; [reflexivity |].
      assert (Hmin_gt : (- bpow radix2 emax64 < B2R (flt_min_fin prec64 emax64 prec64_gt_1 prec64_lt_emax64))%R).
      { unfold flt_min_fin, flt_neg. rewrite B2R_Bopp.
        pose proof (abs_B2R_lt_emax _ _ (flt_max_fin prec64 emax64 prec64_gt_1 prec64_lt_emax64)) as Hlt.
        unfold Rabs in Hlt. destruct (Rcase_abs _); lra. }
      assert (Hrnd_le0 : (rnd <= 0)%R).
      { subst rnd. rewrite <- (Generic_fmt.round_0 radix2 (SpecFloat.fexp prec64 emax64) (round_mode mode_UP)).
        apply Generic_fmt.round_le; [exact Hve | apply valid_rnd_round_mode | lra]. }
      rewrite Rabs_left1 in Hb by exact Hrnd_le0.
      eapply Rle_trans; [exact Hrnd_ge |].
      eapply Rle_trans; [| apply Rlt_le; exact Hmin_gt].
      lra.
    + exact I.
Qed.

Lemma B2R_finite_neq_0 : forall s m e H,
  B2R (@B754_finite prec64 emax64 s m e H) <> 0%R.
Proof.
  intros s m e H Hz.
  apply (B2R_zero_iff prec64 emax64 (B754_finite s m e H) eq_refl) in Hz.
  destruct Hz; discriminate.
Qed.

Lemma flt_add_DN_UP_le : forall b1 e1 b2 e2,
  flt_is_finite prec64 emax64 b1 = true ->
  flt_is_finite prec64 emax64 e1 = true ->
  flt_is_finite prec64 emax64 b2 = true ->
  flt_is_finite prec64 emax64 e2 = true ->
  flt_le b1 e1 ->
  flt_le b2 e2 ->
  flt_le (flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_DN b1 b2)
         (flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_UP e1 e2).
Proof.
  intros b1 e1 b2 e2 Hfb1 Hfe1 Hfb2 Hfe2 Hle1 Hle2.
  pose proof (flt_add_DN_le_R b1 b2 Hfb1 Hfb2) as Hdn.
  pose proof (R_le_flt_add_UP e1 e2 Hfe1 Hfe2) as Hup.
  pose proof (flt_le_B2R prec64 emax64 b1 e1 prec64_gt_1 prec64_lt_emax64 Hfb1 Hfe1 Hle1) as Hr1.
  pose proof (flt_le_B2R prec64 emax64 b2 e2 prec64_gt_1 prec64_lt_emax64 Hfb2 Hfe2 Hle2) as Hr2.
  pose proof (Bplus_is_flocq_rounded prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_DN b1 b2 Hfb1 Hfb2) as Hrdn.
  pose proof (Bplus_is_flocq_rounded prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_UP e1 e2 Hfe1 Hfe2) as Hrup.
  set (lo := flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_DN b1 b2) in *.
  set (hi := flt_add prec64 emax64 prec64_gt_1 prec64_lt_emax64 mode_UP e1 e2) in *.
  assert (Hnlo : flt_is_nan prec64 emax64 lo = false).
  { destruct (flt_is_nan prec64 emax64 lo) eqn:E; [| reflexivity].
    apply flt_is_nan_iff in E. rewrite E in Hdn. contradiction. }
  assert (Hnhi : flt_is_nan prec64 emax64 hi = false).
  { destruct (flt_is_nan prec64 emax64 hi) eqn:E; [| reflexivity].
    apply flt_is_nan_iff in E. rewrite E in Hup. contradiction. }
  destruct lo as [slo | [] | | slo mlo elo Hlo];
  destruct hi as [shi | [] | | shi mhi ehi Hhi];
    cbn [flt_le_R R_le_flt] in *; try contradiction; try discriminate;
    try (apply flt_neg_inf_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity]);
    try (apply flt_le_pos_inf; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity]).
  - (* both zero: only impossible case is lo = +0.0 and hi = -0.0 *)
    destruct slo, shi.
    + apply flt_le_refl; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity].
    + apply flt_lt_le_weak; [exact prec64_gt_1 | exact prec64_lt_emax64 | apply flt_neg_zero_lt_pos_zero; [exact prec64_gt_1 | exact prec64_lt_emax64]].
    + exfalso.
      cbn [B2R] in Hdn, Hup.
      assert (Hsum1 : (B2R b1 + B2R b2 = 0)%R) by lra.
      assert (Hsum2 : (B2R e1 + B2R e2 = 0)%R) by lra.
      unfold is_flocq_rounded in Hrdn, Hrup.
      rewrite Hsum1, Generic_fmt.round_0, Rabs_R0, Rlt_bool_true in Hrdn
        by (try apply valid_rnd_round_mode; apply bpow_gt_0).
      rewrite Hsum2, Generic_fmt.round_0, Rabs_R0, Rlt_bool_true in Hrup
        by (try apply valid_rnd_round_mode; apply bpow_gt_0).
      destruct Hrdn as [_ [_ Hsdn]]. destruct Hrup as [_ [_ Hsup]].
      specialize (Hsdn eq_refl). specialize (Hsup eq_refl).
      rewrite (Rcompare_Eq 0 0 eq_refl) in Hsdn, Hsup.
      simpl in Hsdn, Hsup.
      symmetry in Hsdn. rewrite orb_false_iff in Hsdn. destruct Hsdn as [Hsb1 Hsb2].
      assert (Hse1 : flt_sign prec64 emax64 e1 = false).
      { apply flt_sign_ge_pos_zero; [exact prec64_gt_1 | exact prec64_lt_emax64 | apply flt_is_finite_spec in Hfe1; tauto |].
        eapply flt_le_trans; [exact prec64_gt_1 | exact prec64_lt_emax64 | | exact Hle1].
        apply flt_sign_ge_pos_zero; [exact prec64_gt_1 | exact prec64_lt_emax64 | apply flt_is_finite_spec in Hfb1; tauto | exact Hsb1]. }
      rewrite Hse1 in Hsup. simpl in Hsup. discriminate.
    + apply flt_le_refl; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity].
  - apply B2R_le_flt_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity | lra |].
    intros _ _.
    cbn [B2R] in Hdn.
    assert (Hpos : (0 < B2R (B754_finite shi mhi ehi Hhi))%R).
    { destruct (Rle_lt_or_eq_dec _ _ (ltac:(lra) : (0 <= B2R (B754_finite shi mhi ehi Hhi))%R)) as [Hlt | Heq]; [exact Hlt |].
      exfalso. apply (B2R_finite_neq_0 shi mhi ehi Hhi). symmetry. exact Heq. }
    apply B2R_sign_pos; [reflexivity | exact Hpos].
  - apply B2R_le_flt_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity | lra |].
    intros Hz _. exfalso. exact (B2R_finite_neq_0 slo mlo elo Hlo Hz).
  - apply B2R_le_flt_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity | lra |].
    intros Hz _. exfalso. exact (B2R_finite_neq_0 slo mlo elo Hlo Hz).
Qed.

Lemma fval_add_real_wf : forall v1 v2,
  FvalSpec.wf v1 -> FvalSpec.wf v2 ->
  FvalSpec.wf (fval_add_real v1 v2).
Proof.
  intros [| b1 e1 []] [| b2 e2 []] Hwf1 Hwf2; unfold fval_add_real;
    try (apply FvalSpec.top_wf; [exact prec64_gt_1 | exact prec64_lt_emax64]).
  destruct (flt_is_finite prec64 emax64 b1) eqn:Hfb1;
  destruct (flt_is_finite prec64 emax64 e1) eqn:Hfe1;
  destruct (flt_is_finite prec64 emax64 b2) eqn:Hfb2;
  destruct (flt_is_finite prec64 emax64 e2) eqn:Hfe2;
    simpl; try (apply FvalSpec.top_wf; [exact prec64_gt_1 | exact prec64_lt_emax64]).
  apply flt_add_DN_UP_le; assumption.
Qed.

Lemma fval_add_real_sound : forall v1 v2 r1 r2,
  FvalSpec.wf v1 -> FvalSpec.wf v2 ->
  gamma_fval_real v1 r1 ->
  gamma_fval_real v2 r2 ->
  gamma_fval_real (fval_add_real v1 v2) (r1 + r2)%R.
Proof.
  intros [| b1 e1 []] [| b2 e2 []] r1 r2 Hwf1 Hwf2 Hr1 Hr2; unfold fval_add_real;
    try apply gamma_fval_real_top.
  destruct (flt_is_finite prec64 emax64 b1) eqn:Hfb1;
  destruct (flt_is_finite prec64 emax64 e1) eqn:Hfe1;
  destruct (flt_is_finite prec64 emax64 b2) eqn:Hfb2;
  destruct (flt_is_finite prec64 emax64 e2) eqn:Hfe2;
    cbn [andb]; try apply gamma_fval_real_top.
  destruct Hr1 as [Hb1 He1], Hr2 as [Hb2 He2].
  assert (Hrb1 : (B2R b1 <= r1)%R) by (destruct b1; simpl in *; try discriminate; exact Hb1).
  assert (Hre1 : (r1 <= B2R e1)%R) by (destruct e1; simpl in *; try discriminate; exact He1).
  assert (Hrb2 : (B2R b2 <= r2)%R) by (destruct b2; simpl in *; try discriminate; exact Hb2).
  assert (Hre2 : (r2 <= B2R e2)%R) by (destruct e2; simpl in *; try discriminate; exact He2).
  split.
  - eapply flt_le_R_trans; [apply flt_add_DN_le_R; assumption | lra].
  - eapply R_le_flt_trans; [| apply R_le_flt_add_UP; assumption]. lra.
Qed.

Lemma fval_add_real_top_l : forall v1 v2,
  fval_is_top v1 = true ->
  fval_is_top (fval_add_real v1 v2) = true.
Proof.
  intros [| b1 e1 []] v2 H; simpl in *; try discriminate.
  reflexivity.
Qed.

Lemma fval_add_real_top_r : forall v1 v2,
  fval_is_top v2 = true ->
  fval_is_top (fval_add_real v1 v2) = true.
Proof.
  intros [| b1 e1 []] [| b2 e2 []] H; simpl in *; try discriminate; reflexivity.
Qed.

Lemma fval_add_real_nonfinite_l : forall v1 v2 fx,
  FvalSpec.wf v1 ->
  FvalSpec.gamma v1 fx ->
  flt_is_finite prec64 emax64 fx = false ->
  fval_is_top (fval_add_real v1 v2) = true.
Proof.
  intros [| b1 e1 []] [| b2 e2 []] fx Hwf1 Hx Hnf; simpl in *; try reflexivity.
  destruct (flt_is_finite prec64 emax64 b1) eqn:Hfb1;
  destruct (flt_is_finite prec64 emax64 e1) eqn:Hfe1;
  destruct (flt_is_finite prec64 emax64 b2) eqn:Hfb2;
  destruct (flt_is_finite prec64 emax64 e2) eqn:Hfe2; simpl; try reflexivity.
  exfalso.
  unfold FvalSpec.gamma in Hx.
  destruct (flt_is_nan prec64 emax64 fx) eqn:Hnx; [discriminate |].
  destruct Hx as [H1 H2].
  assert (Hfin_fx : flt_is_finite prec64 emax64 fx = true).
  { apply flt_is_finite_spec. split; [exact Hnx |].
    destruct (flt_is_inf prec64 emax64 fx) eqn:Hinf; [| reflexivity].
    apply flt_is_inf_iff in Hinf. destruct Hinf as [-> | ->].
    - assert (Heq : b1 = flt_neg_inf prec64 emax64).
      { apply flt_le_antisym; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 |
          apply flt_neg_inf_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | destruct H1; assumption]]. }
      subst b1. discriminate.
    - assert (Heq : e1 = flt_pos_inf prec64 emax64).
      { apply flt_le_antisym; [exact prec64_gt_1 | exact prec64_lt_emax64 |
          apply flt_le_pos_inf; [exact prec64_gt_1 | exact prec64_lt_emax64 | destruct H2 as [_ [? _]]; assumption] | exact H2]. }
      subst e1. discriminate. }
  congruence.
Qed.

Lemma fval_add_real_nonfinite_r : forall v1 v2 fy,
  FvalSpec.wf v2 ->
  FvalSpec.gamma v2 fy ->
  flt_is_finite prec64 emax64 fy = false ->
  fval_is_top (fval_add_real v1 v2) = true.
Proof.
  intros [| b1 e1 []] [| b2 e2 []] fy Hwf2 Hy Hnf; simpl in *; try reflexivity.
  destruct (flt_is_finite prec64 emax64 b1) eqn:Hfb1;
  destruct (flt_is_finite prec64 emax64 e1) eqn:Hfe1;
  destruct (flt_is_finite prec64 emax64 b2) eqn:Hfb2;
  destruct (flt_is_finite prec64 emax64 e2) eqn:Hfe2; simpl; try reflexivity.
  exfalso.
  unfold FvalSpec.gamma in Hy.
  destruct (flt_is_nan prec64 emax64 fy) eqn:Hny; [discriminate |].
  destruct Hy as [H1 H2].
  assert (Hfin_fy : flt_is_finite prec64 emax64 fy = true).
  { apply flt_is_finite_spec. split; [exact Hny |].
    destruct (flt_is_inf prec64 emax64 fy) eqn:Hinf; [| reflexivity].
    apply flt_is_inf_iff in Hinf. destruct Hinf as [-> | ->].
    - assert (Heq : b2 = flt_neg_inf prec64 emax64).
      { apply flt_le_antisym; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 |
          apply flt_neg_inf_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | destruct H1; assumption]]. }
      subst b2. discriminate.
    - assert (Heq : e2 = flt_pos_inf prec64 emax64).
      { apply flt_le_antisym; [exact prec64_gt_1 | exact prec64_lt_emax64 |
          apply flt_le_pos_inf; [exact prec64_gt_1 | exact prec64_lt_emax64 | destruct H2 as [_ [? _]]; assumption] | exact H2]. }
      subst e2. discriminate. }
  congruence.
Qed.

Lemma fval_sub_real_wf : forall v1 v2,
  FvalSpec.wf v1 -> FvalSpec.wf v2 ->
  FvalSpec.wf (fval_sub_real v1 v2).
Proof.
  intros v1 v2 H1 H2. unfold fval_sub_real.
  apply fval_add_real_wf; [exact H1 | apply FvalArith.neg_wf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H2]].
Qed.

Lemma fval_sub_real_sound : forall v1 v2 r1 r2,
  FvalSpec.wf v1 -> FvalSpec.wf v2 ->
  gamma_fval_real v1 r1 ->
  gamma_fval_real v2 r2 ->
  gamma_fval_real (fval_sub_real v1 v2) (r1 - r2)%R.
Proof.
  intros v1 v2 r1 r2 H1 H2 Hr1 Hr2. unfold fval_sub_real.
  replace (r1 - r2)%R with (r1 + - r2)%R by lra.
  apply fval_add_real_sound;
    [exact H1 | apply FvalArith.neg_wf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H2]
    | exact Hr1 | apply gamma_fval_real_neg; exact Hr2].
Qed.

Lemma fval_sub_real_top_l : forall v1 v2,
  fval_is_top v1 = true ->
  fval_is_top (fval_sub_real v1 v2) = true.
Proof.
  intros v1 v2 H. apply fval_add_real_top_l. exact H.
Qed.

Lemma fval_sub_real_top_r : forall v1 v2,
  fval_is_top v2 = true ->
  fval_is_top (fval_sub_real v1 v2) = true.
Proof.
  intros v1 v2 H. apply fval_add_real_top_r. apply fval_is_top_neg. exact H.
Qed.

Lemma fval_narrow_real_wf : forall v1 v2 v,
  FvalSpec.wf v1 -> FvalSpec.wf v2 ->
  fval_narrow_real v1 v2 = OVal v ->
  FvalSpec.wf v.
Proof.
  intros [| lo1 hi1 n1] [| lo2 hi2 n2] v Hwf1 Hwf2 Heq; unfold fval_narrow_real in Heq.
  - inversion Heq; exact I.
  - destruct n2; [inversion Heq; exact I | discriminate].
  - destruct n1; [inversion Heq; exact I | discriminate].
  - pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    set (lo := flt_max prec64 emax64 lo1 lo2) in *.
    set (hi := flt_min prec64 emax64 hi1 hi2) in *.
    destruct (flt_leb prec64 emax64 lo hi) eqn:Hle.
    + inversion Heq; subst. apply flt_leb_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | | | exact Hle].
      * apply flt_max_is_nan; assumption.
      * apply flt_min_is_nan; assumption.
    + destruct (flt_eqb prec64 emax64 lo (flt_pos_zero prec64 emax64) &&
                flt_eqb prec64 emax64 hi (flt_neg_zero prec64 emax64)).
      * inversion Heq; subst.
        apply flt_lt_le_weak; [exact prec64_gt_1 | exact prec64_lt_emax64 |
          apply flt_neg_zero_lt_pos_zero; [exact prec64_gt_1 | exact prec64_lt_emax64]].
      * destruct (n1 && n2); [inversion Heq; exact I | discriminate].
Qed.

Lemma fval_narrow_real_sound_flt : forall v1 v2 x,
  FvalSpec.wf v1 -> FvalSpec.wf v2 ->
  FvalSpec.gamma v1 x -> FvalSpec.gamma v2 x ->
  exists v, fval_narrow_real v1 v2 = OVal v /\ FvalSpec.gamma v x.
Proof.
  intros v1 v2 x Hwf1 Hwf2 H1 H2.
  pose proof (FvalLattice.narrow_sound prec64 emax64 v1 v2 prec64_gt_1 prec64_lt_emax64 Hwf1 Hwf2 x H1 H2)
    as [v [Hnar Hgv]].
  destruct v1 as [| lo1 hi1 n1]; destruct v2 as [| lo2 hi2 n2];
    unfold FvalLattice.narrow in Hnar; unfold fval_narrow_real.
  - inversion Hnar; subst. exists FNaN; split; [reflexivity | exact Hgv].
  - destruct n2; [inversion Hnar; subst; exists FNaN; split; [reflexivity | exact Hgv] | discriminate].
  - destruct n1; [inversion Hnar; subst; exists FNaN; split; [reflexivity | exact Hgv] | discriminate].
  - set (lo := flt_max prec64 emax64 lo1 lo2) in *.
    set (hi := flt_min prec64 emax64 hi1 hi2) in *.
    destruct (flt_leb prec64 emax64 lo hi) eqn:Hle.
    + inversion Hnar; subst. eexists; split; [reflexivity | exact Hgv].
    + destruct (flt_eqb prec64 emax64 lo (flt_pos_zero prec64 emax64) &&
                flt_eqb prec64 emax64 hi (flt_neg_zero prec64 emax64)).
      * destruct (n1 && n2) eqn:Hn; [| discriminate].
        inversion Hnar; subst.
        eexists; split; [reflexivity |].
        unfold FvalSpec.gamma in *. rewrite Hgv. reflexivity.
      * destruct (n1 && n2); [inversion Hnar; subst; eexists; split; [reflexivity | exact Hgv] | discriminate].
Qed.

Lemma fval_narrow_real_sound_R : forall v1 v2 r,
  FvalSpec.wf v1 -> FvalSpec.wf v2 ->
  gamma_fval_real v1 r -> gamma_fval_real v2 r ->
  exists v, fval_narrow_real v1 v2 = OVal v /\ gamma_fval_real v r.
Proof.
  intros [| lo1 hi1 n1] [| lo2 hi2 n2] r Hwf1 Hwf2 Hr1 Hr2;
    unfold gamma_fval_real in *; try contradiction.
  pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
  destruct Hr1 as [H1l H1h], Hr2 as [H2l H2h].
  unfold fval_narrow_real.
  set (lo := flt_max prec64 emax64 lo1 lo2).
  set (hi := flt_min prec64 emax64 hi1 hi2).
  assert (Hlo_nn : flt_is_nan prec64 emax64 lo = false) by (apply flt_max_is_nan; assumption).
  assert (Hhi_nn : flt_is_nan prec64 emax64 hi = false) by (apply flt_min_is_nan; assumption).
  assert (Hlor : flt_le_R lo r).
  { subst lo. unfold flt_max. destruct (flt_leb prec64 emax64 lo1 lo2); assumption. }
  assert (Hhir : R_le_flt r hi).
  { subst hi. unfold flt_min. destruct (flt_leb prec64 emax64 hi1 hi2); assumption. }
  destruct (flt_leb prec64 emax64 lo hi) eqn:Hle.
  - eexists; split; [reflexivity | split; assumption].
  - assert (Hcases : lo = flt_pos_zero prec64 emax64 /\ hi = flt_neg_zero prec64 emax64 /\ r = 0%R).
    { destruct lo as [slo | [] | | slo mlo elo Hlo]; destruct hi as [shi | [] | | shi mhi ehi Hhi];
        cbn [flt_le_R R_le_flt] in *; try contradiction; try discriminate;
        try (destruct slo; discriminate); try (destruct shi; discriminate).
      - destruct slo, shi; try discriminate.
        cbn [B2R] in Hlor, Hhir. repeat split; lra.
      - exfalso.
        assert (Hlt : (0 < B2R (B754_finite shi mhi ehi Hhi))%R).
        { destruct (Rle_lt_or_eq_dec _ _ (ltac:(cbn [B2R] in Hlor; lra) : (0 <= B2R (B754_finite shi mhi ehi Hhi))%R)) as [Hlt | Heq]; [exact Hlt |].
          exfalso. apply (B2R_finite_neq_0 shi mhi ehi Hhi). symmetry. exact Heq. }
        assert (Hle' : flt_le (B754_zero slo) (B754_finite shi mhi ehi Hhi)).
        { apply B2R_le_flt_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity | cbn [B2R] in *; lra |].
          intros _ _. apply B2R_sign_pos; [reflexivity | exact Hlt]. }
        apply flt_leb_le in Hle'; [congruence | exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity].
      - exfalso.
        assert (Hle' : flt_le (B754_finite slo mlo elo Hlo) (B754_zero shi)).
        { apply B2R_le_flt_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity | lra |].
          intros Hz _. exfalso. exact (B2R_finite_neq_0 slo mlo elo Hlo Hz). }
        apply flt_leb_le in Hle'; [congruence | exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity].
      - exfalso.
        assert (Hle' : flt_le (B754_finite slo mlo elo Hlo) (B754_finite shi mhi ehi Hhi)).
        { apply B2R_le_flt_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity | lra |].
          intros Hz _. exfalso. exact (B2R_finite_neq_0 slo mlo elo Hlo Hz). }
        apply flt_leb_le in Hle'; [congruence | exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | reflexivity]. }
    destruct Hcases as [-> [-> ->]].
    simpl. eexists; split; [reflexivity | split; simpl; lra].
Qed.

Lemma fval_narrow_real_top : forall v1 v2,
  FvalSpec.wf v1 -> FvalSpec.wf v2 ->
  fval_is_top v1 = true -> fval_is_top v2 = true ->
  exists v, fval_narrow_real v1 v2 = OVal v /\ fval_is_top v = true.
Proof.
  intros v1 v2 Hwf1 Hwf2 Ht1 Ht2.
  apply fval_is_top_iff in Ht1; [| exact Hwf1].
  apply fval_is_top_iff in Ht2; [| exact Hwf2].
  subst v1 v2.
  exists (FvalSpec.top prec64 emax64). split; reflexivity.
Qed.

(** ========================================================================= *)
(** Kind preservation and Well-Formedness theorems for [oct_val]              *)
(** ========================================================================= *)

Lemma ov_join_kind : forall v1 v2, ov_kind (ov_join v1 v2) = ov_kind v1.
Proof. intros [] []; reflexivity. Qed.

Lemma ov_narrow_kind : forall v1 v2 v,
  ov_narrow v1 v2 = OVal v -> ov_kind v = ov_kind v1 /\ ov_kind v1 = ov_kind v2.
Proof.
  intros [] [] v H; simpl in H; try discriminate.
  - destruct (IvalLattice.narrow _ _); [discriminate | inversion H; auto].
  - destruct (fval_narrow_real _ _); [discriminate | inversion H; auto].
Qed.

Lemma ov_widen_kind : forall hints v1 v2, ov_kind (ov_widen hints v1 v2) = ov_kind v1.
Proof. intros hints [] []; reflexivity. Qed.

Lemma ov_neg_kind : forall v, ov_kind (ov_neg v) = ov_kind v.
Proof. intros []; reflexivity. Qed.

Lemma ov_add_kind : forall v1 v2, ov_kind (ov_add v1 v2) = ov_kind v1.
Proof. intros [] []; reflexivity. Qed.

Lemma ov_sub_kind : forall v1 v2, ov_kind (ov_sub v1 v2) = ov_kind v1.
Proof. intros [] []; reflexivity. Qed.

Lemma ov_apply_kind : forall op v1 v2, ov_kind (ov_apply op v1 v2) = ov_kind v1.
Proof. intros [] [] []; reflexivity. Qed.

Theorem ov_join_wf : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 -> wf_oct_val (ov_join v1 v2).
Proof.
  intros [] [] H1 H2; simpl in *.
  - apply IvalLattice.join_wf; assumption.
  - apply IvalSpec.top_wf.
  - apply FvalSpec.top_wf; [exact prec64_gt_1 | exact prec64_lt_emax64].
  - apply FvalLattice.join_wf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 | exact H2].
Qed.

Theorem ov_narrow_wf : forall v1 v2 v,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_narrow v1 v2 = OVal v -> wf_oct_val v.
Proof.
  intros [] [] v H1 H2 Heq; simpl in *; try discriminate.
  - destruct (IvalLattice.narrow _ _) eqn:Hn; [discriminate |].
    inversion Heq; subst. eapply IvalLattice.narrow_wf; [exact H1 | exact H2 | exact Hn].
  - destruct (fval_narrow_real _ _) eqn:Hn; [discriminate |].
    inversion Heq; subst. eapply fval_narrow_real_wf; [exact H1 | exact H2 | exact Hn].
Qed.

Theorem ov_widen_wf : forall hints v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 -> wf_oct_val (ov_widen hints v1 v2).
Proof.
  intros hints [] [] H1 H2; simpl in *.
  - apply IvalLattice.widen_wf; assumption.
  - apply IvalSpec.top_wf.
  - apply FvalSpec.top_wf; [exact prec64_gt_1 | exact prec64_lt_emax64].
  - apply FvalLattice.widen_wf; assumption.
Qed.

Theorem ov_neg_wf : forall v,
  wf_oct_val v -> wf_oct_val (ov_neg v).
Proof.
  intros [] H; simpl in *.
  - apply IvalArith.neg_wf; exact H.
  - apply FvalArith.neg_wf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H].
Qed.

Theorem ov_add_wf : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 -> wf_oct_val (ov_add v1 v2).
Proof.
  intros [] [] H1 H2; simpl in *.
  - apply IvalArith.add_wf; assumption.
  - apply IvalSpec.top_wf.
  - apply FvalSpec.top_wf; [exact prec64_gt_1 | exact prec64_lt_emax64].
  - apply fval_add_real_wf; assumption.
Qed.

Theorem ov_sub_wf : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 -> wf_oct_val (ov_sub v1 v2).
Proof.
  intros [] [] H1 H2; simpl in *.
  - apply IvalArith.sub_wf; assumption.
  - apply IvalSpec.top_wf.
  - apply FvalSpec.top_wf; [exact prec64_gt_1 | exact prec64_lt_emax64].
  - apply fval_sub_real_wf; assumption.
Qed.

Theorem ov_apply_wf : forall op v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 -> wf_oct_val (ov_apply op v1 v2).
Proof.
  intros [] v1 v2 H1 H2; [apply ov_add_wf | apply ov_sub_wf]; assumption.
Qed.

Theorem ov_singleton_int_wf : forall z, wf_oct_val (ov_singleton_int z).
Proof. intros z. apply IvalSpec.inject_singleton_wf. Qed.

Theorem ov_range_int_wf : forall mn mx,
  (match mn, mx with Some a, Some b => a <= b | _, _ => Logic.True end) ->
  wf_oct_val (ov_range_int mn mx).
Proof. intros mn mx H. apply IvalSpec.inject_range_wf. exact H. Qed.

Theorem ov_singleton_float_wf : forall f, wf_oct_val (ov_singleton_float f).
Proof. intros f. apply FvalSpec.singleton_wf; [exact prec64_gt_1 | exact prec64_lt_emax64]. Qed.

(** ========================================================================= *)
(** Discrete integer soundness theorems for [oct_val] (ZERO axioms)           *)
(** ========================================================================= *)

Theorem ov_top_sound_int : forall x,
  gamma_oct_val (ov_top VKInt) (CVInt x).
Proof. intros x. apply IvalSpec.top_sound. Qed.

Theorem ov_is_included_sound_int : forall t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  ov_is_included (OVInt t1) (OVInt t2) = true ->
  forall x, gamma_oct_val (OVInt t1) (CVInt x) -> gamma_oct_val (OVInt t2) (CVInt x).
Proof.
  intros t1 t2 H1 H2 Hinc x Hx.
  eapply IvalSpec.is_included_sound; [exact H1 | exact H2 | exact Hinc | exact Hx].
Qed.

Theorem ov_join_sound_int : forall t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  forall x,
    (gamma_oct_val (OVInt t1) (CVInt x) \/ gamma_oct_val (OVInt t2) (CVInt x)) ->
    gamma_oct_val (ov_join (OVInt t1) (OVInt t2)) (CVInt x).
Proof.
  intros t1 t2 H1 H2 x Hx. apply IvalLattice.join_sound; assumption.
Qed.

Theorem ov_narrow_sound_int : forall t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  forall x,
    gamma_oct_val (OVInt t1) (CVInt x) ->
    gamma_oct_val (OVInt t2) (CVInt x) ->
    exists v, ov_narrow (OVInt t1) (OVInt t2) = OVal v /\ gamma_oct_val v (CVInt x).
Proof.
  intros t1 t2 H1 H2 x Hx1 Hx2.
  pose proof (IvalLattice.narrow_sound t1 t2 H1 H2 x Hx1 Hx2) as [t [Hn Hg]].
  unfold ov_narrow. rewrite Hn. exists (OVInt t). split; [reflexivity | exact Hg].
Qed.

Theorem ov_widen_sound_int : forall hints t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  forall x,
    (gamma_oct_val (OVInt t1) (CVInt x) \/ gamma_oct_val (OVInt t2) (CVInt x)) ->
    gamma_oct_val (ov_widen hints (OVInt t1) (OVInt t2)) (CVInt x).
Proof.
  intros hints t1 t2 H1 H2 x Hx. apply IvalLattice.widen_sound; assumption.
Qed.

Theorem ov_neg_sound_int : forall t,
  IvalSpec.wf t ->
  forall x, gamma_oct_val (OVInt t) (CVInt x) ->
    gamma_oct_val (ov_neg (OVInt t)) (CVInt (- x)).
Proof.
  intros t H x Hx. apply IvalArith.neg_sound; assumption.
Qed.

Theorem ov_add_sound_int : forall t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  forall x y,
    gamma_oct_val (OVInt t1) (CVInt x) ->
    gamma_oct_val (OVInt t2) (CVInt y) ->
    gamma_oct_val (ov_add (OVInt t1) (OVInt t2)) (CVInt (x + y)).
Proof.
  intros t1 t2 H1 H2 x y Hx Hy. apply IvalArith.add_sound; assumption.
Qed.

Theorem ov_sub_sound_int : forall t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  forall x y,
    gamma_oct_val (OVInt t1) (CVInt x) ->
    gamma_oct_val (OVInt t2) (CVInt y) ->
    gamma_oct_val (ov_sub (OVInt t1) (OVInt t2)) (CVInt (x - y)).
Proof.
  intros t1 t2 H1 H2 x y Hx Hy. apply IvalArith.sub_sound; assumption.
Qed.

Theorem ov_apply_sound_int : forall op t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  forall x y,
    gamma_oct_val (OVInt t1) (CVInt x) ->
    gamma_oct_val (OVInt t2) (CVInt y) ->
    gamma_oct_val_rel (ov_apply op (OVInt t1) (OVInt t2)) op (CVInt x) (CVInt y).
Proof.
  intros [] t1 t2 H1 H2 x y Hx Hy; simpl.
  - apply IvalArith.add_sound; assumption.
  - apply IvalArith.sub_sound; assumption.
Qed.

Theorem ov_singleton_int_sound : forall z x,
  gamma_oct_val (ov_singleton_int z) (CVInt x) <-> x = z.
Proof. intros z x. apply IvalSpec.inject_singleton_sound. Qed.

Theorem ov_range_int_sound : forall mn mx x,
  gamma_oct_val (ov_range_int mn mx) (CVInt x) <->
  (IvalSpec.bound_le mn x /\ IvalSpec.bound_ge mx x).
Proof. intros mn mx x. apply IvalSpec.inject_range_sound. Qed.

(** ========================================================================= *)
(** General (Int + Float) soundness theorems for [oct_val]                    *)
(** ========================================================================= *)

Theorem ov_top_sound : forall c,
  gamma_oct_val (ov_top (cval_kind c)) c.
Proof.
  intros [x | f]; simpl.
  - apply IvalSpec.top_sound.
  - apply FvalSpec.top_sound; [exact prec64_gt_1 | exact prec64_lt_emax64].
Qed.

Theorem ov_top_sound_rel : forall op c1 c2,
  cval_kind c1 = cval_kind c2 ->
  gamma_oct_val_rel (ov_top (cval_kind c1)) op c1 c2.
Proof.
  intros op [x | fx] [y | fy] Hk; simpl in *; try discriminate.
  - apply IvalSpec.top_sound.
  - apply gamma_float_rel_top.
Qed.

Theorem ov_singleton_float_sound : forall f x,
  gamma_oct_val (ov_singleton_float f) (CVFloat x) <-> x = f.
Proof.
  intros f x. apply FvalSpec.singleton_sound; [exact prec64_gt_1 | exact prec64_lt_emax64].
Qed.

Theorem ov_is_included_sound : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_is_included v1 v2 = true ->
  forall c, gamma_oct_val v1 c -> gamma_oct_val v2 c.
Proof.
  intros [t1 | f1] [t2 | f2] H1 H2 Hinc [x | fx] Hc; simpl in *; try contradiction; try discriminate.
  - eapply IvalSpec.is_included_sound; [exact H1 | exact H2 | exact Hinc | exact Hc].
  - eapply FvalLattice.is_included_sound; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 | exact H2 | exact Hinc | exact Hc].
Qed.

Theorem ov_is_included_sound_rel : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_is_included v1 v2 = true ->
  forall op c1 c2, gamma_oct_val_rel v1 op c1 c2 -> gamma_oct_val_rel v2 op c1 c2.
Proof.
  intros [t1 | f1] [t2 | f2] H1 H2 Hinc op [x | fx] [y | fy] Hc; simpl in *; try contradiction; try discriminate.
  - eapply IvalSpec.is_included_sound; [exact H1 | exact H2 | exact Hinc | exact Hc].
  - unfold gamma_float_rel in *.
    destruct (flt_is_finite prec64 emax64 fx && flt_is_finite prec64 emax64 fy).
    + destruct f1 as [| lo1 hi1 n1]; destruct f2 as [| lo2 hi2 n2];
        unfold FvalLattice.is_included, gamma_fval_real in *; try contradiction; try discriminate.
      destruct H1 as [Hlo1 [Hhi1 _]]. destruct H2 as [Hlo2 [Hhi2 _]].
      rewrite !andb_true_iff, !flt_leb_le in Hinc by (try exact prec64_gt_1; try exact prec64_lt_emax64; assumption).
      destruct Hinc as [[Hlo Hhi] _]. destruct Hc as [Hcl Hch].
      split; [eapply flt_le_R_mono; eassumption | eapply R_le_flt_mono; eassumption].
    + apply fval_is_top_iff in Hc; [| exact H1]. subst f1.
      destruct f2 as [| lo2 hi2 n2]; unfold FvalSpec.top, FvalLattice.is_included in Hinc; [discriminate |].
      destruct H2 as [Hlo2 [Hhi2 _]].
      rewrite !andb_true_iff, !flt_leb_le in Hinc by (try exact prec64_gt_1; try exact prec64_lt_emax64; try assumption; reflexivity).
      destruct Hinc as [[Hlo Hhi] Hn]. simpl in Hn. subst n2.
      assert (lo2 = flt_neg_inf prec64 emax64).
      { apply flt_le_antisym; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hlo |
          apply flt_neg_inf_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hlo2]]. }
      assert (hi2 = flt_pos_inf prec64 emax64).
      { apply flt_le_antisym; [exact prec64_gt_1 | exact prec64_lt_emax64 |
          apply flt_le_pos_inf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hhi2] | exact Hhi]. }
      subst lo2 hi2. reflexivity.
Qed.

Theorem ov_join_sound : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_kind v1 = ov_kind v2 ->
  forall c, (gamma_oct_val v1 c \/ gamma_oct_val v2 c) ->
    gamma_oct_val (ov_join v1 v2) c.
Proof.
  intros [t1 | f1] [t2 | f2] H1 H2 Hk [x | fx] [Hc | Hc]; simpl in *; try contradiction; try discriminate.
  - apply IvalLattice.join_sound_l; assumption.
  - apply IvalLattice.join_sound_r; assumption.
  - apply FvalLattice.join_sound_l; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 | exact H2 | exact Hc].
  - apply FvalLattice.join_sound_r; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 | exact H2 | exact Hc].
Qed.

Theorem ov_join_sound_rel : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_kind v1 = ov_kind v2 ->
  forall op c1 c2,
    (gamma_oct_val_rel v1 op c1 c2 \/ gamma_oct_val_rel v2 op c1 c2) ->
    gamma_oct_val_rel (ov_join v1 v2) op c1 c2.
Proof.
  intros [t1 | f1] [t2 | f2] H1 H2 Hk op [x | fx] [y | fy] [Hc | Hc];
    simpl in *; try contradiction; try discriminate.
  - apply IvalLattice.join_sound_l; assumption.
  - apply IvalLattice.join_sound_r; assumption.
  - unfold gamma_float_rel in *.
    destruct (flt_is_finite prec64 emax64 fx && flt_is_finite prec64 emax64 fy).
    + destruct f1 as [| lo1 hi1 n1]; destruct f2 as [| lo2 hi2 n2];
        unfold FvalLattice.join, gamma_fval_real in *; try contradiction; try exact Hc.
      destruct H1 as [Hlo1 [Hhi1 _]]. destruct H2 as [Hlo2 [Hhi2 _]].
      destruct Hc as [Hcl Hch]. split.
      * eapply flt_le_R_mono; [apply flt_min_le_l; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hlo1 | exact Hlo2] | exact Hcl].
      * eapply R_le_flt_mono; [apply flt_max_ge_l; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hhi1 | exact Hhi2] | exact Hch].
    + apply fval_is_top_iff in Hc; [| exact H1]. subst f1.
      destruct f2 as [| lo2 hi2 n2]; [reflexivity |].
      pose proof H2 as [Hlo2 [Hhi2 _]].
      apply fval_is_top_iff; [apply FvalLattice.join_wf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 | exact H2] |].
      unfold FvalLattice.join, FvalSpec.top.
      assert (Hmin : flt_min prec64 emax64 (flt_neg_inf prec64 emax64) lo2 = flt_neg_inf prec64 emax64).
      { unfold flt_min. rewrite (proj2 (flt_leb_le prec64 emax64 (flt_neg_inf prec64 emax64) lo2 prec64_gt_1 prec64_lt_emax64 eq_refl Hlo2)
          (flt_neg_inf_le prec64 emax64 lo2 prec64_gt_1 prec64_lt_emax64 Hlo2)). reflexivity. }
      assert (Hmax : flt_max prec64 emax64 (flt_pos_inf prec64 emax64) hi2 = flt_pos_inf prec64 emax64).
      { unfold flt_max.
        destruct (flt_leb prec64 emax64 (flt_pos_inf prec64 emax64) hi2) eqn:E; [| reflexivity].
        apply flt_leb_le in E; [| exact prec64_gt_1 | exact prec64_lt_emax64 | reflexivity | exact Hhi2].
        apply flt_le_antisym; [exact prec64_gt_1 | exact prec64_lt_emax64 |
          apply flt_le_pos_inf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hhi2] | exact E]. }
      rewrite Hmin, Hmax. reflexivity.
  - unfold gamma_float_rel in *.
    destruct (flt_is_finite prec64 emax64 fx && flt_is_finite prec64 emax64 fy).
    + destruct f1 as [| lo1 hi1 n1]; destruct f2 as [| lo2 hi2 n2];
        unfold FvalLattice.join, gamma_fval_real in *; try contradiction; try exact Hc.
      destruct H1 as [Hlo1 [Hhi1 _]]. destruct H2 as [Hlo2 [Hhi2 _]].
      destruct Hc as [Hcl Hch]. split.
      * eapply flt_le_R_mono; [apply flt_min_le_r; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hlo1 | exact Hlo2] | exact Hcl].
      * eapply R_le_flt_mono; [apply flt_max_ge_r; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hhi1 | exact Hhi2] | exact Hch].
    + apply fval_is_top_iff in Hc; [| exact H2]. subst f2.
      destruct f1 as [| lo1 hi1 n1]; [reflexivity |].
      pose proof H1 as [Hlo1 [Hhi1 _]].
      apply fval_is_top_iff; [apply FvalLattice.join_wf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 | exact H2] |].
      unfold FvalLattice.join, FvalSpec.top.
      assert (Hmin : flt_min prec64 emax64 lo1 (flt_neg_inf prec64 emax64) = flt_neg_inf prec64 emax64).
      { unfold flt_min.
        destruct (flt_leb prec64 emax64 lo1 (flt_neg_inf prec64 emax64)) eqn:E; [| reflexivity].
        apply flt_leb_le in E; [| exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hlo1 | reflexivity].
        apply flt_le_antisym; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact E |
          apply flt_neg_inf_le; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hlo1]]. }
      assert (Hmax : flt_max prec64 emax64 hi1 (flt_pos_inf prec64 emax64) = flt_pos_inf prec64 emax64).
      { unfold flt_max. rewrite (proj2 (flt_leb_le prec64 emax64 hi1 (flt_pos_inf prec64 emax64) prec64_gt_1 prec64_lt_emax64 Hhi1 eq_refl)
          (flt_le_pos_inf prec64 emax64 hi1 prec64_gt_1 prec64_lt_emax64 Hhi1)). reflexivity. }
      rewrite Hmin, Hmax, orb_true_r. reflexivity.
Qed.

Theorem ov_narrow_sound : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  forall c, gamma_oct_val v1 c -> gamma_oct_val v2 c ->
    exists v, ov_narrow v1 v2 = OVal v /\ gamma_oct_val v c.
Proof.
  intros [t1 | f1] [t2 | f2] H1 H2 [x | fx] Hc1 Hc2; simpl in *; try contradiction.
  - pose proof (IvalLattice.narrow_sound t1 t2 H1 H2 x Hc1 Hc2) as [t [Hn Hg]].
    rewrite Hn. exists (OVInt t). split; [reflexivity | exact Hg].
  - pose proof (fval_narrow_real_sound_flt f1 f2 fx H1 H2 Hc1 Hc2) as [f [Hn Hg]].
    rewrite Hn. exists (OVFloat f). split; [reflexivity | exact Hg].
Qed.

Theorem ov_narrow_sound_rel : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  forall op c1 c2,
    gamma_oct_val_rel v1 op c1 c2 ->
    gamma_oct_val_rel v2 op c1 c2 ->
    exists v, ov_narrow v1 v2 = OVal v /\ gamma_oct_val_rel v op c1 c2.
Proof.
  intros [t1 | f1] [t2 | f2] H1 H2 op [x | fx] [y | fy] Hc1 Hc2; simpl in *; try contradiction.
  - pose proof (IvalLattice.narrow_sound t1 t2 H1 H2 _ Hc1 Hc2) as [t [Hn Hg]].
    rewrite Hn. exists (OVInt t). split; [reflexivity | exact Hg].
  - unfold gamma_float_rel in *.
    destruct (flt_is_finite prec64 emax64 fx && flt_is_finite prec64 emax64 fy) eqn:Hfin.
    + pose proof (fval_narrow_real_sound_R f1 f2 _ H1 H2 Hc1 Hc2) as [f [Hn Hg]].
      rewrite Hn. exists (OVFloat f). split; [reflexivity |].
      simpl. unfold gamma_float_rel. rewrite Hfin. exact Hg.
    + pose proof (fval_narrow_real_top f1 f2 H1 H2 Hc1 Hc2) as [f [Hn Ht]].
      rewrite Hn. exists (OVFloat f). split; [reflexivity |].
      simpl. unfold gamma_float_rel. rewrite Hfin. exact Ht.
Qed.

Theorem ov_widen_sound : forall hints v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_kind v1 = ov_kind v2 ->
  forall c, (gamma_oct_val v1 c \/ gamma_oct_val v2 c) ->
    gamma_oct_val (ov_widen hints v1 v2) c.
Proof.
  intros hints [t1 | f1] [t2 | f2] H1 H2 Hk [x | fx] Hc; simpl in *; try discriminate;
    try (destruct Hc; contradiction).
  - apply IvalLattice.widen_sound; assumption.
  - apply FvalLattice.widen_sound; assumption.
Qed.

Theorem ov_widen_sound_rel : forall hints v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_kind v1 = ov_kind v2 ->
  forall op c1 c2,
    (gamma_oct_val_rel v1 op c1 c2 \/ gamma_oct_val_rel v2 op c1 c2) ->
    gamma_oct_val_rel (ov_widen hints v1 v2) op c1 c2.
Proof.
  intros hints [t1 | f1] [t2 | f2] H1 H2 Hk op [x | fx] [y | fy] Hc; simpl in *; try discriminate;
    try (destruct Hc; contradiction).
  - apply IvalLattice.widen_sound; assumption.
  - assert (Hinc : FvalLattice.is_included prec64 emax64 (FvalLattice.join prec64 emax64 f1 f2)
                     (FvalLattice.widen prec64 emax64 prec64_gt_1 prec64_lt_emax64 [] f1 f2) = true).
    { apply FvalLattice.is_included_complete;
        [exact prec64_gt_1 | exact prec64_lt_emax64
        | apply FvalLattice.join_wf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H1 | exact H2]
        | apply FvalLattice.widen_wf; assumption |].
      intros z Hz.
      destruct f1 as [| lo1 hi1 n1]; destruct f2 as [| lo2 hi2 n2];
        unfold FvalLattice.join, FvalLattice.widen in *; try exact Hz.
      pose proof H1 as [Hlo1 [Hhi1 _]]. pose proof H2 as [Hlo2 [Hhi2 _]].
      unfold FvalSpec.gamma in *.
      destruct (flt_is_nan prec64 emax64 z); [exact Hz |].
      destruct Hz as [Hz1 Hz2].
      set (lo_base := flt_min prec64 emax64 lo1 lo2) in *.
      set (hi_base := flt_max prec64 emax64 hi1 hi2) in *.
      assert (Hlo_nn : flt_is_nan prec64 emax64 lo_base = false) by (apply flt_min_is_nan; assumption).
      assert (Hhi_nn : flt_is_nan prec64 emax64 hi_base = false) by (apply flt_max_is_nan; assumption).
      split.
      - destruct (flt_eqb prec64 emax64 lo1 lo_base); [exact Hz1 |].
        eapply flt_le_trans; [exact prec64_gt_1 | exact prec64_lt_emax64 |
          apply FvalLattice.widen_down_bound_le; exact Hlo_nn | exact Hz1].
      - destruct (flt_eqb prec64 emax64 hi1 hi_base); [exact Hz2 |].
        eapply flt_le_trans; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact Hz2 |
          apply FvalLattice.widen_up_bound_ge; exact Hhi_nn]. }
    pose proof (ov_join_sound_rel (OVFloat f1) (OVFloat f2) H1 H2 eq_refl op (CVFloat fx) (CVFloat fy) Hc) as Hj.
    exact (ov_is_included_sound_rel
             (OVFloat (FvalLattice.join prec64 emax64 f1 f2))
             (OVFloat (FvalLattice.widen prec64 emax64 prec64_gt_1 prec64_lt_emax64 [] f1 f2))
             (FvalLattice.join_wf prec64 emax64 f1 f2 prec64_gt_1 prec64_lt_emax64 H1 H2)
             (FvalLattice.widen_wf prec64 emax64 prec64_gt_1 prec64_lt_emax64 [] f1 f2 H1 H2)
             Hinc op (CVFloat fx) (CVFloat fy) Hj).
Qed.

Theorem ov_neg_sound_rel : forall v,
  wf_oct_val v ->
  forall c1 c2,
    gamma_oct_val_rel v OpSub c2 c1 ->
    gamma_oct_val_rel (ov_neg v) OpSub c1 c2.
Proof.
  intros [t | f] Hwf [x | fx] [y | fy] Hc; simpl in *; try contradiction.
  - replace (x - y) with (- (y - x)) by lia.
    apply IvalArith.neg_sound; assumption.
  - unfold gamma_float_rel in *.
    rewrite andb_comm in Hc.
    destruct (flt_is_finite prec64 emax64 fx && flt_is_finite prec64 emax64 fy).
    + replace (B2R fx - B2R fy)%R with (- (B2R fy - B2R fx))%R by lra.
      apply gamma_fval_real_neg. exact Hc.
    + apply fval_is_top_neg. exact Hc.
Qed.

Theorem ov_apply_sound : forall op v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_kind v1 = ov_kind v2 ->
  forall c1 c2,
    gamma_oct_val v1 c1 ->
    gamma_oct_val v2 c2 ->
    gamma_oct_val_rel (ov_apply op v1 v2) op c1 c2.
Proof.
  intros [] [t1 | f1] [t2 | f2] H1 H2 Hk [x | fx] [y | fy] Hc1 Hc2;
    simpl in *; try contradiction; try discriminate.
  - apply IvalArith.add_sound; assumption.
  - unfold gamma_float_rel.
    destruct (flt_is_finite prec64 emax64 fx) eqn:Hfx;
    destruct (flt_is_finite prec64 emax64 fy) eqn:Hfy; simpl.
    + apply fval_add_real_sound; [exact H1 | exact H2 | apply gamma_fval_implies_real; assumption | apply gamma_fval_implies_real; assumption].
    + eapply fval_add_real_nonfinite_r; eassumption.
    + eapply fval_add_real_nonfinite_l; eassumption.
    + eapply fval_add_real_nonfinite_l; eassumption.
  - apply IvalArith.sub_sound; assumption.
  - unfold gamma_float_rel.
    destruct (flt_is_finite prec64 emax64 fx) eqn:Hfx;
    destruct (flt_is_finite prec64 emax64 fy) eqn:Hfy; simpl.
    + apply fval_sub_real_sound; [exact H1 | exact H2 | apply gamma_fval_implies_real; assumption | apply gamma_fval_implies_real; assumption].
    + unfold fval_sub_real. eapply fval_add_real_nonfinite_r;
        [apply FvalArith.neg_wf; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H2]
        | apply FvalArith.neg_sound; [exact prec64_gt_1 | exact prec64_lt_emax64 | exact H2 | exact Hc2]
        | destruct fy; simpl in *; try discriminate; reflexivity].
    + eapply fval_add_real_nonfinite_l; eassumption.
    + eapply fval_add_real_nonfinite_l; eassumption.
Qed.

(** ========================================================================= *)
(** Diamond WF theorems                                                       *)
(** ========================================================================= *)

Theorem diamond_top_wf : forall k, wf_diamond (diamond_top k).
Proof.
  intros k. unfold wf_diamond, diamond_top; simpl.
  split; [reflexivity | split; apply ov_top_wf].
Qed.

Theorem diamond_top_kind : forall k, diamond_kind (diamond_top k) = k.
Proof. intros []; reflexivity. Qed.

Theorem diamond_make_wf : forall op v,
  wf_oct_val v -> wf_diamond (diamond_make op v).
Proof.
  intros [] v Hwf; unfold wf_diamond, diamond_make; simpl;
    rewrite ov_top_kind; repeat split; try assumption; try reflexivity; apply ov_top_wf.
Qed.

Theorem diamond_swap_wf : forall sw d,
  wf_diamond d -> wf_diamond (diamond_swap sw d).
Proof.
  intros [] [a s] [Hk [Ha Hs]]; unfold wf_diamond, diamond_swap in *; simpl in *.
  - rewrite ov_neg_kind. repeat split; [exact Hk | exact Ha | apply ov_neg_wf; exact Hs].
  - repeat split; assumption.
Qed.

Theorem diamond_neg_wf : forall d,
  wf_diamond d -> wf_diamond (diamond_neg d).
Proof.
  intros [a s] [Hk [Ha Hs]]; unfold wf_diamond, diamond_neg in *; simpl in *.
  rewrite !ov_neg_kind. repeat split; [exact Hk | apply ov_neg_wf; exact Ha | apply ov_neg_wf; exact Hs].
Qed.

Theorem diamond_join_wf : forall d1 d2,
  wf_diamond d1 -> wf_diamond d2 -> wf_diamond (diamond_join d1 d2).
Proof.
  intros [a1 s1] [a2 s2] [Hk1 [Ha1 Hs1]] [Hk2 [Ha2 Hs2]].
  unfold wf_diamond, diamond_join in *; simpl in *.
  rewrite !ov_join_kind.
  repeat split; [exact Hk1 | apply ov_join_wf; assumption | apply ov_join_wf; assumption].
Qed.

Theorem diamond_narrow_wf : forall d1 d2 d,
  wf_diamond d1 -> wf_diamond d2 ->
  diamond_narrow d1 d2 = OVal d -> wf_diamond d.
Proof.
  intros [a1 s1] [a2 s2] d [Hk1 [Ha1 Hs1]] [Hk2 [Ha2 Hs2]] Heq.
  unfold diamond_narrow in Heq; simpl in Heq.
  destruct (ov_narrow a1 a2) as [| a] eqn:Ha; [discriminate |].
  destruct (ov_narrow s1 s2) as [| s] eqn:Hs; [discriminate |].
  inversion Heq; subst.
  pose proof (ov_narrow_kind a1 a2 a Ha) as [Hka _].
  pose proof (ov_narrow_kind s1 s2 s Hs) as [Hks _].
  unfold wf_diamond; simpl in *.
  split; [congruence | split].
  - eapply ov_narrow_wf; [exact Ha1 | exact Ha2 | exact Ha].
  - eapply ov_narrow_wf; [exact Hs1 | exact Hs2 | exact Hs].
Qed.

Theorem diamond_widen_wf : forall hints d1 d2,
  wf_diamond d1 -> wf_diamond d2 -> wf_diamond (diamond_widen hints d1 d2).
Proof.
  intros hints [a1 s1] [a2 s2] [Hk1 [Ha1 Hs1]] [Hk2 [Ha2 Hs2]].
  unfold wf_diamond, diamond_widen in *; simpl in *.
  rewrite !ov_widen_kind.
  repeat split; [exact Hk1 | apply ov_widen_wf; assumption | apply ov_widen_wf; assumption].
Qed.

Theorem diamond_from_intervals_wf : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 -> wf_diamond (diamond_from_intervals v1 v2).
Proof.
  intros v1 v2 H1 H2. unfold wf_diamond, diamond_from_intervals; simpl.
  rewrite ov_add_kind, ov_sub_kind.
  split; [reflexivity | split; [apply ov_add_wf | apply ov_sub_wf]; assumption].
Qed.

Theorem diamond_transitive_wf : forall d_xy d_yz d,
  wf_diamond d_xy -> wf_diamond d_yz ->
  diamond_transitive d_xy d_yz = OVal d ->
  wf_diamond d.
Proof.
  intros [a1 s1] [a2 s2] d [Hk1 [Ha1 Hs1]] [Hk2 [Ha2 Hs2]] Heq.
  unfold diamond_transitive in Heq; simpl in Heq.
  destruct (ov_narrow (ov_sub a1 s2) (ov_add s1 a2)) as [| a] eqn:Ha; [discriminate |].
  destruct (ov_narrow (ov_sub a1 a2) (ov_add s1 s2)) as [| s] eqn:Hs; [discriminate |].
  inversion Heq; subst.
  pose proof (ov_narrow_kind _ _ _ Ha) as [Hka _].
  pose proof (ov_narrow_kind _ _ _ Hs) as [Hks _].
  rewrite ov_sub_kind in Hka, Hks.
  unfold wf_diamond; simpl in *. split; [congruence | split].
  - exact (ov_narrow_wf _ _ _ (ov_sub_wf _ _ Ha1 Hs2) (ov_add_wf _ _ Hs1 Ha2) Ha).
  - exact (ov_narrow_wf _ _ _ (ov_sub_wf _ _ Ha1 Ha2) (ov_add_wf _ _ Hs1 Hs2) Hs).
Qed.

(** Purely discrete integer diamond concretization (zero [Reals] dependency). *)
Definition gamma_diamond_int (d : diamond) (x y : Z) : Prop :=
  match d.(d_add), d.(d_sub) with
  | OVInt a, OVInt s => IvalSpec.gamma a (x + y) /\ IvalSpec.gamma s (x - y)
  | _, _ => Logic.False
  end.

Lemma gamma_diamond_int_iff : forall d x y,
  gamma_diamond d (CVInt x) (CVInt y) <-> gamma_diamond_int d x y.
Proof.
  intros [[a | ?] [s | ?]] x y; unfold gamma_diamond, gamma_diamond_int; simpl; tauto.
Qed.

Theorem diamond_top_sound_discrete : forall x y,
  gamma_diamond_int (diamond_top VKInt) x y.
Proof. intros x y. split; apply IvalSpec.top_sound. Qed.

Theorem diamond_swap_sound_discrete : forall (sw : bool) a s x y,
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_diamond_int (mk_diamond (OVInt a) (OVInt s))
    (if sw then y else x) (if sw then x else y) ->
  gamma_diamond_int (diamond_swap sw (mk_diamond (OVInt a) (OVInt s))) x y.
Proof.
  intros [] a s x y Ha Hs [Hadd Hsub]; unfold diamond_swap, gamma_diamond_int in *; simpl in *.
  - split; [replace (x + y) with (y + x) by lia; exact Hadd
           | replace (x - y) with (- (y - x)) by lia; apply IvalArith.neg_sound; assumption].
  - split; assumption.
Qed.

Theorem diamond_is_included_sound_discrete : forall a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  diamond_is_included (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2)) = true ->
  forall x y,
    gamma_diamond_int (mk_diamond (OVInt a1) (OVInt s1)) x y ->
    gamma_diamond_int (mk_diamond (OVInt a2) (OVInt s2)) x y.
Proof.
  intros a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 Hinc x y [Hadd Hsub].
  unfold diamond_is_included in Hinc; simpl in Hinc.
  rewrite andb_true_iff in Hinc. destruct Hinc as [Hi1 Hi2].
  split; [eapply IvalSpec.is_included_sound; [exact Ha1 | exact Ha2 | exact Hi1 | exact Hadd]
         | eapply IvalSpec.is_included_sound; [exact Hs1 | exact Hs2 | exact Hi2 | exact Hsub]].
Qed.

Theorem diamond_join_sound_discrete : forall a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  forall x y,
    (gamma_diamond_int (mk_diamond (OVInt a1) (OVInt s1)) x y \/
     gamma_diamond_int (mk_diamond (OVInt a2) (OVInt s2)) x y) ->
    gamma_diamond_int (diamond_join (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2))) x y.
Proof.
  intros a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 x y [[H1 H2] | [H1 H2]];
    split; [apply IvalLattice.join_sound_l | apply IvalLattice.join_sound_l
           | apply IvalLattice.join_sound_r | apply IvalLattice.join_sound_r]; assumption.
Qed.

Theorem diamond_narrow_sound_discrete : forall a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  forall x y,
    gamma_diamond_int (mk_diamond (OVInt a1) (OVInt s1)) x y ->
    gamma_diamond_int (mk_diamond (OVInt a2) (OVInt s2)) x y ->
    exists d,
      diamond_narrow (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2)) = OVal d /\
      gamma_diamond_int d x y.
Proof.
  intros a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 x y [H1a H1s] [H2a H2s].
  pose proof (IvalLattice.narrow_sound a1 a2 Ha1 Ha2 (x + y) H1a H2a) as [a [Hna Hga]].
  pose proof (IvalLattice.narrow_sound s1 s2 Hs1 Hs2 (x - y) H1s H2s) as [s [Hns Hgs]].
  unfold diamond_narrow; simpl. rewrite Hna, Hns.
  exists (mk_diamond (OVInt a) (OVInt s)). split; [reflexivity | split; assumption].
Qed.

Theorem diamond_widen_sound_discrete : forall hints a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  forall x y,
    (gamma_diamond_int (mk_diamond (OVInt a1) (OVInt s1)) x y \/
     gamma_diamond_int (mk_diamond (OVInt a2) (OVInt s2)) x y) ->
    gamma_diamond_int (diamond_widen hints (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2))) x y.
Proof.
  intros hints a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 x y [[H1 H2] | [H1 H2]];
    split; apply IvalLattice.widen_sound; auto.
Qed.

Theorem diamond_from_intervals_sound_discrete : forall t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  forall x y,
    IvalSpec.gamma t1 x -> IvalSpec.gamma t2 y ->
    gamma_diamond_int (diamond_from_intervals (OVInt t1) (OVInt t2)) x y.
Proof.
  intros t1 t2 H1 H2 x y Hx Hy.
  split; [apply IvalArith.add_sound | apply IvalArith.sub_sound]; assumption.
Qed.

Theorem diamond_transitive_sound_discrete : forall a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  forall x y z,
    gamma_diamond_int (mk_diamond (OVInt a1) (OVInt s1)) x y ->
    gamma_diamond_int (mk_diamond (OVInt a2) (OVInt s2)) y z ->
    exists d,
      diamond_transitive (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2)) = OVal d /\
      gamma_diamond_int d x z.
Proof.
  intros a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 x y z [Hxy_a Hxy_s] [Hyz_a Hyz_s].
  assert (Hadd1 : IvalSpec.gamma (IvalArith.sub a1 s2) (x + z))
    by (replace (x + z) with ((x + y) - (y - z)) by lia; apply IvalArith.sub_sound; assumption).
  assert (Hadd2 : IvalSpec.gamma (IvalArith.add s1 a2) (x + z))
    by (replace (x + z) with ((x - y) + (y + z)) by lia; apply IvalArith.add_sound; assumption).
  assert (Hsub1 : IvalSpec.gamma (IvalArith.sub a1 a2) (x - z))
    by (replace (x - z) with ((x + y) - (y + z)) by lia; apply IvalArith.sub_sound; assumption).
  assert (Hsub2 : IvalSpec.gamma (IvalArith.add s1 s2) (x - z))
    by (replace (x - z) with ((x - y) + (y - z)) by lia; apply IvalArith.add_sound; assumption).
  pose proof (IvalLattice.narrow_sound _ _ (IvalArith.sub_wf a1 s2 Ha1 Hs2) (IvalArith.add_wf s1 a2 Hs1 Ha2) (x + z) Hadd1 Hadd2)
    as [a [Hna Hga]].
  pose proof (IvalLattice.narrow_sound _ _ (IvalArith.sub_wf a1 a2 Ha1 Ha2) (IvalArith.add_wf s1 s2 Hs1 Hs2) (x - z) Hsub1 Hsub2)
    as [s [Hns Hgs]].
  unfold diamond_transitive; simpl. rewrite Hna, Hns.
  exists (mk_diamond (OVInt a) (OVInt s)). split; [reflexivity | split; assumption].
Qed.

(** ========================================================================= *)
(** Discrete integer soundness theorems for [diamond] (ZERO axioms)           *)
(** ========================================================================= *)

Theorem diamond_top_sound_int : forall x y,
  gamma_diamond (diamond_top VKInt) (CVInt x) (CVInt y).
Proof.
  intros x y. split; apply IvalSpec.top_sound.
Qed.

Theorem diamond_make_sound_int : forall op t x y,
  gamma_oct_val_rel (OVInt t) op (CVInt x) (CVInt y) ->
  gamma_diamond (diamond_make op (OVInt t)) (CVInt x) (CVInt y).
Proof.
  intros [] t x y H; unfold diamond_make, gamma_diamond; simpl; split;
    try exact H; apply IvalSpec.top_sound.
Qed.

Theorem diamond_swap_sound_int : forall (sw : bool) a s x y,
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_diamond (mk_diamond (OVInt a) (OVInt s))
    (if sw then CVInt y else CVInt x)
    (if sw then CVInt x else CVInt y) ->
  gamma_diamond (diamond_swap sw (mk_diamond (OVInt a) (OVInt s))) (CVInt x) (CVInt y).
Proof.
  intros [] a s x y Ha Hs [Hadd Hsub]; unfold diamond_swap, gamma_diamond in *; simpl in *.
  - split.
    + replace (x + y) with (y + x) by lia. exact Hadd.
    + replace (x - y) with (- (y - x)) by lia. apply IvalArith.neg_sound; assumption.
  - split; assumption.
Qed.

Theorem diamond_neg_sound_int : forall a s x y,
  IvalSpec.wf a -> IvalSpec.wf s ->
  gamma_diamond (mk_diamond (OVInt a) (OVInt s)) (CVInt x) (CVInt y) ->
  gamma_diamond (diamond_neg (mk_diamond (OVInt a) (OVInt s))) (CVInt (- x)) (CVInt (- y)).
Proof.
  intros a s x y Ha Hs [Hadd Hsub]; unfold diamond_neg, gamma_diamond in *; simpl in *.
  split.
  - replace (- x + - y) with (- (x + y)) by lia. apply IvalArith.neg_sound; assumption.
  - replace (- x - - y) with (- (x - y)) by lia. apply IvalArith.neg_sound; assumption.
Qed.

Theorem diamond_is_included_sound_int : forall a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  diamond_is_included (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2)) = true ->
  forall x y,
    gamma_diamond (mk_diamond (OVInt a1) (OVInt s1)) (CVInt x) (CVInt y) ->
    gamma_diamond (mk_diamond (OVInt a2) (OVInt s2)) (CVInt x) (CVInt y).
Proof.
  intros a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 Hinc x y [Hadd Hsub].
  unfold diamond_is_included in Hinc; simpl in Hinc.
  rewrite andb_true_iff in Hinc. destruct Hinc as [Hi1 Hi2].
  split; [eapply IvalSpec.is_included_sound; [exact Ha1 | exact Ha2 | exact Hi1 | exact Hadd]
         | eapply IvalSpec.is_included_sound; [exact Hs1 | exact Hs2 | exact Hi2 | exact Hsub]].
Qed.

Theorem diamond_join_sound_int : forall a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  forall x y,
    (gamma_diamond (mk_diamond (OVInt a1) (OVInt s1)) (CVInt x) (CVInt y) \/
     gamma_diamond (mk_diamond (OVInt a2) (OVInt s2)) (CVInt x) (CVInt y)) ->
    gamma_diamond (diamond_join (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2)))
      (CVInt x) (CVInt y).
Proof.
  intros a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 x y [[H1 H2] | [H1 H2]];
    split; [apply IvalLattice.join_sound_l | apply IvalLattice.join_sound_l
           | apply IvalLattice.join_sound_r | apply IvalLattice.join_sound_r]; assumption.
Qed.

Theorem diamond_narrow_sound_int : forall a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  forall x y,
    gamma_diamond (mk_diamond (OVInt a1) (OVInt s1)) (CVInt x) (CVInt y) ->
    gamma_diamond (mk_diamond (OVInt a2) (OVInt s2)) (CVInt x) (CVInt y) ->
    exists d,
      diamond_narrow (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2)) = OVal d /\
      gamma_diamond d (CVInt x) (CVInt y).
Proof.
  intros a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 x y [H1a H1s] [H2a H2s].
  pose proof (IvalLattice.narrow_sound a1 a2 Ha1 Ha2 (x + y) H1a H2a) as [a [Hna Hga]].
  pose proof (IvalLattice.narrow_sound s1 s2 Hs1 Hs2 (x - y) H1s H2s) as [s [Hns Hgs]].
  unfold diamond_narrow; simpl. rewrite Hna, Hns.
  exists (mk_diamond (OVInt a) (OVInt s)). split; [reflexivity | split; assumption].
Qed.

Theorem diamond_widen_sound_int : forall hints a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  forall x y,
    (gamma_diamond (mk_diamond (OVInt a1) (OVInt s1)) (CVInt x) (CVInt y) \/
     gamma_diamond (mk_diamond (OVInt a2) (OVInt s2)) (CVInt x) (CVInt y)) ->
    gamma_diamond (diamond_widen hints (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2)))
      (CVInt x) (CVInt y).
Proof.
  intros hints a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 x y [[H1 H2] | [H1 H2]];
    split; apply IvalLattice.widen_sound; auto.
Qed.

Theorem diamond_from_intervals_sound_int : forall t1 t2,
  IvalSpec.wf t1 -> IvalSpec.wf t2 ->
  forall x y,
    gamma_oct_val (OVInt t1) (CVInt x) ->
    gamma_oct_val (OVInt t2) (CVInt y) ->
    gamma_diamond (diamond_from_intervals (OVInt t1) (OVInt t2)) (CVInt x) (CVInt y).
Proof.
  intros t1 t2 H1 H2 x y Hx Hy.
  split; [apply IvalArith.add_sound | apply IvalArith.sub_sound]; assumption.
Qed.

Theorem diamond_transitive_sound_int : forall a1 s1 a2 s2,
  IvalSpec.wf a1 -> IvalSpec.wf s1 -> IvalSpec.wf a2 -> IvalSpec.wf s2 ->
  forall x y z,
    gamma_diamond (mk_diamond (OVInt a1) (OVInt s1)) (CVInt x) (CVInt y) ->
    gamma_diamond (mk_diamond (OVInt a2) (OVInt s2)) (CVInt y) (CVInt z) ->
    exists d,
      diamond_transitive (mk_diamond (OVInt a1) (OVInt s1)) (mk_diamond (OVInt a2) (OVInt s2)) = OVal d /\
      gamma_diamond d (CVInt x) (CVInt z).
Proof.
  intros a1 s1 a2 s2 Ha1 Hs1 Ha2 Hs2 x y z [Hxy_a Hxy_s] [Hyz_a Hyz_s].
  assert (Hadd1 : IvalSpec.gamma (IvalArith.sub a1 s2) (x + z)).
  { replace (x + z) with ((x + y) - (y - z)) by lia.
    apply IvalArith.sub_sound; assumption. }
  assert (Hadd2 : IvalSpec.gamma (IvalArith.add s1 a2) (x + z)).
  { replace (x + z) with ((x - y) + (y + z)) by lia.
    apply IvalArith.add_sound; assumption. }
  assert (Hsub1 : IvalSpec.gamma (IvalArith.sub a1 a2) (x - z)).
  { replace (x - z) with ((x + y) - (y + z)) by lia.
    apply IvalArith.sub_sound; assumption. }
  assert (Hsub2 : IvalSpec.gamma (IvalArith.add s1 s2) (x - z)).
  { replace (x - z) with ((x - y) + (y - z)) by lia.
    apply IvalArith.add_sound; assumption. }
  pose proof (IvalLattice.narrow_sound _ _ (IvalArith.sub_wf a1 s2 Ha1 Hs2) (IvalArith.add_wf s1 a2 Hs1 Ha2) (x + z) Hadd1 Hadd2)
    as [a [Hna Hga]].
  pose proof (IvalLattice.narrow_sound _ _ (IvalArith.sub_wf a1 a2 Ha1 Ha2) (IvalArith.add_wf s1 s2 Hs1 Hs2) (x - z) Hsub1 Hsub2)
    as [s [Hns Hgs]].
  unfold diamond_transitive; simpl. rewrite Hna, Hns.
  exists (mk_diamond (OVInt a) (OVInt s)). split; [reflexivity | split; assumption].
Qed.

(** ========================================================================= *)
(** General (Int + Float) soundness theorems for [diamond]                    *)
(** ========================================================================= *)

Theorem diamond_top_sound : forall c1 c2,
  cval_kind c1 = cval_kind c2 ->
  gamma_diamond (diamond_top (cval_kind c1)) c1 c2.
Proof.
  intros c1 c2 Hk. split; apply ov_top_sound_rel; exact Hk.
Qed.

Theorem diamond_make_sound : forall op v c1 c2,
  gamma_oct_val_rel v op c1 c2 ->
  gamma_diamond (diamond_make op v) c1 c2.
Proof.
  intros [] [t | f] [x | fx] [y | fy] H; unfold diamond_make, gamma_diamond in *; simpl in *; try contradiction.
  - split; [exact H | apply IvalSpec.top_sound].
  - split; [exact H | apply gamma_float_rel_top].
  - split; [apply IvalSpec.top_sound | exact H].
  - split; [apply gamma_float_rel_top | exact H].
Qed.

Theorem diamond_swap_sound : forall (sw : bool) d,
  wf_diamond d ->
  forall c1 c2,
    gamma_diamond d (if sw then c2 else c1) (if sw then c1 else c2) ->
    gamma_diamond (diamond_swap sw d) c1 c2.
Proof.
  intros [] [a s] [_ [Ha Hs]] c1 c2 [Hadd Hsub]; unfold diamond_swap, gamma_diamond in *; simpl in *.
  - split.
    + destruct a as [ta | fa]; destruct c1 as [x | fx]; destruct c2 as [y | fy]; simpl in *; try contradiction.
      * replace (x + y) with (y + x) by lia. exact Hadd.
      * unfold gamma_float_rel in *. rewrite andb_comm in Hadd.
        destruct (flt_is_finite prec64 emax64 fx && flt_is_finite prec64 emax64 fy).
        -- replace (B2R fx + B2R fy)%R with (B2R fy + B2R fx)%R by lra. exact Hadd.
        -- exact Hadd.
    + apply ov_neg_sound_rel; assumption.
  - split; assumption.
Qed.

Theorem diamond_is_included_sound : forall d1 d2,
  wf_diamond d1 -> wf_diamond d2 ->
  diamond_is_included d1 d2 = true ->
  forall c1 c2,
    gamma_diamond d1 c1 c2 ->
    gamma_diamond d2 c1 c2.
Proof.
  intros [a1 s1] [a2 s2] [_ [Ha1 Hs1]] [_ [Ha2 Hs2]] Hinc c1 c2 [Hadd Hsub].
  unfold diamond_is_included in Hinc; simpl in Hinc.
  rewrite andb_true_iff in Hinc. destruct Hinc as [Hi1 Hi2].
  split; [eapply ov_is_included_sound_rel; [exact Ha1 | exact Ha2 | exact Hi1 | exact Hadd]
         | eapply ov_is_included_sound_rel; [exact Hs1 | exact Hs2 | exact Hi2 | exact Hsub]].
Qed.

Theorem diamond_join_sound : forall d1 d2,
  wf_diamond d1 -> wf_diamond d2 ->
  diamond_kind d1 = diamond_kind d2 ->
  forall c1 c2,
    (gamma_diamond d1 c1 c2 \/ gamma_diamond d2 c1 c2) ->
    gamma_diamond (diamond_join d1 d2) c1 c2.
Proof.
  intros [a1 s1] [a2 s2] [Hk1 [Ha1 Hs1]] [Hk2 [Ha2 Hs2]] Hkd c1 c2 [[H1 H2] | [H1 H2]];
    unfold diamond_kind, gamma_diamond in *; simpl in *.
  - split; [apply ov_join_sound_rel; [exact Ha1 | exact Ha2 | exact Hkd | left; exact H1]
           | apply ov_join_sound_rel; [exact Hs1 | exact Hs2 | congruence | left; exact H2]].
  - split; [apply ov_join_sound_rel; [exact Ha1 | exact Ha2 | exact Hkd | right; exact H1]
           | apply ov_join_sound_rel; [exact Hs1 | exact Hs2 | congruence | right; exact H2]].
Qed.

Theorem diamond_narrow_sound : forall d1 d2,
  wf_diamond d1 -> wf_diamond d2 ->
  forall c1 c2,
    gamma_diamond d1 c1 c2 ->
    gamma_diamond d2 c1 c2 ->
    exists d, diamond_narrow d1 d2 = OVal d /\ gamma_diamond d c1 c2.
Proof.
  intros [a1 s1] [a2 s2] [_ [Ha1 Hs1]] [_ [Ha2 Hs2]] c1 c2 [H1a H1s] [H2a H2s].
  pose proof (ov_narrow_sound_rel a1 a2 Ha1 Ha2 OpAdd c1 c2 H1a H2a) as [a [Hna Hga]].
  pose proof (ov_narrow_sound_rel s1 s2 Hs1 Hs2 OpSub c1 c2 H1s H2s) as [s [Hns Hgs]].
  unfold diamond_narrow; simpl. rewrite Hna, Hns.
  exists (mk_diamond a s). split; [reflexivity | split; assumption].
Qed.

Theorem diamond_widen_sound : forall hints d1 d2,
  wf_diamond d1 -> wf_diamond d2 ->
  diamond_kind d1 = diamond_kind d2 ->
  forall c1 c2,
    (gamma_diamond d1 c1 c2 \/ gamma_diamond d2 c1 c2) ->
    gamma_diamond (diamond_widen hints d1 d2) c1 c2.
Proof.
  intros hints [a1 s1] [a2 s2] [Hk1 [Ha1 Hs1]] [Hk2 [Ha2 Hs2]] Hkd c1 c2 [[H1 H2] | [H1 H2]];
    unfold diamond_kind, gamma_diamond in *; simpl in *.
  - split; [apply ov_widen_sound_rel; [exact Ha1 | exact Ha2 | exact Hkd | left; exact H1]
           | apply ov_widen_sound_rel; [exact Hs1 | exact Hs2 | congruence | left; exact H2]].
  - split; [apply ov_widen_sound_rel; [exact Ha1 | exact Ha2 | exact Hkd | right; exact H1]
           | apply ov_widen_sound_rel; [exact Hs1 | exact Hs2 | congruence | right; exact H2]].
Qed.

Theorem diamond_from_intervals_sound : forall v1 v2,
  wf_oct_val v1 -> wf_oct_val v2 ->
  ov_kind v1 = ov_kind v2 ->
  forall c1 c2,
    gamma_oct_val v1 c1 ->
    gamma_oct_val v2 c2 ->
    gamma_diamond (diamond_from_intervals v1 v2) c1 c2.
Proof.
  intros v1 v2 H1 H2 Hk c1 c2 Hc1 Hc2.
  split; [apply (ov_apply_sound OpAdd) | apply (ov_apply_sound OpSub)]; assumption.
Qed.

Theorem diamond_transitive_sound : forall d_xy d_yz,
  wf_diamond d_xy -> wf_diamond d_yz ->
  forall c1 c2 c3,
    gamma_diamond d_xy c1 c2 ->
    gamma_diamond d_yz c2 c3 ->
    exists d, diamond_transitive d_xy d_yz = OVal d /\ gamma_diamond d c1 c3.
Proof.
  intros [a1 s1] [a2 s2] [Hk1 [Ha1 Hs1]] [Hk2 [Ha2 Hs2]] c1 c2 c3 [Hxy_a Hxy_s] [Hyz_a Hyz_s].
  destruct a1 as [ta1 | fa1]; destruct s1 as [ts1 | fs1];
  destruct a2 as [ta2 | fa2]; destruct s2 as [ts2 | fs2];
    simpl in *; try discriminate;
  destruct c1 as [x | fx]; destruct c2 as [y | fy]; destruct c3 as [z | fz];
    simpl in *; try contradiction.
  - apply (diamond_transitive_sound_int ta1 ts1 ta2 ts2 Ha1 Hs1 Ha2 Hs2 x y z); split; assumption.
  - unfold gamma_float_rel in *.
    destruct (flt_is_finite prec64 emax64 fx) eqn:Hfx;
    destruct (flt_is_finite prec64 emax64 fy) eqn:Hfy;
    destruct (flt_is_finite prec64 emax64 fz) eqn:Hfz; simpl in *.
    + assert (Hadd1 : gamma_fval_real (fval_sub_real fa1 fs2) (B2R fx + B2R fz)%R).
      { replace (B2R fx + B2R fz)%R with ((B2R fx + B2R fy) - (B2R fy - B2R fz))%R by lra.
        apply fval_sub_real_sound; assumption. }
      assert (Hadd2 : gamma_fval_real (fval_add_real fs1 fa2) (B2R fx + B2R fz)%R).
      { replace (B2R fx + B2R fz)%R with ((B2R fx - B2R fy) + (B2R fy + B2R fz))%R by lra.
        apply fval_add_real_sound; assumption. }
      assert (Hsub1 : gamma_fval_real (fval_sub_real fa1 fa2) (B2R fx - B2R fz)%R).
      { replace (B2R fx - B2R fz)%R with ((B2R fx + B2R fy) - (B2R fy + B2R fz))%R by lra.
        apply fval_sub_real_sound; assumption. }
      assert (Hsub2 : gamma_fval_real (fval_add_real fs1 fs2) (B2R fx - B2R fz)%R).
      { replace (B2R fx - B2R fz)%R with ((B2R fx - B2R fy) + (B2R fy - B2R fz))%R by lra.
        apply fval_add_real_sound; assumption. }
      pose proof (fval_narrow_real_sound_R _ _ _ (fval_sub_real_wf fa1 fs2 Ha1 Hs2) (fval_add_real_wf fs1 fa2 Hs1 Ha2) Hadd1 Hadd2)
        as [a [Hna Hga]].
      pose proof (fval_narrow_real_sound_R _ _ _ (fval_sub_real_wf fa1 fa2 Ha1 Ha2) (fval_add_real_wf fs1 fs2 Hs1 Hs2) Hsub1 Hsub2)
        as [s [Hns Hgs]].
      unfold diamond_transitive; simpl. rewrite Hna, Hns.
      exists (mk_diamond (OVFloat a) (OVFloat s)). split; [reflexivity |].
      split; simpl; unfold gamma_float_rel; rewrite Hfx, Hfz; simpl; assumption.
    + (* fz not finite -> Hyz_a and Hyz_s are top *)
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fs2 Ha1 Hs2) (fval_add_real_wf fs1 fa2 Hs1 Ha2)
                    (fval_sub_real_top_r fa1 fs2 Hyz_s) (fval_add_real_top_r fs1 fa2 Hyz_a)) as [a [Hna Hta]].
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fa2 Ha1 Ha2) (fval_add_real_wf fs1 fs2 Hs1 Hs2)
                    (fval_sub_real_top_r fa1 fa2 Hyz_a) (fval_add_real_top_r fs1 fs2 Hyz_s)) as [s [Hns Hts]].
      unfold diamond_transitive; simpl. rewrite Hna, Hns.
      exists (mk_diamond (OVFloat a) (OVFloat s)). split; [reflexivity |].
      split; simpl; unfold gamma_float_rel; rewrite Hfx, Hfz; simpl; assumption.
    + (* fy not finite, fx and fz finite -> all four are top *)
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fs2 Ha1 Hs2) (fval_add_real_wf fs1 fa2 Hs1 Ha2)
                    (fval_sub_real_top_l fa1 fs2 Hxy_a) (fval_add_real_top_l fs1 fa2 Hxy_s)) as [a [Hna Hta]].
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fa2 Ha1 Ha2) (fval_add_real_wf fs1 fs2 Hs1 Hs2)
                    (fval_sub_real_top_l fa1 fa2 Hxy_a) (fval_add_real_top_l fs1 fs2 Hxy_s)) as [s [Hns Hts]].
      unfold diamond_transitive; simpl. rewrite Hna, Hns.
      apply fval_is_top_iff in Hta; [| exact (fval_narrow_real_wf _ _ _ (fval_sub_real_wf _ _ Ha1 Hs2) (fval_add_real_wf _ _ Hs1 Ha2) Hna)].
      apply fval_is_top_iff in Hts; [| exact (fval_narrow_real_wf _ _ _ (fval_sub_real_wf _ _ Ha1 Ha2) (fval_add_real_wf _ _ Hs1 Hs2) Hns)].
      subst a s.
      exists (mk_diamond (OVFloat (FvalSpec.top prec64 emax64)) (OVFloat (FvalSpec.top prec64 emax64))).
      split; [reflexivity | split; apply gamma_float_rel_top].
    + (* fy and fz not finite -> all four are top *)
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fs2 Ha1 Hs2) (fval_add_real_wf fs1 fa2 Hs1 Ha2)
                    (fval_sub_real_top_l fa1 fs2 Hxy_a) (fval_add_real_top_l fs1 fa2 Hxy_s)) as [a [Hna Hta]].
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fa2 Ha1 Ha2) (fval_add_real_wf fs1 fs2 Hs1 Hs2)
                    (fval_sub_real_top_l fa1 fa2 Hxy_a) (fval_add_real_top_l fs1 fs2 Hxy_s)) as [s [Hns Hts]].
      unfold diamond_transitive; simpl. rewrite Hna, Hns.
      exists (mk_diamond (OVFloat a) (OVFloat s)). split; [reflexivity |].
      split; simpl; unfold gamma_float_rel; rewrite Hfx, Hfz; simpl; assumption.
    + (* fx not finite -> Hxy_a and Hxy_s are top *)
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fs2 Ha1 Hs2) (fval_add_real_wf fs1 fa2 Hs1 Ha2)
                    (fval_sub_real_top_l fa1 fs2 Hxy_a) (fval_add_real_top_l fs1 fa2 Hxy_s)) as [a [Hna Hta]].
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fa2 Ha1 Ha2) (fval_add_real_wf fs1 fs2 Hs1 Hs2)
                    (fval_sub_real_top_l fa1 fa2 Hxy_a) (fval_add_real_top_l fs1 fs2 Hxy_s)) as [s [Hns Hts]].
      unfold diamond_transitive; simpl. rewrite Hna, Hns.
      exists (mk_diamond (OVFloat a) (OVFloat s)). split; [reflexivity |].
      split; simpl; unfold gamma_float_rel; rewrite Hfx, Hfz; simpl; assumption.
    + pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fs2 Ha1 Hs2) (fval_add_real_wf fs1 fa2 Hs1 Ha2)
                    (fval_sub_real_top_l fa1 fs2 Hxy_a) (fval_add_real_top_l fs1 fa2 Hxy_s)) as [a [Hna Hta]].
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fa2 Ha1 Ha2) (fval_add_real_wf fs1 fs2 Hs1 Hs2)
                    (fval_sub_real_top_l fa1 fa2 Hxy_a) (fval_add_real_top_l fs1 fs2 Hxy_s)) as [s [Hns Hts]].
      unfold diamond_transitive; simpl. rewrite Hna, Hns.
      exists (mk_diamond (OVFloat a) (OVFloat s)). split; [reflexivity |].
      split; simpl; unfold gamma_float_rel; rewrite Hfx, Hfz; simpl; assumption.
    + pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fs2 Ha1 Hs2) (fval_add_real_wf fs1 fa2 Hs1 Ha2)
                    (fval_sub_real_top_l fa1 fs2 Hxy_a) (fval_add_real_top_l fs1 fa2 Hxy_s)) as [a [Hna Hta]].
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fa2 Ha1 Ha2) (fval_add_real_wf fs1 fs2 Hs1 Hs2)
                    (fval_sub_real_top_l fa1 fa2 Hxy_a) (fval_add_real_top_l fs1 fs2 Hxy_s)) as [s [Hns Hts]].
      unfold diamond_transitive; simpl. rewrite Hna, Hns.
      exists (mk_diamond (OVFloat a) (OVFloat s)). split; [reflexivity |].
      split; simpl; unfold gamma_float_rel; rewrite Hfx, Hfz; simpl; assumption.
    + pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fs2 Ha1 Hs2) (fval_add_real_wf fs1 fa2 Hs1 Ha2)
                    (fval_sub_real_top_l fa1 fs2 Hxy_a) (fval_add_real_top_l fs1 fa2 Hxy_s)) as [a [Hna Hta]].
      pose proof (fval_narrow_real_top _ _ (fval_sub_real_wf fa1 fa2 Ha1 Ha2) (fval_add_real_wf fs1 fs2 Hs1 Hs2)
                    (fval_sub_real_top_l fa1 fa2 Hxy_a) (fval_add_real_top_l fs1 fs2 Hxy_s)) as [s [Hns Hts]].
      unfold diamond_transitive; simpl. rewrite Hna, Hns.
      exists (mk_diamond (OVFloat a) (OVFloat s)). split; [reflexivity |].
      split; simpl; unfold gamma_float_rel; rewrite Hfx, Hfz; simpl; assumption.
Qed.
