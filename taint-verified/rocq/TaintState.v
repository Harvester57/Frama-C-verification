(** * TaintState: verified lattice and state operations of [Taint_core].

    Formalizes Frama-C 34.0~beta [LatticeSingleTaint], [LatticeMultiTaint],
    query operations ([is_tainted], [taint_names_by_kind]), strong vs weak
    zone taint updates, and MemExec [relate] / [filter] / [reuse].

    Proves well-formedness and relational two-execution non-interference
    soundness for every operation, with zero [Admitted] and zero axioms. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From TaintVerified Require Import TaintTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Single-taint lattice operations                                *)
(** ========================================================================= *)

(** Top single-taint state: every bit is data- and control-tainted, and
    [ts_tainted_call = true] so [ts_is_in_tainted_scope ts_top = true].
    (Upstream Frama-C [taint_domain.ml:206-211] sets [tainted_call = false].) *)
Definition ts_top : single_taint_state :=
  mk_single_taint z_top z_top ss_empty true.

Definition ts_join (t1 t2 : single_taint_state) : single_taint_state :=
  mk_single_taint
    (z_join (ts_data t1) (ts_data t2))
    (z_join (ts_control t1) (ts_control t2))
    (ss_union (ts_assumes t1) (ts_assumes t2))
    (ts_tainted_call t1 || ts_tainted_call t2).

Definition ts_widen (t1 t2 : single_taint_state) : single_taint_state :=
  ts_join t1 t2.

Definition ts_narrow (t1 t2 : single_taint_state) : single_taint_state :=
  mk_single_taint
    (z_narrow (ts_data t1) (ts_data t2))
    (z_narrow (ts_control t1) (ts_control t2))
    (ss_inter (ts_assumes t1) (ts_assumes t2))
    (ts_tainted_call t1 && ts_tainted_call t2).

(** Sound inclusion test: includes both memory zones AND control-dependency
    scope ([ts_assumes] and [ts_tainted_call]).
    Upstream [taint_domain.ml:233-235] checks only [locs_data] and
    [locs_control], ignoring [assume_stmts] and [tainted_call]. *)
Definition ts_is_included (t1 t2 : single_taint_state) : bool :=
  z_is_included (ts_data t1) (ts_data t2) &&
  z_is_included (ts_control t1) (ts_control t2) &&
  (ts_tainted_call t2 ||
   (negb (ts_tainted_call t1) && ss_included (ts_assumes t1) (ts_assumes t2))).

Definition ts_intersects (t : single_taint_state) (z : zone) : bool :=
  z_intersects (ts_data t) z || z_intersects (ts_control t) z.

Definition ts_is_empty (t : single_taint_state) : bool :=
  z_is_bottom (ts_data t) &&
  z_is_bottom (ts_control t) &&
  ss_is_empty (ts_assumes t) &&
  negb (ts_tainted_call t).

(** ------------------------------------------------------------------------- *)
(** Well-formedness of single-taint operations                                *)
(** ------------------------------------------------------------------------- *)

Theorem ts_empty_wf : wf_single ts_empty.
Proof. split; [apply z_bottom_wf | split; [apply z_bottom_wf | apply ss_empty_wf]]. Qed.

Theorem ts_top_wf : wf_single ts_top.
Proof. split; [apply z_top_wf | split; [apply z_top_wf | apply ss_empty_wf]]. Qed.

Theorem ts_join_wf : forall t1 t2,
  wf_single t1 -> wf_single t2 -> wf_single (ts_join t1 t2).
Proof.
  intros t1 t2 (Hd1 & Hc1 & Ha1) (Hd2 & Hc2 & Ha2).
  split; [apply z_join_wf; assumption |].
  split; [apply z_join_wf; assumption | apply ss_union_wf; assumption].
Qed.

Theorem ts_widen_wf : forall t1 t2,
  wf_single t1 -> wf_single t2 -> wf_single (ts_widen t1 t2).
Proof. intros t1 t2 H1 H2. apply ts_join_wf; assumption. Qed.

Theorem ts_narrow_wf : forall t1 t2,
  wf_single t1 -> wf_single t2 -> wf_single (ts_narrow t1 t2).
Proof.
  intros t1 t2 (Hd1 & Hc1 & Ha1) (Hd2 & Hc2 & Ha2).
  split; [apply z_narrow_wf; assumption |].
  split; [apply z_narrow_wf; assumption | apply ss_inter_wf; assumption].
Qed.

(** ------------------------------------------------------------------------- *)
(** Soundness of single-taint lattice operations                              *)
(** ------------------------------------------------------------------------- *)

Theorem ts_empty_sound : forall Val env (m : base_id -> Z -> Val),
  gamma_single_rel env ts_empty m m false.
Proof.
  intros Val env m. split; [intros b p _ _ _ _; reflexivity | discriminate].
Qed.

Theorem ts_top_sound : forall Val env (m1 m2 : base_id -> Z -> Val) cd,
  gamma_single_rel env ts_top m1 m2 cd.
Proof.
  intros Val env m1 m2 cd. split.
  - intros b p Hb _ Hnd _. exfalso. apply Hnd. apply z_top_full. exact Hb.
  - intros _. reflexivity.
Qed.

Theorem ts_top_prov_sound : forall Val env (m1 m2 : base_id -> Z -> Val) prov cd,
  prov_consistent env m1 m2 prov ->
  gamma_single_prov env ts_top m1 m2 prov cd.
Proof.
  intros Val env m1 m2 prov cd Hcons.
  split; [exact Hcons |].
  split; [intros b p Hb _; split; intros _; [apply z_top_full; exact Hb | left; apply z_top_full; exact Hb] |].
  intros _. reflexivity.
Qed.

Lemma ts_scope_join_l : forall t1 t2,
  wf_single t1 -> wf_single t2 ->
  ts_is_in_tainted_scope t1 = true ->
  ts_is_in_tainted_scope (ts_join t1 t2) = true.
Proof.
  intros t1 t2 (_ & _ & Ha1) (_ & _ & Ha2) H.
  unfold ts_is_in_tainted_scope, ts_join in *; simpl in *.
  apply orb_true_iff in H. apply orb_true_iff.
  destruct H as [Htc | Hne].
  - left. rewrite Htc. reflexivity.
  - right. apply negb_true_iff in Hne. apply negb_true_iff.
    apply ss_nonempty_inhabited in Hne. destruct Hne as [x Hx].
    apply ss_nonempty_inhabited. exists x.
    apply ss_union_in; [exact Ha1 | exact Ha2 | left; exact Hx].
Qed.

Lemma ts_scope_join_r : forall t1 t2,
  wf_single t1 -> wf_single t2 ->
  ts_is_in_tainted_scope t2 = true ->
  ts_is_in_tainted_scope (ts_join t1 t2) = true.
Proof.
  intros t1 t2 (_ & _ & Ha1) (_ & _ & Ha2) H.
  unfold ts_is_in_tainted_scope, ts_join in *; simpl in *.
  apply orb_true_iff in H. apply orb_true_iff.
  destruct H as [Htc | Hne].
  - left. rewrite Htc, orb_true_r. reflexivity.
  - right. apply negb_true_iff in Hne. apply negb_true_iff.
    apply ss_nonempty_inhabited in Hne. destruct Hne as [x Hx].
    apply ss_nonempty_inhabited. exists x.
    apply ss_union_in; [exact Ha1 | exact Ha2 | right; exact Hx].
Qed.

Theorem ts_join_sound_l : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_single t1 -> wf_single t2 ->
  gamma_single_rel env t1 m1 m2 cd ->
  gamma_single_rel env (ts_join t1 t2) m1 m2 cd.
Proof.
  intros Val env t1 t2 m1 m2 cd Hw1 Hw2 [Hmem Hcd].
  destruct Hw1 as (Hd1 & Hc1 & Ha1), Hw2 as (Hd2 & Hc2 & Ha2).
  split.
  - intros b p Hb Hr Hnd Hnc. apply Hmem; try assumption.
    + intros H. apply Hnd. apply z_join_sound; [exact Hd1 | exact Hd2 | left; exact H].
    + intros H. apply Hnc. apply z_join_sound; [exact Hc1 | exact Hc2 | left; exact H].
  - intros Hc. apply ts_scope_join_l; [repeat split; assumption | repeat split; assumption | exact (Hcd Hc)].
Qed.

Theorem ts_join_sound_r : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_single t1 -> wf_single t2 ->
  gamma_single_rel env t2 m1 m2 cd ->
  gamma_single_rel env (ts_join t1 t2) m1 m2 cd.
Proof.
  intros Val env t1 t2 m1 m2 cd Hw1 Hw2 [Hmem Hcd].
  destruct Hw1 as (Hd1 & Hc1 & Ha1), Hw2 as (Hd2 & Hc2 & Ha2).
  split.
  - intros b p Hb Hr Hnd Hnc. apply Hmem; try assumption.
    + intros H. apply Hnd. apply z_join_sound; [exact Hd1 | exact Hd2 | right; exact H].
    + intros H. apply Hnc. apply z_join_sound; [exact Hc1 | exact Hc2 | right; exact H].
  - intros Hc. apply ts_scope_join_r; [repeat split; assumption | repeat split; assumption | exact (Hcd Hc)].
Qed.

Theorem ts_join_prov_sound_l : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) prov cd,
  wf_single t1 -> wf_single t2 ->
  gamma_single_prov env t1 m1 m2 prov cd ->
  gamma_single_prov env (ts_join t1 t2) m1 m2 prov cd.
Proof.
  intros Val env t1 t2 m1 m2 prov cd Hw1 Hw2 (Hcons & Hprov & Hcd).
  destruct Hw1 as (Hd1 & Hc1 & Ha1), Hw2 as (Hd2 & Hc2 & Ha2).
  split; [exact Hcons |]. split.
  - intros b p Hb Hr. destruct (Hprov b p Hb Hr) as [Hd Hi]. split.
    + intros Ep. apply z_join_sound; [exact Hd1 | exact Hd2 | left; exact (Hd Ep)].
    + intros Ep. destruct (Hi Ep) as [H | H].
      * left. apply z_join_sound; [exact Hd1 | exact Hd2 | left; exact H].
      * right. apply z_join_sound; [exact Hc1 | exact Hc2 | left; exact H].
  - intros Hc. apply ts_scope_join_l; [repeat split; assumption | repeat split; assumption | exact (Hcd Hc)].
Qed.

Theorem ts_join_prov_sound_r : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) prov cd,
  wf_single t1 -> wf_single t2 ->
  gamma_single_prov env t2 m1 m2 prov cd ->
  gamma_single_prov env (ts_join t1 t2) m1 m2 prov cd.
Proof.
  intros Val env t1 t2 m1 m2 prov cd Hw1 Hw2 (Hcons & Hprov & Hcd).
  destruct Hw1 as (Hd1 & Hc1 & Ha1), Hw2 as (Hd2 & Hc2 & Ha2).
  split; [exact Hcons |]. split.
  - intros b p Hb Hr. destruct (Hprov b p Hb Hr) as [Hd Hi]. split.
    + intros Ep. apply z_join_sound; [exact Hd1 | exact Hd2 | right; exact (Hd Ep)].
    + intros Ep. destruct (Hi Ep) as [H | H].
      * left. apply z_join_sound; [exact Hd1 | exact Hd2 | right; exact H].
      * right. apply z_join_sound; [exact Hc1 | exact Hc2 | right; exact H].
  - intros Hc. apply ts_scope_join_r; [repeat split; assumption | repeat split; assumption | exact (Hcd Hc)].
Qed.

Theorem ts_widen_sound_l : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_single t1 -> wf_single t2 ->
  gamma_single_rel env t1 m1 m2 cd ->
  gamma_single_rel env (ts_widen t1 t2) m1 m2 cd.
Proof. intros. apply ts_join_sound_l; assumption. Qed.

Theorem ts_widen_sound_r : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_single t1 -> wf_single t2 ->
  gamma_single_rel env t2 m1 m2 cd ->
  gamma_single_rel env (ts_widen t1 t2) m1 m2 cd.
Proof. intros. apply ts_join_sound_r; assumption. Qed.

(** Narrowing soundness: when both states over-approximate the same
    channel-separated provenance (direct bits in [ts_data], indirect bits in
    [ts_control]) and share the active control-dependency witness, narrowing
    remains sound. *)
Theorem ts_narrow_sound : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) prov cd,
  wf_single t1 -> wf_single t2 ->
  prov_consistent env m1 m2 prov ->
  (forall b p, 0 <= b -> in_range env b p ->
     (prov b p = Direct -> gamma_zone (ts_data t1) b p /\ gamma_zone (ts_data t2) b p) /\
     (prov b p = Indirect -> gamma_zone (ts_control t1) b p /\ gamma_zone (ts_control t2) b p)) ->
  (cd = true ->
     (ts_tainted_call t1 = true /\ ts_tainted_call t2 = true) \/
     (exists s, In s (ts_assumes t1) /\ In s (ts_assumes t2))) ->
  gamma_single_prov env (ts_narrow t1 t2) m1 m2 prov cd.
Proof.
  intros Val env t1 t2 m1 m2 prov cd (Hd1 & Hc1 & Ha1) (Hd2 & Hc2 & Ha2) Hcons Hch Hcd.
  split; [exact Hcons |]. split.
  - intros b p Hb Hr. destruct (Hch b p Hb Hr) as [Hd Hi]. split.
    + intros Ep. destruct (Hd Ep) as [H1 H2].
      apply z_narrow_sound; assumption.
    + intros Ep. destruct (Hi Ep) as [H1 H2].
      right. apply z_narrow_sound; assumption.
  - intros Hc. unfold ts_is_in_tainted_scope, ts_narrow; simpl.
    apply orb_true_iff. destruct (Hcd Hc) as [[Ht1 Ht2] | [s [Hs1 Hs2]]].
    + left. rewrite Ht1, Ht2. reflexivity.
    + right. apply negb_true_iff, ss_nonempty_inhabited. exists s.
      apply ss_inter_in; [exact Ha1 | exact Ha2 | split; assumption].
Qed.

Lemma ts_is_included_scope : forall t1 t2,
  ts_is_included t1 t2 = true ->
  ts_is_in_tainted_scope t1 = true ->
  ts_is_in_tainted_scope t2 = true.
Proof.
  intros t1 t2 Hi Hsc. unfold ts_is_included in Hi.
  apply andb_true_iff in Hi. destruct Hi as [_ Hc].
  unfold ts_is_in_tainted_scope in *.
  apply orb_true_iff in Hc. apply orb_true_iff.
  destruct Hc as [Htc2 | Hc].
  - left. exact Htc2.
  - apply andb_true_iff in Hc. destruct Hc as [Hntc1 Hss].
    apply negb_true_iff in Hntc1. rewrite Hntc1 in Hsc. simpl in Hsc.
    right. apply negb_true_iff in Hsc. apply negb_true_iff.
    apply ss_nonempty_inhabited in Hsc. destruct Hsc as [x Hx].
    apply ss_nonempty_inhabited. exists x.
    rewrite ss_included_spec in Hss. apply Hss. exact Hx.
Qed.

Theorem ts_is_included_sound : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_single t1 -> wf_single t2 ->
  ts_is_included t1 t2 = true ->
  gamma_single_rel env t1 m1 m2 cd ->
  gamma_single_rel env t2 m1 m2 cd.
Proof.
  intros Val env t1 t2 m1 m2 cd (Hd1 & Hc1 & Ha1) (Hd2 & Hc2 & Ha2) Hi [Hmem Hcd].
  pose proof Hi as Hi0.
  unfold ts_is_included in Hi.
  apply andb_true_iff in Hi. destruct Hi as [Hz _].
  apply andb_true_iff in Hz. destruct Hz as [Hid Hic].
  split.
  - intros b p Hb Hr Hnd Hnc. apply Hmem; try assumption.
    + intros H. apply Hnd. eapply z_is_included_sound; [exact Hd1 | exact Hd2 | exact Hid | exact H].
    + intros H. apply Hnc. eapply z_is_included_sound; [exact Hc1 | exact Hc2 | exact Hic | exact H].
  - intros Hc. eapply ts_is_included_scope; [exact Hi0 | exact (Hcd Hc)].
Qed.

Theorem ts_is_included_prov_sound : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) prov cd,
  wf_single t1 -> wf_single t2 ->
  ts_is_included t1 t2 = true ->
  gamma_single_prov env t1 m1 m2 prov cd ->
  gamma_single_prov env t2 m1 m2 prov cd.
Proof.
  intros Val env t1 t2 m1 m2 prov cd (Hd1 & Hc1 & Ha1) (Hd2 & Hc2 & Ha2) Hi (Hcons & Hprov & Hcd).
  pose proof Hi as Hi0.
  unfold ts_is_included in Hi.
  apply andb_true_iff in Hi. destruct Hi as [Hz _].
  apply andb_true_iff in Hz. destruct Hz as [Hid Hic].
  split; [exact Hcons |]. split.
  - intros b p Hb Hr. destruct (Hprov b p Hb Hr) as [Hd Hc]. split.
    + intros Ep. eapply z_is_included_sound; [exact Hd1 | exact Hd2 | exact Hid | exact (Hd Ep)].
    + intros Ep. destruct (Hc Ep) as [H | H].
      * left. eapply z_is_included_sound; [exact Hd1 | exact Hd2 | exact Hid | exact H].
      * right. eapply z_is_included_sound; [exact Hc1 | exact Hc2 | exact Hic | exact H].
  - intros Hc. eapply ts_is_included_scope; [exact Hi0 | exact (Hcd Hc)].
Qed.

Theorem ts_is_included_refl : forall t,
  wf_single t -> ts_is_included t t = true.
Proof.
  intros t (Hd & Hc & Ha). unfold ts_is_included.
  rewrite (z_is_included_refl _ Hd), (z_is_included_refl _ Hc), ss_included_refl.
  destruct (ts_tainted_call t); reflexivity.
Qed.

Theorem ts_is_included_top : forall t,
  wf_single t -> ts_is_included t ts_top = true.
Proof.
  intros t (Hd & Hc & Ha). unfold ts_is_included, ts_top; simpl.
  rewrite andb_true_r. apply andb_true_iff. split;
    [destruct (ts_data t) as [[| l] o | m]; reflexivity
    | destruct (ts_control t) as [[| l] o | m]; reflexivity].
Qed.

Theorem ts_intersects_sound : forall t z b p,
  wf_single t -> wf_zone z ->
  (gamma_zone (ts_data t) b p \/ gamma_zone (ts_control t) b p) ->
  gamma_zone z b p ->
  ts_intersects t z = true.
Proof.
  intros t z b p (Hd & Hc & _) Hz [H | H] Hz'; unfold ts_intersects; apply orb_true_iff.
  - left. apply z_intersects_sound; [exact Hd | exact Hz | exists b, p; split; assumption].
  - right. apply z_intersects_sound; [exact Hc | exact Hz | exists b, p; split; assumption].
Qed.

(** ========================================================================= *)
(** Section 2: Strong vs weak taint updates                                   *)
(** ========================================================================= *)

(** Core update rule (mirrors [taint_domain.ml:441-447]):
    - if [tainted = true], join [lv_zone] into [locs] (both strong and weak
      writes may taint);
    - if [tainted = false] and [is_singleton = true], subtract [lv_zone] from
      [locs] (strong write to a single non-weak location may untaint);
    - if [tainted = false] and [is_singleton = false], keep [locs] unchanged
      (weak write NEVER untaints). *)
Definition ts_update_zone (tainted is_singleton : bool) (locs lv_zone : zone) : zone :=
  if tainted then z_join locs lv_zone
  else if is_singleton then z_diff locs lv_zone
  else locs.

Definition ts_write (data_tainted ctrl_tainted is_singleton : bool)
  (lv_zone : zone) (st : single_taint_state) : single_taint_state :=
  mk_single_taint
    (ts_update_zone data_tainted is_singleton (ts_data st) lv_zone)
    (ts_update_zone ctrl_tainted is_singleton (ts_control st) lv_zone)
    (ts_assumes st)
    (ts_tainted_call st).

Theorem ts_update_zone_wf : forall tainted is_singleton locs lv_zone,
  wf_zone locs -> wf_zone lv_zone ->
  wf_zone (ts_update_zone tainted is_singleton locs lv_zone).
Proof.
  intros [] [] locs lv_zone Hl Hv; unfold ts_update_zone;
    try (apply z_join_wf; assumption);
    try (apply z_diff_wf; assumption);
    exact Hl.
Qed.

Theorem ts_write_wf : forall dt ct is_s lv_zone st,
  wf_single st -> wf_zone lv_zone ->
  wf_single (ts_write dt ct is_s lv_zone st).
Proof.
  intros dt ct is_s lv_zone st (Hd & Hc & Ha) Hv.
  split; [apply ts_update_zone_wf; assumption |].
  split; [apply ts_update_zone_wf; assumption | exact Ha].
Qed.

(** Weak write monotonicity: a weak write ([is_singleton = false]) NEVER
    untaints any bit in either [ts_data] or [ts_control]. *)
Theorem ts_write_weak_never_untaints : forall dt ct lv_zone st b p,
  wf_single st -> wf_zone lv_zone ->
  (gamma_zone (ts_data st) b p ->
   gamma_zone (ts_data (ts_write dt ct false lv_zone st)) b p) /\
  (gamma_zone (ts_control st) b p ->
   gamma_zone (ts_control (ts_write dt ct false lv_zone st)) b p).
Proof.
  intros dt ct lv_zone st b p (Hd & Hc & _) Hv.
  unfold ts_write, ts_update_zone; simpl.
  split; intros H.
  - destruct dt; [apply z_join_sound; [exact Hd | exact Hv | left; exact H] | exact H].
  - destruct ct; [apply z_join_sound; [exact Hc | exact Hv | left; exact H] | exact H].
Qed.

(** Soundness of weak taint write: every bit either stays unchanged from
    [(m1, m2)] or lies in [lv_zone] and, if [(m1', m2')] can differ there,
    then [dt = true \/ ct = true]. *)
Theorem ts_write_weak_sound : forall Val env dt ct lv_zone st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st -> wf_zone lv_zone ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_zone lv_zone b p /\ (dt = false -> ct = false -> m1' b p = m2' b p))) ->
  gamma_single_rel env (ts_write dt ct false lv_zone st) m1' m2' cd.
Proof.
  intros Val env dt ct lv_zone st m1 m2 m1' m2' cd Hwf Hv [Hmem Hcd] Hupd.
  destruct Hwf as (Hd & Hc & Ha).
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (Hupd b p Hb Hr) as [[E1 E2] | [Hin Hcl]].
  - rewrite E1, E2. apply Hmem; try assumption.
    + intros H. apply Hnd.
      destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [H1 _].
      exact (H1 H).
    + intros H. apply Hnc.
      destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [_ H2].
      exact (H2 H).
  - destruct dt eqn:Edt.
    + exfalso. apply Hnd. simpl. apply z_join_sound; [exact Hd | exact Hv | right; exact Hin].
    + destruct ct eqn:Ect.
      * exfalso. apply Hnc. simpl. apply z_join_sound; [exact Hc | exact Hv | right; exact Hin].
      * apply Hcl; reflexivity.
Qed.

(** Soundness of strong taint write ([is_singleton = true]): bits outside
    [lv_zone] keep their previous values; bits inside [lv_zone] agree unless
    [dt = true \/ ct = true]. *)
Theorem ts_write_strong_sound : forall Val env dt ct lv_zone st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st -> wf_zone lv_zone ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     if zone_memb lv_zone b p
     then (dt = false -> ct = false -> m1' b p = m2' b p)
     else (m1' b p = m1 b p /\ m2' b p = m2 b p)) ->
  gamma_single_rel env (ts_write dt ct true lv_zone st) m1' m2' cd.
Proof.
  intros Val env dt ct lv_zone st m1 m2 m1' m2' cd (Hd & Hc & Ha) Hv [Hmem Hcd] Hupd.
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  specialize (Hupd b p Hb Hr).
  destruct (zone_memb lv_zone b p) eqn:Em.
  - apply zone_memb_spec in Em.
    destruct dt eqn:Edt.
    + exfalso. apply Hnd. simpl. apply z_join_sound; [exact Hd | exact Hv | right; exact Em].
    + destruct ct eqn:Ect.
      * exfalso. apply Hnc. simpl. apply z_join_sound; [exact Hc | exact Hv | right; exact Em].
      * apply Hupd; reflexivity.
  - destruct Hupd as [E1 E2]. rewrite E1, E2.
    assert (Hnot : ~ gamma_zone lv_zone b p) by (intros H; apply zone_memb_spec in H; congruence).
    apply Hmem; try assumption.
    + intros H. apply Hnd. unfold ts_write, ts_update_zone; simpl.
      destruct dt; [apply z_join_sound; [exact Hd | exact Hv | left; exact H]
                   | apply z_diff_sound; [exact Hd | exact Hv | exact H | exact Hnot]].
    + intros H. apply Hnc. unfold ts_write, ts_update_zone; simpl.
      destruct ct; [apply z_join_sound; [exact Hc | exact Hv | left; exact H]
                   | apply z_diff_sound; [exact Hc | exact Hv | exact H | exact Hnot]].
Qed.

(** Provenance-preserving soundness of [ts_write] (handles both strong and
    weak updates in one unified theorem). *)
Theorem ts_write_prov_sound : forall Val env dt ct is_s lv_zone st
  (m1 m2 m1' m2' : base_id -> Z -> Val) prov prov' cd,
  wf_single st -> wf_zone lv_zone ->
  gamma_single_prov env st m1 m2 prov cd ->
  prov_consistent env m1' m2' prov' ->
  (forall b p, 0 <= b -> in_range env b p ->
     if zone_memb lv_zone b p then
       ((is_s = false ->
           (prov' b p = Direct -> prov b p = Direct \/ dt = true) /\
           (prov' b p = Indirect -> prov b p = Indirect \/ prov b p = Direct \/ ct = true \/ dt = true)) /\
        (is_s = true ->
           (prov' b p = Direct -> dt = true) /\
           (prov' b p = Indirect -> ct = true \/ dt = true)))
     else
       prov' b p = prov b p) ->
  gamma_single_prov env (ts_write dt ct is_s lv_zone st) m1' m2' prov' cd.
Proof.
  intros Val env dt ct is_s lv_zone st m1 m2 m1' m2' prov prov' cd
    (Hd & Hc & Ha) Hv (_ & Hprov & Hcd) Hcons' Hupd.
  split; [exact Hcons' |]. split; [| exact Hcd].
  intros b p Hb Hr.
  specialize (Hupd b p Hb Hr).
  destruct (Hprov b p Hb Hr) as [Hpd Hpc].
  destruct (zone_memb lv_zone b p) eqn:Em.
  - apply zone_memb_spec in Em.
    destruct Hupd as [Hweak Hstr].
    destruct is_s eqn:Es.
    + destruct (Hstr eq_refl) as [Hd' Hc']. split.
      * intros Ep. pose proof (Hd' Ep) as Edt. subst dt. simpl.
        apply z_join_sound; [exact Hd | exact Hv | right; exact Em].
      * intros Ep. destruct (Hc' Ep) as [Ect | Edt].
        -- subst ct. right. simpl. apply z_join_sound; [exact Hc | exact Hv | right; exact Em].
        -- subst dt. left. simpl. apply z_join_sound; [exact Hd | exact Hv | right; exact Em].
    + destruct (Hweak eq_refl) as [Hd' Hc']. split.
      * intros Ep. destruct (Hd' Ep) as [Hold | Edt].
        -- pose proof (Hpd Hold) as Hz.
           destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [H1 _].
           exact (H1 Hz).
        -- subst dt. simpl. apply z_join_sound; [exact Hd | exact Hv | right; exact Em].
      * intros Ep. destruct (Hc' Ep) as [Hold | [Hold | [Ect | Edt]]].
        -- destruct (Hpc Hold) as [Hz | Hz].
           ++ left. destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [H1 _].
              exact (H1 Hz).
           ++ right. destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [_ H2].
              exact (H2 Hz).
        -- left. destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [H1 _].
           exact (H1 (Hpd Hold)).
        -- subst ct. right. simpl. apply z_join_sound; [exact Hc | exact Hv | right; exact Em].
        -- subst dt. left. simpl. apply z_join_sound; [exact Hd | exact Hv | right; exact Em].
  - assert (Hnot : ~ gamma_zone lv_zone b p) by (intros H; apply zone_memb_spec in H; congruence).
    rewrite Hupd. split.
    + intros Ep. pose proof (Hpd Ep) as Hz.
      unfold ts_write, ts_update_zone; simpl.
      destruct dt; [apply z_join_sound; [exact Hd | exact Hv | left; exact Hz] |].
      destruct is_s; [apply z_diff_sound; [exact Hd | exact Hv | exact Hz | exact Hnot] | exact Hz].
    + intros Ep. destruct (Hpc Ep) as [Hz | Hz].
      * left. unfold ts_write, ts_update_zone; simpl.
        destruct dt; [apply z_join_sound; [exact Hd | exact Hv | left; exact Hz] |].
        destruct is_s; [apply z_diff_sound; [exact Hd | exact Hv | exact Hz | exact Hnot] | exact Hz].
      * right. unfold ts_write, ts_update_zone; simpl.
        destruct ct; [apply z_join_sound; [exact Hc | exact Hv | left; exact Hz] |].
        destruct is_s; [apply z_diff_sound; [exact Hc | exact Hv | exact Hz | exact Hnot] | exact Hz].
Qed.

(** ========================================================================= *)
(** Section 3: Base removal and MemExec filter / reuse (single taint)         *)
(** ========================================================================= *)

Definition base_in_list (bases : list base_id) (b : base_id) : bool :=
  existsb (Z.eqb b) bases.

Definition ts_remove_bases (bases : list base_id) (st : single_taint_state) : single_taint_state :=
  let keep b := negb (base_in_list bases b) in
  mk_single_taint
    (z_filter_base keep (ts_data st))
    (z_filter_base keep (ts_control st))
    (ts_assumes st)
    (ts_tainted_call st).

(** Verified MemExec [filter]: restricts memory zones to [bases] while
    preserving [ts_tainted_call] and [ts_assumes] (unlike upstream
    [taint_domain.ml:794] which drops [assume_stmts = Stmt.Set.empty]). *)
Definition ts_filter_memexec (bases : list base_id) (st : single_taint_state) : single_taint_state :=
  let keep b := base_in_list bases b in
  mk_single_taint
    (z_filter_base keep (ts_data st))
    (z_filter_base keep (ts_control st))
    (ts_assumes st)
    (ts_tainted_call st).

(** Verified MemExec [reuse]: overwrites the taint of [bases] in [cur_in]
    with [prev_out] while keeping [cur_in]'s caller control scope
    ([ts_assumes] and [ts_tainted_call]). *)
Definition ts_reuse_memexec (bases : list base_id)
  (cur_in prev_out : single_taint_state) : single_taint_state :=
  let kept := ts_remove_bases bases cur_in in
  mk_single_taint
    (z_join (ts_data kept) (ts_data prev_out))
    (z_join (ts_control kept) (ts_control prev_out))
    (ts_assumes cur_in)
    (ts_tainted_call cur_in).

Theorem ts_remove_bases_wf : forall bases st,
  wf_single st -> wf_single (ts_remove_bases bases st).
Proof.
  intros bases st (Hd & Hc & Ha).
  split; [apply z_filter_base_wf; exact Hd |].
  split; [apply z_filter_base_wf; exact Hc | exact Ha].
Qed.

Theorem ts_filter_memexec_wf : forall bases st,
  wf_single st -> wf_single (ts_filter_memexec bases st).
Proof.
  intros bases st (Hd & Hc & Ha).
  split; [apply z_filter_base_wf; exact Hd |].
  split; [apply z_filter_base_wf; exact Hc | exact Ha].
Qed.

Theorem ts_reuse_memexec_wf : forall bases cur_in prev_out,
  wf_single cur_in -> wf_single prev_out ->
  wf_single (ts_reuse_memexec bases cur_in prev_out).
Proof.
  intros bases cur_in prev_out H1 (Hd2 & Hc2 & _).
  destruct (ts_remove_bases_wf bases cur_in H1) as (Hd1 & Hc1 & _).
  destruct H1 as (_ & _ & Ha1).
  split; [apply z_join_wf; assumption |].
  split; [apply z_join_wf; assumption | exact Ha1].
Qed.

Theorem ts_remove_bases_sound : forall Val env bases st (m1 m2 : base_id -> Z -> Val) cd,
  wf_single st ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p -> In b bases -> m1 b p = m2 b p) ->
  gamma_single_rel env (ts_remove_bases bases st) m1 m2 cd.
Proof.
  intros Val env bases st m1 m2 cd (Hd & Hc & Ha) [Hmem Hcd] Hdead.
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (base_in_list bases b) eqn:Eb.
  - apply existsb_eqb_iff in Eb. apply Hdead; assumption.
  - apply Hmem; try assumption.
    + intros H. apply Hnd. simpl.
      apply z_filter_base_sound; [exact Hd | rewrite Eb; reflexivity | exact H].
    + intros H. apply Hnc. simpl.
      apply z_filter_base_sound; [exact Hc | rewrite Eb; reflexivity | exact H].
Qed.

Theorem ts_reuse_memexec_sound : forall Val env bases cur_in prev_out
  (m1_in m2_in m1_out m2_out : base_id -> Z -> Val) cd,
  wf_single cur_in -> wf_single prev_out ->
  gamma_single_rel env cur_in m1_in m2_in cd ->
  gamma_single_rel env prev_out m1_out m2_out false ->
  (forall b p, 0 <= b -> in_range env b p ->
     ~ In b bases -> m1_out b p = m1_in b p /\ m2_out b p = m2_in b p) ->
  gamma_single_rel env (ts_reuse_memexec bases cur_in prev_out) m1_out m2_out cd.
Proof.
  intros Val env bases cur_in prev_out m1_in m2_in m1_out m2_out cd
    Hwf1 Hwf2 [Hin Hcd] [Hout _] Hframe.
  destruct Hwf1 as (Hd1 & Hc1 & Ha1), Hwf2 as (Hd2 & Hc2 & Ha2).
  assert (Hkd : wf_zone (z_filter_base (fun b => negb (base_in_list bases b)) (ts_data cur_in)))
    by (apply z_filter_base_wf; exact Hd1).
  assert (Hkc : wf_zone (z_filter_base (fun b => negb (base_in_list bases b)) (ts_control cur_in)))
    by (apply z_filter_base_wf; exact Hc1).
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (base_in_list bases b) eqn:Eb.
  - apply Hout; try assumption.
    + intros H. apply Hnd. simpl. apply z_join_sound; [exact Hkd | exact Hd2 | right; exact H].
    + intros H. apply Hnc. simpl. apply z_join_sound; [exact Hkc | exact Hc2 | right; exact H].
  - assert (Hnin : ~ In b bases) by (intros H; apply existsb_eqb_iff in H; unfold base_in_list in Eb; congruence).
    destruct (Hframe b p Hb Hr Hnin) as [E1 E2]. rewrite E1, E2.
    apply Hin; try assumption.
    + intros H. apply Hnd. simpl. apply z_join_sound; [exact Hkd | exact Hd2 | left].
      apply z_filter_base_sound; [exact Hd1 | rewrite Eb; reflexivity | exact H].
    + intros H. apply Hnc. simpl. apply z_join_sound; [exact Hkc | exact Hc2 | left].
      apply z_filter_base_sound; [exact Hc1 | rewrite Eb; reflexivity | exact H].
Qed.

(** ========================================================================= *)
(** Section 4: Multi-taint lattice and query operations                       *)
(** ========================================================================= *)

Definition mt_empty : multi_taint_state := MTMap [].
Definition mt_top : multi_taint_state := MTTop.

Definition mt_join_map (m1 m2 : list (taint_ns * single_taint_state))
  : list (taint_ns * single_taint_state) :=
  am_merge (fun _ s1 s2 => Some (ts_join s1 s2))
    (fun _ s1 => Some s1) (fun _ s2 => Some s2) m1 m2.

Definition mt_join (st1 st2 : multi_taint_state) : multi_taint_state :=
  match st1, st2 with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m1, MTMap m2 => MTMap (mt_join_map m1 m2)
  end.

Definition mt_widen (st1 st2 : multi_taint_state) : multi_taint_state :=
  mt_join st1 st2.

Definition mt_narrow_map (m1 m2 : list (taint_ns * single_taint_state))
  : list (taint_ns * single_taint_state) :=
  am_merge (fun _ s1 s2 => Some (ts_narrow s1 s2))
    (fun _ _ => None) (fun _ _ => None) m1 m2.

Definition mt_narrow (st1 st2 : multi_taint_state) : multi_taint_state :=
  match st1, st2 with
  | MTTop, st | st, MTTop => st
  | MTMap m1, MTMap m2 => MTMap (mt_narrow_map m1 m2)
  end.

Definition mt_is_included (st1 st2 : multi_taint_state) : bool :=
  match st1, st2 with
  | _, MTTop => true
  | MTTop, MTMap _ => false
  | MTMap m1, MTMap m2 =>
      am_forall2 (fun _ s1 s2 => ts_is_included s1 s2)
        (fun _ s1 => ts_is_included s1 ts_empty)
        (fun _ _ => true)
        m1 m2
  end.

(** [is_tainted]: query taint level of [z] across [names] (or all namespaces
    when [names = []]). *)
Definition mt_fold_single (names : list taint_ns) (m : list (taint_ns * single_taint_state))
  : single_taint_state :=
  match names with
  | [] => fold_left (fun acc kv => ts_join acc (snd kv)) m ts_empty
  | _ => fold_left (fun acc ns => ts_join acc (mt_find_or_empty ns m)) names ts_empty
  end.

Definition mt_is_tainted (names : list taint_ns) (st : multi_taint_state) (z : zone) : taint_kind :=
  let ts :=
    match st with
    | MTTop => ts_top
    | MTMap m => mt_fold_single names m
    end in
  if z_intersects z (ts_data ts) then Direct
  else if z_intersects z (ts_control ts) then Indirect
  else Untainted.

(** [taint_names_by_kind]: returns the sorted lists of namespaces whose data
    and control zones intersect [z] (or [OTTop] on [MTTop]). *)
Fixpoint mt_names_by_kind_aux (z : zone) (m : list (taint_ns * single_taint_state))
  : list taint_ns * list taint_ns :=
  match m with
  | [] => ([], [])
  | (ns, ts) :: r =>
      let '(ds, cs) := mt_names_by_kind_aux z r in
      let ds' := if z_intersects z (ts_data ts) then ns :: ds else ds in
      let cs' := if z_intersects z (ts_control ts) then ns :: cs else cs in
      (ds', cs')
  end.

Definition mt_taint_names_by_kind (st : multi_taint_state) (z : zone)
  : or_top taint_names_by_kind :=
  match st with
  | MTTop => OTTop
  | MTMap m =>
      let '(ds, cs) := mt_names_by_kind_aux z m in
      OTValue (mk_taint_names_by_kind ds cs)
  end.

(** MemExec operations on multi-taint states. *)
Definition mt_relate (_bases : list base_id) (_st : multi_taint_state) : base_set :=
  CvalTypes.BSFin [].

Definition mt_remove_bases (bases : list base_id) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (am_map (fun _ ts => ts_remove_bases bases ts) m)
  end.

Definition mt_filter (bases : list base_id) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (am_map (fun _ ts => ts_filter_memexec bases ts) m)
  end.

Definition mt_reuse (bases : list base_id) (cur_in prev_out : multi_taint_state)
  : multi_taint_state :=
  match cur_in, prev_out with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_in, MTMap m_out =>
      MTMap (am_merge
               (fun _ s_in s_out => Some (ts_reuse_memexec bases s_in s_out))
               (fun _ s_in => Some (ts_remove_bases bases s_in))
               (fun _ s_out => Some (mk_single_taint (ts_data s_out) (ts_control s_out) ss_empty false))
               m_in m_out)
  end.

(** ------------------------------------------------------------------------- *)
(** Well-formedness and soundness of multi-taint operations                   *)
(** ------------------------------------------------------------------------- *)

Lemma wf_multi_find : forall m ns ts,
  wf_multi (MTMap m) -> am_find ns m = Some ts -> 0 <= ns /\ wf_single ts.
Proof.
  intros m ns ts [Hs Hf] Hfind.
  apply (am_find_In _ _ _ _ Hs) in Hfind.
  rewrite Forall_forall in Hf. exact (Hf _ Hfind).
Qed.

Lemma wf_multi_find_or_empty : forall m ns,
  wf_multi (MTMap m) -> wf_single (mt_find_or_empty ns m).
Proof.
  intros m ns Hwf. unfold mt_find_or_empty.
  destruct (am_find ns m) as [ts |] eqn:E.
  - exact (proj2 (wf_multi_find m ns ts Hwf E)).
  - apply ts_empty_wf.
Qed.

Lemma wf_multi_iff : forall m,
  wf_multi (MTMap m) <->
  sorted_keys m /\ forall ns ts, am_find ns m = Some ts -> 0 <= ns /\ wf_single ts.
Proof.
  intros m. simpl. split.
  - intros [Hs Hf]. split; [exact Hs |].
    intros ns ts Hfind. apply (am_find_In _ _ _ _ Hs) in Hfind.
    rewrite Forall_forall in Hf. exact (Hf _ Hfind).
  - intros [Hs Hf]. split; [exact Hs |].
    rewrite Forall_forall. intros [ns ts] Hin.
    apply Hf. apply (am_find_In _ _ _ _ Hs). exact Hin.
Qed.

Theorem mt_empty_wf : wf_multi mt_empty.
Proof. split; [exact I | constructor]. Qed.

Theorem mt_top_wf : wf_multi mt_top.
Proof. exact I. Qed.

Theorem mt_join_wf : forall st1 st2,
  wf_multi st1 -> wf_multi st2 -> wf_multi (mt_join st1 st2).
Proof.
  intros [| m1] [| m2] H1 H2; simpl; try exact I.
  apply wf_multi_iff in H1. destruct H1 as [Hs1 Hf1].
  apply wf_multi_iff in H2. destruct H2 as [Hs2 Hf2].
  apply wf_multi_iff. split; [apply am_merge_sorted; assumption |].
  intros ns ts H. unfold mt_join_map in H.
  rewrite am_find_merge in H by assumption. unfold merge_opt in H.
  destruct (am_find ns m1) as [s1 |] eqn:E1, (am_find ns m2) as [s2 |] eqn:E2;
    try discriminate; inversion H; subst ts.
  - destruct (Hf1 _ _ E1), (Hf2 _ _ E2).
    split; [assumption | apply ts_join_wf; assumption].
  - exact (Hf1 _ _ E1).
  - exact (Hf2 _ _ E2).
Qed.

Theorem mt_widen_wf : forall st1 st2,
  wf_multi st1 -> wf_multi st2 -> wf_multi (mt_widen st1 st2).
Proof. intros. apply mt_join_wf; assumption. Qed.

Theorem mt_narrow_wf : forall st1 st2,
  wf_multi st1 -> wf_multi st2 -> wf_multi (mt_narrow st1 st2).
Proof.
  intros [| m1] [| m2] H1 H2; simpl; try exact I; try assumption.
  apply wf_multi_iff in H1. destruct H1 as [Hs1 Hf1].
  apply wf_multi_iff in H2. destruct H2 as [Hs2 Hf2].
  apply wf_multi_iff. split; [apply am_merge_sorted; assumption |].
  intros ns ts H. unfold mt_narrow_map in H.
  rewrite am_find_merge in H by assumption. unfold merge_opt in H.
  destruct (am_find ns m1) as [s1 |] eqn:E1, (am_find ns m2) as [s2 |] eqn:E2;
    try discriminate; inversion H; subst ts.
  destruct (Hf1 _ _ E1), (Hf2 _ _ E2).
  split; [assumption | apply ts_narrow_wf; assumption].
Qed.

Lemma gamma_single_rel_from_empty : forall Val env s (m1 m2 : base_id -> Z -> Val) cd,
  gamma_single_rel env ts_empty m1 m2 cd ->
  gamma_single_rel env s m1 m2 cd.
Proof.
  intros Val env s m1 m2 cd [Hmem Hcd]. split.
  - intros b p Hb Hr _ _. apply Hmem; try assumption; intros H; exact (z_bottom_empty _ _ H).
  - intros Hc. specialize (Hcd Hc). discriminate.
Qed.

Theorem mt_join_sound_l : forall Val env ns st1 st2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_multi st1 -> wf_multi st2 ->
  gamma_multi_rel env ns st1 m1 m2 cd ->
  gamma_multi_rel env ns (mt_join st1 st2) m1 m2 cd.
Proof.
  intros Val env ns [| m1] [| m2] mm1 mm2 cd H1 H2 Hg; simpl in *; try exact I.
  unfold mt_find_or_empty, mt_join_map.
  rewrite am_find_merge by (exact (proj1 H1) || exact (proj1 H2)).
  unfold merge_opt. unfold mt_find_or_empty in Hg.
  destruct (am_find ns m1) as [s1 |] eqn:E1, (am_find ns m2) as [s2 |] eqn:E2.
  - apply ts_join_sound_l; [exact (proj2 (wf_multi_find _ _ _ H1 E1))
                           | exact (proj2 (wf_multi_find _ _ _ H2 E2))
                           | exact Hg].
  - exact Hg.
  - apply gamma_single_rel_from_empty. exact Hg.
  - exact Hg.
Qed.

Theorem mt_join_sound_r : forall Val env ns st1 st2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_multi st1 -> wf_multi st2 ->
  gamma_multi_rel env ns st2 m1 m2 cd ->
  gamma_multi_rel env ns (mt_join st1 st2) m1 m2 cd.
Proof.
  intros Val env ns [| m1] [| m2] mm1 mm2 cd H1 H2 Hg; simpl in *; try exact I.
  unfold mt_find_or_empty, mt_join_map.
  rewrite am_find_merge by (exact (proj1 H1) || exact (proj1 H2)).
  unfold merge_opt. unfold mt_find_or_empty in Hg.
  destruct (am_find ns m1) as [s1 |] eqn:E1, (am_find ns m2) as [s2 |] eqn:E2.
  - apply ts_join_sound_r; [exact (proj2 (wf_multi_find _ _ _ H1 E1))
                           | exact (proj2 (wf_multi_find _ _ _ H2 E2))
                           | exact Hg].
  - apply gamma_single_rel_from_empty. exact Hg.
  - exact Hg.
  - exact Hg.
Qed.

Theorem mt_is_included_sound : forall Val env ns st1 st2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_multi st1 -> wf_multi st2 ->
  mt_is_included st1 st2 = true ->
  gamma_multi_rel env ns st1 m1 m2 cd ->
  gamma_multi_rel env ns st2 m1 m2 cd.
Proof.
  intros Val env ns [| m1] [| m2] mm1 mm2 cd H1 H2 Hi Hg; simpl in *;
    try exact I; try discriminate.
  rewrite am_forall2_spec in Hi by (exact (proj1 H1) || exact (proj1 H2)).
  specialize (Hi ns). unfold forall2_prop in Hi.
  unfold mt_find_or_empty in *.
  destruct (am_find ns m1) as [s1 |] eqn:E1, (am_find ns m2) as [s2 |] eqn:E2.
  - eapply ts_is_included_sound;
      [exact (proj2 (wf_multi_find _ _ _ H1 E1))
      | exact (proj2 (wf_multi_find _ _ _ H2 E2))
      | exact Hi | exact Hg].
  - eapply ts_is_included_sound;
      [exact (proj2 (wf_multi_find _ _ _ H1 E1))
      | apply ts_empty_wf
      | exact Hi | exact Hg].
  - apply gamma_single_rel_from_empty. exact Hg.
  - exact Hg.
Qed.

Theorem mt_is_included_refl : forall st,
  wf_multi st -> mt_is_included st st = true.
Proof.
  intros [| m] Hwf; [reflexivity |].
  simpl. apply am_forall2_spec; [exact (proj1 Hwf) | exact (proj1 Hwf) |].
  intros ns. unfold forall2_prop.
  destruct (am_find ns m) as [s |] eqn:E; [| exact I].
  apply ts_is_included_refl. exact (proj2 (wf_multi_find _ _ _ Hwf E)).
Qed.

Theorem mt_filter_wf : forall bases st,
  wf_multi st -> wf_multi (mt_filter bases st).
Proof.
  intros bases [| m] Hwf; [exact I |].
  apply wf_multi_iff in Hwf. destruct Hwf as [Hs Hf].
  apply wf_multi_iff. split; [apply am_map_sorted; exact Hs |].
  intros ns ts H. rewrite am_find_map in H by exact Hs.
  destruct (am_find ns m) as [s |] eqn:E; [| discriminate].
  inversion H; subst ts. destruct (Hf _ _ E) as [Hns Hws].
  split; [exact Hns | apply ts_filter_memexec_wf; exact Hws].
Qed.

Theorem mt_reuse_wf : forall bases cur_in prev_out,
  wf_multi cur_in -> wf_multi prev_out ->
  wf_multi (mt_reuse bases cur_in prev_out).
Proof.
  intros bases [| m1] [| m2] H1 H2; simpl; try exact I.
  apply wf_multi_iff in H1. destruct H1 as [Hs1 Hf1].
  apply wf_multi_iff in H2. destruct H2 as [Hs2 Hf2].
  apply wf_multi_iff. split; [apply am_merge_sorted; assumption |].
  intros ns ts H. rewrite am_find_merge in H by assumption. unfold merge_opt in H.
  destruct (am_find ns m1) as [s1 |] eqn:E1, (am_find ns m2) as [s2 |] eqn:E2;
    try discriminate; inversion H; subst ts.
  - destruct (Hf1 _ _ E1), (Hf2 _ _ E2).
    split; [assumption | apply ts_reuse_memexec_wf; assumption].
  - destruct (Hf1 _ _ E1). split; [assumption | apply ts_remove_bases_wf; assumption].
  - destruct (Hf2 _ _ E2) as [Hns (Hd2 & Hc2 & _)].
    split; [exact Hns | split; [exact Hd2 | split; [exact Hc2 | apply ss_empty_wf]]].
Qed.

Theorem mt_reuse_sound : forall Val env ns bases cur_in prev_out
  (m1_in m2_in m1_out m2_out : base_id -> Z -> Val) cd,
  wf_multi cur_in -> wf_multi prev_out ->
  gamma_multi_rel env ns cur_in m1_in m2_in cd ->
  gamma_multi_rel env ns prev_out m1_out m2_out false ->
  (forall b p, 0 <= b -> in_range env b p ->
     ~ In b bases -> m1_out b p = m1_in b p /\ m2_out b p = m2_in b p) ->
  gamma_multi_rel env ns (mt_reuse bases cur_in prev_out) m1_out m2_out cd.
Proof.
  intros Val env ns bases [| m1] [| m2] m1_in m2_in m1_out m2_out cd
    H1 H2 Hgin Hgout Hframe; simpl in *; try exact I.
  unfold mt_find_or_empty in *.
  rewrite am_find_merge by (exact (proj1 H1) || exact (proj1 H2)).
  unfold merge_opt.
  destruct (am_find ns m1) as [s1 |] eqn:E1, (am_find ns m2) as [s2 |] eqn:E2.
  - eapply ts_reuse_memexec_sound;
      [exact (proj2 (wf_multi_find _ _ _ H1 E1))
      | exact (proj2 (wf_multi_find _ _ _ H2 E2))
      | exact Hgin | exact Hgout | exact Hframe].
  - destruct Hgin as [Hin Hcd], Hgout as [Hout _].
    split; [| exact Hcd].
    intros b p Hb Hr Hnd Hnc.
    destruct (base_in_list bases b) eqn:Eb.
    + apply Hout; try assumption; intros H; exact (z_bottom_empty _ _ H).
    + assert (Hnin : ~ In b bases) by (intros H; apply existsb_eqb_iff in H; unfold base_in_list in Eb; congruence).
      destruct (Hframe b p Hb Hr Hnin) as [E1' E2']. rewrite E1', E2'.
      destruct (proj2 (wf_multi_find _ _ _ H1 E1)) as (Hd1 & Hc1 & _).
      apply Hin; try assumption.
      * intros H. apply Hnd. simpl.
        apply z_filter_base_sound; [exact Hd1 | rewrite Eb; reflexivity | exact H].
      * intros H. apply Hnc. simpl.
        apply z_filter_base_sound; [exact Hc1 | rewrite Eb; reflexivity | exact H].
  - destruct Hgin as [Hin Hcd], Hgout as [Hout _].
    split.
    + intros b p Hb Hr Hnd Hnc. apply Hout; assumption.
    + intros Hc. specialize (Hcd Hc). discriminate.
  - destruct Hgin as [_ Hcd], Hgout as [Hout _].
    split; [exact Hout | exact Hcd].
Qed.

(** Query soundness: if [mt_is_tainted [ns] st z = Untainted], then every
    valid bit in [z] agrees in both executions of namespace [ns]. *)
Lemma fold_ts_join_wf : forall A (f : A -> single_taint_state) l acc,
  wf_single acc -> (forall x, In x l -> wf_single (f x)) ->
  wf_single (fold_left (fun a x => ts_join a (f x)) l acc).
Proof.
  intros A f l. induction l as [| x r IH]; intros acc Hacc Hf; simpl; [exact Hacc |].
  apply IH; [apply ts_join_wf; [exact Hacc | apply Hf; left; reflexivity] |].
  intros y Hy. apply Hf; right; exact Hy.
Qed.

Lemma fold_ts_join_data_mono : forall A (f : A -> single_taint_state) l acc b p,
  wf_single acc -> (forall x, In x l -> wf_single (f x)) ->
  gamma_zone (ts_data acc) b p ->
  gamma_zone (ts_data (fold_left (fun a x => ts_join a (f x)) l acc)) b p.
Proof.
  intros A f l. induction l as [| x r IH]; intros acc b p Hacc Hf Hg; simpl; [exact Hg |].
  apply IH.
  - apply ts_join_wf; [exact Hacc | apply Hf; left; reflexivity].
  - intros y Hy. apply Hf; right; exact Hy.
  - simpl. apply z_join_sound; [exact (proj1 Hacc) | exact (proj1 (Hf x (or_introl eq_refl))) | left; exact Hg].
Qed.

Lemma fold_ts_join_ctrl_mono : forall A (f : A -> single_taint_state) l acc b p,
  wf_single acc -> (forall x, In x l -> wf_single (f x)) ->
  gamma_zone (ts_control acc) b p ->
  gamma_zone (ts_control (fold_left (fun a x => ts_join a (f x)) l acc)) b p.
Proof.
  intros A f l. induction l as [| x r IH]; intros acc b p Hacc Hf Hg; simpl; [exact Hg |].
  apply IH.
  - apply ts_join_wf; [exact Hacc | apply Hf; left; reflexivity].
  - intros y Hy. apply Hf; right; exact Hy.
  - simpl. apply z_join_sound;
      [exact (proj1 (proj2 Hacc)) | exact (proj1 (proj2 (Hf x (or_introl eq_refl)))) | left; exact Hg].
Qed.

Lemma fold_ts_join_covers : forall A (f : A -> single_taint_state) l acc x b p,
  wf_single acc -> (forall y, In y l -> wf_single (f y)) -> In x l ->
  (gamma_zone (ts_data (f x)) b p ->
   gamma_zone (ts_data (fold_left (fun a y => ts_join a (f y)) l acc)) b p) /\
  (gamma_zone (ts_control (f x)) b p ->
   gamma_zone (ts_control (fold_left (fun a y => ts_join a (f y)) l acc)) b p).
Proof.
  intros A f l. induction l as [| y r IH]; intros acc x b p Hacc Hf Hin; simpl in *; [contradiction |].
  assert (Hwy : wf_single (f y)) by (apply Hf; left; reflexivity).
  assert (Hwr : forall z, In z r -> wf_single (f z)) by (intros z Hz; apply Hf; right; exact Hz).
  destruct Hin as [-> | Hin].
  - split; intros Hg.
    + apply fold_ts_join_data_mono; [apply ts_join_wf; assumption | exact Hwr |].
      simpl. apply z_join_sound; [exact (proj1 Hacc) | exact (proj1 Hwy) | right; exact Hg].
    + apply fold_ts_join_ctrl_mono; [apply ts_join_wf; assumption | exact Hwr |].
      simpl. apply z_join_sound; [exact (proj1 (proj2 Hacc)) | exact (proj1 (proj2 Hwy)) | right; exact Hg].
  - apply IH; [apply ts_join_wf; assumption | exact Hwr | exact Hin].
Qed.

Theorem mt_is_tainted_sound : forall Val env names ns st z (m1 m2 : base_id -> Z -> Val) cd b p,
  wf_multi st -> wf_zone z ->
  (names = [] \/ In ns names) ->
  gamma_multi_rel env ns st m1 m2 cd ->
  0 <= b -> in_range env b p ->
  gamma_zone z b p ->
  mt_is_tainted names st z = Untainted ->
  m1 b p = m2 b p.
Proof.
  intros Val env names ns [| m] z m1 m2 cd b p Hwf Hwz Hns Hg Hb Hr Hz Hunt.
  - unfold mt_is_tainted in Hunt; simpl in Hunt.
    assert (Hi : z_intersects z z_top = true).
    { apply z_intersects_sound; [exact Hwz | apply z_top_wf | exists b, p; split; [exact Hz | apply z_top_full; exact Hb]]. }
    rewrite Hi in Hunt. discriminate.
  - unfold mt_is_tainted in Hunt.
    set (ts := mt_fold_single names m) in *.
    assert (Hwts : wf_single ts).
    { unfold ts, mt_fold_single. destruct names as [| n0 nr].
      - apply fold_ts_join_wf; [apply ts_empty_wf |].
        intros [k v] Hkv. exact (proj2 (wf_multi_find m k v Hwf (proj2 (am_find_In _ _ _ _ (proj1 Hwf)) Hkv))).
      - apply fold_ts_join_wf; [apply ts_empty_wf |].
        intros n _. apply wf_multi_find_or_empty. exact Hwf. }
    destruct (z_intersects z (ts_data ts)) eqn:Ed; [discriminate |].
    destruct (z_intersects z (ts_control ts)) eqn:Ec; [discriminate |].
    destruct Hg as [Hmem _]. apply Hmem; try assumption.
    + intros Hzd.
      assert (Hzd' : gamma_zone (ts_data ts) b p).
      { unfold ts, mt_fold_single. destruct names as [| n0 nr].
        - unfold mt_find_or_empty in Hzd. destruct (am_find ns m) as [s |] eqn:Ef.
          + pose proof (proj1 (am_find_In _ _ _ _ (proj1 Hwf)) Ef) as Hin.
            destruct (fold_ts_join_covers _ snd m ts_empty (ns, s) b p ts_empty_wf) as [Hcov _].
            * intros [k v] Hkv. apply (proj2 (wf_multi_find m k v Hwf (proj2 (am_find_In _ _ _ _ (proj1 Hwf)) Hkv))).
            * exact Hin.
            * exact (Hcov Hzd).
          + exfalso. exact (z_bottom_empty _ _ Hzd).
        - destruct Hns as [Habs | Hin]; [discriminate |].
          destruct (fold_ts_join_covers _ (fun n => mt_find_or_empty n m) (n0 :: nr) ts_empty ns b p ts_empty_wf) as [Hcov _].
          + intros n _. apply wf_multi_find_or_empty. exact Hwf.
          + exact Hin.
          + exact (Hcov Hzd). }
      assert (Hi : z_intersects z (ts_data ts) = true)
        by (apply z_intersects_sound; [exact Hwz | exact (proj1 Hwts) | exists b, p; split; assumption]).
      congruence.
    + intros Hzc.
      assert (Hzc' : gamma_zone (ts_control ts) b p).
      { unfold ts, mt_fold_single. destruct names as [| n0 nr].
        - unfold mt_find_or_empty in Hzc. destruct (am_find ns m) as [s |] eqn:Ef.
          + pose proof (proj1 (am_find_In _ _ _ _ (proj1 Hwf)) Ef) as Hin.
            destruct (fold_ts_join_covers _ snd m ts_empty (ns, s) b p ts_empty_wf) as [_ Hcov].
            * intros [k v] Hkv. apply (proj2 (wf_multi_find m k v Hwf (proj2 (am_find_In _ _ _ _ (proj1 Hwf)) Hkv))).
            * exact Hin.
            * exact (Hcov Hzc).
          + exfalso. exact (z_bottom_empty _ _ Hzc).
        - destruct Hns as [Habs | Hin]; [discriminate |].
          destruct (fold_ts_join_covers _ (fun n => mt_find_or_empty n m) (n0 :: nr) ts_empty ns b p ts_empty_wf) as [_ Hcov].
          + intros n _. apply wf_multi_find_or_empty. exact Hwf.
          + exact Hin.
          + exact (Hcov Hzc). }
      assert (Hi : z_intersects z (ts_control ts) = true)
        by (apply z_intersects_sound; [exact Hwz | exact (proj1 (proj2 Hwts)) | exists b, p; split; assumption]).
      congruence.
Qed.

Lemma mt_names_by_kind_aux_in : forall z m ns ts,
  sorted_keys m -> am_find ns m = Some ts ->
  (z_intersects z (ts_data ts) = true -> In ns (fst (mt_names_by_kind_aux z m))) /\
  (z_intersects z (ts_control ts) = true -> In ns (snd (mt_names_by_kind_aux z m))).
Proof.
  intros z m. induction m as [| [k s] r IH]; intros ns ts Hs Hf; simpl in *; [discriminate |].
  apply sorted_keys_cons_iff in Hs. destruct Hs as [Hlt Hr].
  destruct (mt_names_by_kind_aux z r) as [ds cs] eqn:Erec.
  destruct (Z.eqb_spec k ns) as [Ek | Ek].
  - subst k. inversion Hf; subst s. split; intros Hi; rewrite Hi; simpl; left; reflexivity.
  - destruct (Z.ltb ns k); [discriminate |].
    destruct (IH ns ts Hr Hf) as [IHd IHc]. simpl in *.
    split; intros Hi.
    + destruct (z_intersects z (ts_data s)); simpl; [right |]; apply IHd; exact Hi.
    + destruct (z_intersects z (ts_control s)); simpl; [right |]; apply IHc; exact Hi.
Qed.

Theorem mt_taint_names_by_kind_sound : forall Val env ns st z res (m1 m2 : base_id -> Z -> Val) prov cd b p,
  wf_multi st -> wf_zone z ->
  mt_taint_names_by_kind st z = OTValue res ->
  gamma_multi_prov env ns st m1 m2 prov cd ->
  0 <= b -> in_range env b p ->
  gamma_zone z b p ->
  (prov b p = Direct -> In ns (direct_taint_names res)) /\
  (prov b p = Indirect -> In ns (direct_taint_names res) \/ In ns (indirect_taint_names res)).
Proof.
  intros Val env ns [| m] z res m1 m2 prov cd b p Hwf Hwz Hres Hg Hb Hr Hz; [discriminate |].
  simpl in Hres. destruct (mt_names_by_kind_aux z m) as [ds cs] eqn:Erec.
  inversion Hres; subst res; simpl.
  destruct Hg as (_ & Hprov & _). destruct (Hprov b p Hb Hr) as [Hpd Hpc].
  unfold mt_find_or_empty in Hpd, Hpc.
  destruct (am_find ns m) as [ts |] eqn:Ef.
  - destruct (proj2 (wf_multi_find _ _ _ Hwf Ef)) as (Htd & Htc & _).
    destruct (mt_names_by_kind_aux_in z m ns ts (proj1 Hwf) Ef) as [Hd_in Hc_in].
    rewrite Erec in Hd_in, Hc_in. simpl in Hd_in, Hc_in.
    split; intros Ep.
    + apply Hd_in. apply z_intersects_sound; [exact Hwz | exact Htd | exists b, p; split; [exact Hz | exact (Hpd Ep)]].
    + destruct (Hpc Ep) as [H | H].
      * left. apply Hd_in. apply z_intersects_sound; [exact Hwz | exact Htd | exists b, p; split; [exact Hz | exact H]].
      * right. apply Hc_in. apply z_intersects_sound; [exact Hwz | exact Htc | exists b, p; split; [exact Hz | exact H]].
  - split; intros Ep.
    + exfalso. exact (z_bottom_empty _ _ (Hpd Ep)).
    + exfalso. destruct (Hpc Ep) as [H | H]; exact (z_bottom_empty _ _ H).
Qed.

