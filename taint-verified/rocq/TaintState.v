(** * TaintState: verified lattice and state operations of [Taint_core].

    Formalizes Frama-C 34.0~beta [LatticeSingleTaint], [LatticeMultiTaint],
    query operations ([is_tainted], [taint_names_by_kind]), strong vs weak
    zone taint updates, and MemExec [relate] / [filter] / [reuse], backed by
    [HptmapVerified] canonical Patricia trees ([TaintZone.tzone], [HptSet.pset],
    and [HptTree.ptree single_taint_state]) with parametric O(1) subtree
    sharing via [taint_hc_hooks].

    Proves well-formedness and relational two-execution non-interference
    soundness for every operation, with zero [Admitted] and zero axioms. *)

From Stdlib Require Import ZArith List Bool Lia.
From HptmapVerified Require Import
  HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From TaintVerified Require Import TaintTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Single-taint lattice operations (pure & hash-consed [_hc])     *)
(** ========================================================================= *)

Definition ts_top : single_taint_state :=
  mk_single_taint tz_top tz_top ss_empty true.

Definition ts_join_hc (h : taint_hc_hooks) (t1 t2 : single_taint_state)
  : single_taint_state :=
  if thc_val_eq_ts h t1 t2 then t1
  else
    mk_single_taint
      (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data t1) (ts_data t2))
      (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control t1) (ts_control t2))
      (ss_union_hc (thc_intern_ss h) (thc_fast_eq_ss h) (ts_assumes t1) (ts_assumes t2))
      (ts_tainted_call t1 || ts_tainted_call t2).

Definition ts_join (t1 t2 : single_taint_state) : single_taint_state :=
  mk_single_taint
    (tz_join (ts_data t1) (ts_data t2))
    (tz_join (ts_control t1) (ts_control t2))
    (ss_union (ts_assumes t1) (ts_assumes t2))
    (ts_tainted_call t1 || ts_tainted_call t2).

Definition ts_widen_hc (h : taint_hc_hooks) (t1 t2 : single_taint_state)
  : single_taint_state :=
  ts_join_hc h t1 t2.

Definition ts_widen (t1 t2 : single_taint_state) : single_taint_state :=
  ts_join t1 t2.

Definition ts_narrow_hc (h : taint_hc_hooks) (t1 t2 : single_taint_state)
  : single_taint_state :=
  if thc_val_eq_ts h t1 t2 then t1
  else
    mk_single_taint
      (tz_narrow_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data t1) (ts_data t2))
      (tz_narrow_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control t1) (ts_control t2))
      (ss_inter_hc (thc_intern_ss h) (thc_fast_eq_ss h) (ts_assumes t1) (ts_assumes t2))
      (ts_tainted_call t1 && ts_tainted_call t2).

Definition ts_narrow (t1 t2 : single_taint_state) : single_taint_state :=
  mk_single_taint
    (tz_narrow (ts_data t1) (ts_data t2))
    (tz_narrow (ts_control t1) (ts_control t2))
    (ss_inter (ts_assumes t1) (ts_assumes t2))
    (ts_tainted_call t1 && ts_tainted_call t2).

Definition ts_is_included_hc (h : taint_hc_hooks) (t1 t2 : single_taint_state) : bool :=
  if thc_val_eq_ts h t1 t2 then true
  else
    tz_is_included_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data t1) (ts_data t2) &&
    tz_is_included_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control t1) (ts_control t2) &&
    (ts_tainted_call t2 ||
     (negb (ts_tainted_call t1) && ss_included_hc (thc_fast_eq_ss h) (ts_assumes t1) (ts_assumes t2))).

Definition ts_is_included (t1 t2 : single_taint_state) : bool :=
  tz_is_included (ts_data t1) (ts_data t2) &&
  tz_is_included (ts_control t1) (ts_control t2) &&
  (ts_tainted_call t2 ||
   (negb (ts_tainted_call t1) && ss_included (ts_assumes t1) (ts_assumes t2))).

Definition ts_intersects_hc (h : taint_hc_hooks) (t : single_taint_state) (z : tzone) : bool :=
  tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data t) z ||
  tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control t) z.

Definition ts_intersects (t : single_taint_state) (z : tzone) : bool :=
  tz_intersects (ts_data t) z || tz_intersects (ts_control t) z.

Definition ts_is_empty (t : single_taint_state) : bool :=
  tz_is_bottom (ts_data t) &&
  tz_is_bottom (ts_control t) &&
  ss_is_empty (ts_assumes t) &&
  negb (ts_tainted_call t).

(** Idempotence of [tz_join]/[tz_narrow]/[ss_union]/[ss_inter] on canonical
    well-formed objects (needed to justify [thc_val_eq_ts] short-circuit). *)
Lemma bs_union_idem : forall bs, wf_bs bs -> bs_union bs bs = bs.
Proof.
  intros [| l] Hwf; [reflexivity |].
  simpl. f_equal. apply wf_bs_fin_iff in Hwf as [Hs _].
  assert (Hext : forall l1 l2,
            CvalTypes.sorted_strict l1 -> CvalTypes.sorted_strict l2 ->
            (forall x, In x l1 <-> In x l2) -> l1 = l2).
  { assert (Hlt_all : forall a b r, a < b -> CvalTypes.sorted_strict (b :: r) ->
                                    forall x, In x (b :: r) -> a < x).
    { intros a b r; revert b. induction r as [| c r' IHr]; intros b Hab Hs0 x Hx.
      - destruct Hx as [<- | []]; lia.
      - destruct Hx as [<- | Hx]; [lia |]. destruct Hs0 as [Hbc Hr'].
        apply (IHr c); [lia | exact Hr' | exact Hx]. }
    induction l1 as [| x1 r1 IH]; intros [| x2 r2] H1 H2 Heq.
    - reflexivity.
    - exfalso. pose proof (proj2 (Heq x2) (or_introl eq_refl)) as [].
    - exfalso. pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [].
    - assert (Hx : x1 = x2).
      { destruct r1 as [| y1 r1'], r2 as [| y2 r2'].
        - pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [-> | []]; reflexivity.
        - pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [-> | H]; [reflexivity |].
          destruct H2 as [Hx2y2 Hr2'].
          pose proof (Hlt_all x2 y2 r2' Hx2y2 Hr2' x1 H).
          pose proof (proj2 (Heq x2) (or_introl eq_refl)) as [<- | []]; lia.
        - pose proof (proj2 (Heq x2) (or_introl eq_refl)) as [<- | H]; [reflexivity |].
          destruct H1 as [Hx1y1 Hr1'].
          pose proof (Hlt_all x1 y1 r1' Hx1y1 Hr1' x2 H).
          pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [-> | []]; lia.
        - destruct H1 as [Hx1y1 Hr1'], H2 as [Hx2y2 Hr2'].
          pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [-> | H12]; [reflexivity |].
          pose proof (proj2 (Heq x2) (or_introl eq_refl)) as [<- | H21]; [reflexivity |].
          pose proof (Hlt_all x2 y2 r2' Hx2y2 Hr2' x1 H12).
          pose proof (Hlt_all x1 y1 r1' Hx1y1 Hr1' x2 H21). lia. }
      subst x2. f_equal.
      destruct r1 as [| y1 r1'], r2 as [| y2 r2']; try reflexivity.
      + exfalso. destruct H2 as [Hx1y2 Hr2'].
        pose proof (proj2 (Heq y2) (or_intror (or_introl eq_refl))) as [-> | []]; lia.
      + exfalso. destruct H1 as [Hx1y1 Hr1'].
        pose proof (proj1 (Heq y1) (or_intror (or_introl eq_refl))) as [-> | []]; lia.
      + destruct H1 as [Hx1y1 Hr1'], H2 as [Hx1y2 Hr2'].
        apply IH; [exact Hr1' | exact Hr2' |].
        intro z. split; intro Hz.
        * pose proof (Hlt_all x1 y1 r1' Hx1y1 Hr1' z Hz).
          pose proof (proj1 (Heq z) (or_intror Hz)) as [-> | Hz']; [lia | exact Hz'].
        * pose proof (Hlt_all x1 y2 r2' Hx1y2 Hr2' z Hz).
          pose proof (proj2 (Heq z) (or_intror Hz)) as [-> | Hz']; [lia | exact Hz']. }
  apply Hext; [apply ls_union_sorted; exact Hs | exact Hs |].
  intro x. rewrite ls_union_in by exact Hs. tauto.
Qed.

Lemma bs_inter_idem : forall bs, wf_bs bs -> bs_inter bs bs = bs.
Proof.
  intros [| l] Hwf; [reflexivity |].
  simpl. f_equal. apply wf_bs_fin_iff in Hwf as [Hs _].
  assert (Hext : forall l1 l2,
            CvalTypes.sorted_strict l1 -> CvalTypes.sorted_strict l2 ->
            (forall x, In x l1 <-> In x l2) -> l1 = l2).
  { assert (Hlt_all : forall a b r, a < b -> CvalTypes.sorted_strict (b :: r) ->
                                    forall x, In x (b :: r) -> a < x).
    { intros a b r; revert b. induction r as [| c r' IHr]; intros b Hab Hs0 x Hx.
      - destruct Hx as [<- | []]; lia.
      - destruct Hx as [<- | Hx]; [lia |]. destruct Hs0 as [Hbc Hr'].
        apply (IHr c); [lia | exact Hr' | exact Hx]. }
    induction l1 as [| x1 r1 IH]; intros [| x2 r2] H1 H2 Heq.
    - reflexivity.
    - exfalso. pose proof (proj2 (Heq x2) (or_introl eq_refl)) as [].
    - exfalso. pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [].
    - assert (Hx : x1 = x2).
      { destruct r1 as [| y1 r1'], r2 as [| y2 r2'].
        - pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [-> | []]; reflexivity.
        - pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [-> | H]; [reflexivity |].
          destruct H2 as [Hx2y2 Hr2']. pose proof (Hlt_all x2 y2 r2' Hx2y2 Hr2' x1 H).
          pose proof (proj2 (Heq x2) (or_introl eq_refl)) as [<- | []]; lia.
        - pose proof (proj2 (Heq x2) (or_introl eq_refl)) as [<- | H]; [reflexivity |].
          destruct H1 as [Hx1y1 Hr1']. pose proof (Hlt_all x1 y1 r1' Hx1y1 Hr1' x2 H).
          pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [-> | []]; lia.
        - destruct H1 as [Hx1y1 Hr1'], H2 as [Hx2y2 Hr2'].
          pose proof (proj1 (Heq x1) (or_introl eq_refl)) as [-> | H12]; [reflexivity |].
          pose proof (proj2 (Heq x2) (or_introl eq_refl)) as [<- | H21]; [reflexivity |].
          pose proof (Hlt_all x2 y2 r2' Hx2y2 Hr2' x1 H12).
          pose proof (Hlt_all x1 y1 r1' Hx1y1 Hr1' x2 H21). lia. }
      subst x2. f_equal.
      destruct r1 as [| y1 r1'], r2 as [| y2 r2']; try reflexivity.
      + exfalso. destruct H2 as [Hx1y2 Hr2'].
        pose proof (proj2 (Heq y2) (or_intror (or_introl eq_refl))) as [-> | []]; lia.
      + exfalso. destruct H1 as [Hx1y1 Hr1'].
        pose proof (proj1 (Heq y1) (or_intror (or_introl eq_refl))) as [-> | []]; lia.
      + destruct H1 as [Hx1y1 Hr1'], H2 as [Hx1y2 Hr2'].
        apply IH; [exact Hr1' | exact Hr2' |].
        intro z. split; intro Hz.
        * pose proof (Hlt_all x1 y1 r1' Hx1y1 Hr1' z Hz).
          pose proof (proj1 (Heq z) (or_intror Hz)) as [-> | Hz']; [lia | exact Hz'].
        * pose proof (Hlt_all x1 y2 r2' Hx1y2 Hr2' z Hz).
          pose proof (proj2 (Heq z) (or_intror Hz)) as [-> | Hz']; [lia | exact Hz']. }
  apply Hext; [apply ls_inter_sorted; exact Hs | exact Hs |].
  intro x. rewrite ls_inter_in by exact Hs. tauto.
Qed.

Lemma tz_join_idem : forall z, wf_tzone z -> tz_join z z = z.
Proof.
  intros [bs o | m] Hwf; simpl.
  - rewrite bs_union_idem by exact Hwf. reflexivity.
  - destruct Hwf as [Hm _]. f_equal.
    assert (Hidem : forall (_ : Z) s, itv_join_op s s = s)
      by (intros _ s; unfold itv_join_op; rewrite itv_eqb_refl; reflexivity).
    destruct (pt_join_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
                (fun _ s1 s2 => itv_join_op s1 s2)
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hidem m m Hm Hm) as [Hw Hf].
    apply wf_ptree_canonical; [exact Hw | exact Hm |].
    intro k. rewrite Hf. destruct (pt_find k m) as [s |]; [rewrite (Hidem k s) |]; reflexivity.
Qed.

Lemma tz_narrow_idem : forall z, wf_tzone z -> tz_narrow z z = z.
Proof.
  intros [bs o | m] Hwf; simpl.
  - rewrite bs_inter_idem by exact Hwf. reflexivity.
  - destruct Hwf as [Hm _]. f_equal.
    assert (Hidem : forall (_ : Z) s, itv_narrow_op s s = Some s)
      by (intros _ s; unfold itv_narrow_op; rewrite itv_eqb_refl; reflexivity).
    destruct (pt_inter_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
                (fun _ s1 s2 => itv_narrow_op s1 s2)
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hidem m m Hm Hm) as [Hw Hf].
    apply wf_ptree_canonical; [exact Hw | exact Hm |].
    intro k. rewrite Hf. destruct (pt_find k m) as [s |]; [rewrite (Hidem k s) |]; reflexivity.
Qed.

Lemma ss_union_idem : forall s, wf_stmt_set s -> ss_union s s = s.
Proof.
  intros s Hwf. apply wf_pset_canonical; [apply ss_union_wf; exact Hwf | exact Hwf |].
  intro k. apply eq_true_iff_eq. rewrite ss_union_in by exact Hwf. tauto.
Qed.

Lemma ss_inter_idem : forall s, wf_stmt_set s -> ss_inter s s = s.
Proof.
  intros s Hwf. apply wf_pset_canonical; [apply ss_inter_wf; exact Hwf | exact Hwf |].
  intro k. apply eq_true_iff_eq. rewrite ss_inter_in by exact Hwf. tauto.
Qed.

Lemma ts_join_idem : forall t, wf_single t -> ts_join t t = t.
Proof.
  intros [d c a tc] (Hd & Hc & Ha); unfold ts_join; simpl in *.
  rewrite (tz_join_idem d Hd), (tz_join_idem c Hc), (ss_union_idem a Ha).
  destruct tc; reflexivity.
Qed.

Lemma ts_narrow_idem : forall t, wf_single t -> ts_narrow t t = t.
Proof.
  intros [d c a tc] (Hd & Hc & Ha); unfold ts_narrow; simpl in *.
  rewrite (tz_narrow_idem d Hd), (tz_narrow_idem c Hc), (ss_inter_idem a Ha).
  destruct tc; reflexivity.
Qed.

Theorem ts_join_hc_eq : forall h t1 t2,
  wf_taint_hc_hooks h -> wf_single t1 -> wf_single t2 ->
  ts_join_hc h t1 t2 = ts_join t1 t2.
Proof.
  intros h t1 t2 (Hiz & Hfz & Hvi & His & Hfs & Him & Hfm & Hvt) H1 H2.
  unfold ts_join_hc. destruct (thc_val_eq_ts h t1 t2) eqn:Ev.
  - apply Hvt in Ev. subst t2. symmetry. apply ts_join_idem. exact H1.
  - destruct H1 as (Hd1 & Hc1 & Ha1), H2 as (Hd2 & Hc2 & Ha2).
    unfold ts_join.
    rewrite !tz_join_hc_eq by assumption.
    rewrite ss_union_hc_eq by assumption. reflexivity.
Qed.

Theorem ts_narrow_hc_eq : forall h t1 t2,
  wf_taint_hc_hooks h -> wf_single t1 -> wf_single t2 ->
  ts_narrow_hc h t1 t2 = ts_narrow t1 t2.
Proof.
  intros h t1 t2 (Hiz & Hfz & Hvi & His & Hfs & Him & Hfm & Hvt) H1 H2.
  unfold ts_narrow_hc. destruct (thc_val_eq_ts h t1 t2) eqn:Ev.
  - apply Hvt in Ev. subst t2. symmetry. apply ts_narrow_idem. exact H1.
  - destruct H1 as (Hd1 & Hc1 & Ha1), H2 as (Hd2 & Hc2 & Ha2).
    unfold ts_narrow.
    rewrite !tz_narrow_hc_eq by assumption.
    rewrite ss_inter_hc_eq by assumption. reflexivity.
Qed.

Theorem ts_intersects_hc_eq : forall h t z,
  wf_taint_hc_hooks h -> wf_single t -> wf_tzone z ->
  ts_intersects_hc h t z = ts_intersects t z.
Proof.
  intros h t z (_ & Hfz & Hvi & _) (Hd & Hc & _) Hz.
  unfold ts_intersects_hc, ts_intersects.
  rewrite !tz_intersects_hc_eq by assumption. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** Well-formedness of single-taint operations                                *)
(** ------------------------------------------------------------------------- *)

Theorem ts_empty_wf : wf_single ts_empty.
Proof. split; [apply tz_bottom_wf | split; [apply tz_bottom_wf | apply ss_empty_wf]]. Qed.

Theorem ts_top_wf : wf_single ts_top.
Proof. split; [apply tz_top_wf | split; [apply tz_top_wf | apply ss_empty_wf]]. Qed.

Theorem ts_join_wf : forall t1 t2,
  wf_single t1 -> wf_single t2 -> wf_single (ts_join t1 t2).
Proof.
  intros t1 t2 (Hd1 & Hc1 & Ha1) (Hd2 & Hc2 & Ha2).
  split; [apply tz_join_wf; assumption |].
  split; [apply tz_join_wf; assumption | apply ss_union_wf; assumption].
Qed.

Theorem ts_widen_wf : forall t1 t2,
  wf_single t1 -> wf_single t2 -> wf_single (ts_widen t1 t2).
Proof. intros t1 t2 H1 H2. apply ts_join_wf; assumption. Qed.

Theorem ts_narrow_wf : forall t1 t2,
  wf_single t1 -> wf_single t2 -> wf_single (ts_narrow t1 t2).
Proof.
  intros t1 t2 (Hd1 & Hc1 & Ha1) (Hd2 & Hc2 & Ha2).
  split; [apply tz_narrow_wf; assumption |].
  split; [apply tz_narrow_wf; assumption | apply ss_inter_wf; assumption].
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
  - intros b p Hb _ Hnd _. exfalso. apply Hnd. apply tz_top_full. exact Hb.
  - intros _. reflexivity.
Qed.

Theorem ts_top_prov_sound : forall Val env (m1 m2 : base_id -> Z -> Val) prov cd,
  prov_consistent env m1 m2 prov ->
  gamma_single_prov env ts_top m1 m2 prov cd.
Proof.
  intros Val env m1 m2 prov cd Hcons.
  split; [exact Hcons |].
  split; [intros b p Hb _; split; intros _; [apply tz_top_full; exact Hb | left; apply tz_top_full; exact Hb] |].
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
    apply (ss_nonempty_inhabited _ Ha1) in Hne. destruct Hne as [x Hx].
    apply (ss_nonempty_inhabited _ (ss_union_wf _ _ Ha1 Ha2)). exists x.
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
    apply (ss_nonempty_inhabited _ Ha2) in Hne. destruct Hne as [x Hx].
    apply (ss_nonempty_inhabited _ (ss_union_wf _ _ Ha1 Ha2)). exists x.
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
    + intros H. apply Hnd. apply tz_join_sound; [exact Hd1 | exact Hd2 | left; exact H].
    + intros H. apply Hnc. apply tz_join_sound; [exact Hc1 | exact Hc2 | left; exact H].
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
    + intros H. apply Hnd. apply tz_join_sound; [exact Hd1 | exact Hd2 | right; exact H].
    + intros H. apply Hnc. apply tz_join_sound; [exact Hc1 | exact Hc2 | right; exact H].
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
    + intros Ep. apply tz_join_sound; [exact Hd1 | exact Hd2 | left; exact (Hd Ep)].
    + intros Ep. destruct (Hi Ep) as [H | H].
      * left. apply tz_join_sound; [exact Hd1 | exact Hd2 | left; exact H].
      * right. apply tz_join_sound; [exact Hc1 | exact Hc2 | left; exact H].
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
    + intros Ep. apply tz_join_sound; [exact Hd1 | exact Hd2 | right; exact (Hd Ep)].
    + intros Ep. destruct (Hi Ep) as [H | H].
      * left. apply tz_join_sound; [exact Hd1 | exact Hd2 | right; exact H].
      * right. apply tz_join_sound; [exact Hc1 | exact Hc2 | right; exact H].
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

Theorem ts_narrow_sound : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) prov cd,
  wf_single t1 -> wf_single t2 ->
  prov_consistent env m1 m2 prov ->
  (forall b p, 0 <= b -> in_range env b p ->
     (prov b p = Direct -> gamma_tzone (ts_data t1) b p /\ gamma_tzone (ts_data t2) b p) /\
     (prov b p = Indirect -> gamma_tzone (ts_control t1) b p /\ gamma_tzone (ts_control t2) b p)) ->
  (cd = true ->
     (ts_tainted_call t1 = true /\ ts_tainted_call t2 = true) \/
     (exists s, ss_mem s (ts_assumes t1) = true /\ ss_mem s (ts_assumes t2) = true)) ->
  gamma_single_prov env (ts_narrow t1 t2) m1 m2 prov cd.
Proof.
  intros Val env t1 t2 m1 m2 prov cd (Hd1 & Hc1 & Ha1) (Hd2 & Hc2 & Ha2) Hcons Hch Hcd.
  split; [exact Hcons |]. split.
  - intros b p Hb Hr. destruct (Hch b p Hb Hr) as [Hd Hi]. split.
    + intros Ep. destruct (Hd Ep) as [H1 H2].
      apply tz_narrow_sound; assumption.
    + intros Ep. destruct (Hi Ep) as [H1 H2].
      right. apply tz_narrow_sound; assumption.
  - intros Hc. unfold ts_is_in_tainted_scope, ts_narrow; simpl.
    apply orb_true_iff. destruct (Hcd Hc) as [[Ht1 Ht2] | [s [Hs1 Hs2]]].
    + left. rewrite Ht1, Ht2. reflexivity.
    + right. apply negb_true_iff.
      apply (ss_nonempty_inhabited _ (ss_inter_wf _ _ Ha1 Ha2)). exists s.
      apply ss_inter_in; [exact Ha1 | exact Ha2 | split; assumption].
Qed.

Lemma ts_is_included_scope : forall t1 t2,
  wf_single t1 -> wf_single t2 ->
  ts_is_included t1 t2 = true ->
  ts_is_in_tainted_scope t1 = true ->
  ts_is_in_tainted_scope t2 = true.
Proof.
  intros t1 t2 (_ & _ & Ha1) (_ & _ & Ha2) Hi Hsc. unfold ts_is_included in Hi.
  apply andb_true_iff in Hi. destruct Hi as [_ Hc].
  unfold ts_is_in_tainted_scope in *.
  apply orb_true_iff in Hc. apply orb_true_iff.
  destruct Hc as [Htc2 | Hc].
  - left. exact Htc2.
  - apply andb_true_iff in Hc. destruct Hc as [Hntc1 Hss].
    apply negb_true_iff in Hntc1. rewrite Hntc1 in Hsc. simpl in Hsc.
    right. apply negb_true_iff in Hsc. apply negb_true_iff.
    apply (ss_nonempty_inhabited _ Ha1) in Hsc. destruct Hsc as [x Hx].
    apply (ss_nonempty_inhabited _ Ha2). exists x.
    rewrite ss_included_spec in Hss by assumption. apply Hss. exact Hx.
Qed.

Theorem ts_is_included_sound : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_single t1 -> wf_single t2 ->
  ts_is_included t1 t2 = true ->
  gamma_single_rel env t1 m1 m2 cd ->
  gamma_single_rel env t2 m1 m2 cd.
Proof.
  intros Val env t1 t2 m1 m2 cd Hw1 Hw2 Hi [Hmem Hcd].
  pose proof Hi as Hi0.
  destruct Hw1 as (Hd1 & Hc1 & Ha1), Hw2 as (Hd2 & Hc2 & Ha2).
  unfold ts_is_included in Hi.
  apply andb_true_iff in Hi. destruct Hi as [Hz _].
  apply andb_true_iff in Hz. destruct Hz as [Hid Hic].
  split.
  - intros b p Hb Hr Hnd Hnc. apply Hmem; try assumption.
    + intros H. apply Hnd. eapply tz_is_included_sound; [exact Hd1 | exact Hd2 | exact Hid | exact H].
    + intros H. apply Hnc. eapply tz_is_included_sound; [exact Hc1 | exact Hc2 | exact Hic | exact H].
  - intros Hc. eapply ts_is_included_scope;
      [exact (conj Hd1 (conj Hc1 Ha1)) | exact (conj Hd2 (conj Hc2 Ha2)) | exact Hi0 | exact (Hcd Hc)].
Qed.

Theorem ts_is_included_prov_sound : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) prov cd,
  wf_single t1 -> wf_single t2 ->
  ts_is_included t1 t2 = true ->
  gamma_single_prov env t1 m1 m2 prov cd ->
  gamma_single_prov env t2 m1 m2 prov cd.
Proof.
  intros Val env t1 t2 m1 m2 prov cd Hw1 Hw2 Hi (Hcons & Hprov & Hcd).
  pose proof Hi as Hi0.
  destruct Hw1 as (Hd1 & Hc1 & Ha1), Hw2 as (Hd2 & Hc2 & Ha2).
  unfold ts_is_included in Hi.
  apply andb_true_iff in Hi. destruct Hi as [Hz _].
  apply andb_true_iff in Hz. destruct Hz as [Hid Hic].
  split; [exact Hcons |]. split.
  - intros b p Hb Hr. destruct (Hprov b p Hb Hr) as [Hd Hc]. split.
    + intros Ep. eapply tz_is_included_sound; [exact Hd1 | exact Hd2 | exact Hid | exact (Hd Ep)].
    + intros Ep. destruct (Hc Ep) as [H | H].
      * left. eapply tz_is_included_sound; [exact Hd1 | exact Hd2 | exact Hid | exact H].
      * right. eapply tz_is_included_sound; [exact Hc1 | exact Hc2 | exact Hic | exact H].
  - intros Hc. eapply ts_is_included_scope;
      [exact (conj Hd1 (conj Hc1 Ha1)) | exact (conj Hd2 (conj Hc2 Ha2)) | exact Hi0 | exact (Hcd Hc)].
Qed.

Theorem ts_is_included_refl : forall t,
  wf_single t -> ts_is_included t t = true.
Proof.
  intros t (Hd & Hc & Ha). unfold ts_is_included.
  rewrite (tz_is_included_refl _ Hd), (tz_is_included_refl _ Hc), (ss_included_refl _ Ha).
  destruct (ts_tainted_call t); reflexivity.
Qed.

Theorem ts_is_included_hc_eq : forall h t1 t2,
  wf_taint_hc_hooks h -> wf_single t1 -> wf_single t2 ->
  ts_is_included_hc h t1 t2 = ts_is_included t1 t2.
Proof.
  intros h t1 t2 (Hiz & Hfz & Hvi & His & Hfs & Him & Hfm & Hvt) H1 H2.
  unfold ts_is_included_hc. destruct (thc_val_eq_ts h t1 t2) eqn:Ev.
  - apply Hvt in Ev. subst t2. symmetry. apply ts_is_included_refl. exact H1.
  - destruct H1 as (Hd1 & Hc1 & Ha1), H2 as (Hd2 & Hc2 & Ha2).
    unfold ts_is_included.
    rewrite !tz_is_included_hc_eq by assumption.
    rewrite ss_included_hc_eq by assumption. reflexivity.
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
  wf_single t -> wf_tzone z ->
  (gamma_tzone (ts_data t) b p \/ gamma_tzone (ts_control t) b p) ->
  gamma_tzone z b p ->
  ts_intersects t z = true.
Proof.
  intros t z b p (Hd & Hc & _) Hz [H | H] Hz'; unfold ts_intersects; apply orb_true_iff.
  - left. apply tz_intersects_sound; [exact Hd | exact Hz | exists b, p; split; assumption].
  - right. apply tz_intersects_sound; [exact Hc | exact Hz | exists b, p; split; assumption].
Qed.

(** ========================================================================= *)
(** Section 2: Strong vs weak taint updates                                   *)
(** ========================================================================= *)

Definition ts_update_zone_hc (h : taint_hc_hooks) (tainted is_singleton : bool)
  (locs lv_zone : tzone) : tzone :=
  if tainted then tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) locs lv_zone
  else if is_singleton then tz_diff_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) locs lv_zone
  else locs.

Definition ts_update_zone (tainted is_singleton : bool) (locs lv_zone : tzone) : tzone :=
  if tainted then tz_join locs lv_zone
  else if is_singleton then tz_diff locs lv_zone
  else locs.

Definition ts_write_hc (h : taint_hc_hooks) (data_tainted ctrl_tainted is_singleton : bool)
  (lv_zone : tzone) (st : single_taint_state) : single_taint_state :=
  mk_single_taint
    (ts_update_zone_hc h data_tainted is_singleton (ts_data st) lv_zone)
    (ts_update_zone_hc h ctrl_tainted is_singleton (ts_control st) lv_zone)
    (ts_assumes st)
    (ts_tainted_call st).

Definition ts_write (data_tainted ctrl_tainted is_singleton : bool)
  (lv_zone : tzone) (st : single_taint_state) : single_taint_state :=
  mk_single_taint
    (ts_update_zone data_tainted is_singleton (ts_data st) lv_zone)
    (ts_update_zone ctrl_tainted is_singleton (ts_control st) lv_zone)
    (ts_assumes st)
    (ts_tainted_call st).

Theorem ts_write_hc_eq : forall h dt ct is_s lv_zone st,
  wf_taint_hc_hooks h -> wf_single st -> wf_tzone lv_zone ->
  ts_write_hc h dt ct is_s lv_zone st = ts_write dt ct is_s lv_zone st.
Proof.
  intros h dt ct is_s lv_zone st (Hiz & Hfz & Hvi & _) (Hd & Hc & _) Hlv.
  unfold ts_write_hc, ts_write, ts_update_zone_hc, ts_update_zone.
  f_equal;
    [destruct dt, is_s; try reflexivity;
       [apply tz_join_hc_eq | apply tz_join_hc_eq | apply tz_diff_hc_eq]; assumption
    | destruct ct, is_s; try reflexivity;
       [apply tz_join_hc_eq | apply tz_join_hc_eq | apply tz_diff_hc_eq]; assumption].
Qed.

Theorem ts_update_zone_wf : forall tainted is_singleton locs lv_zone,
  wf_tzone locs -> wf_tzone lv_zone ->
  wf_tzone (ts_update_zone tainted is_singleton locs lv_zone).
Proof.
  intros [] [] locs lv_zone Hl Hv; unfold ts_update_zone;
    try (apply tz_join_wf; assumption);
    try (apply tz_diff_wf; assumption);
    exact Hl.
Qed.

Theorem ts_write_wf : forall dt ct is_s lv_zone st,
  wf_single st -> wf_tzone lv_zone ->
  wf_single (ts_write dt ct is_s lv_zone st).
Proof.
  intros dt ct is_s lv_zone st (Hd & Hc & Ha) Hv.
  split; [apply ts_update_zone_wf; assumption |].
  split; [apply ts_update_zone_wf; assumption | exact Ha].
Qed.

Theorem ts_write_weak_never_untaints : forall dt ct lv_zone st b p,
  wf_single st -> wf_tzone lv_zone ->
  (gamma_tzone (ts_data st) b p ->
   gamma_tzone (ts_data (ts_write dt ct false lv_zone st)) b p) /\
  (gamma_tzone (ts_control st) b p ->
   gamma_tzone (ts_control (ts_write dt ct false lv_zone st)) b p).
Proof.
  intros dt ct lv_zone st b p (Hd & Hc & _) Hv.
  unfold ts_write, ts_update_zone; simpl.
  split; intros H.
  - destruct dt; [apply tz_join_sound; [exact Hd | exact Hv | left; exact H] | exact H].
  - destruct ct; [apply tz_join_sound; [exact Hc | exact Hv | left; exact H] | exact H].
Qed.

Theorem ts_write_weak_sound : forall Val env dt ct lv_zone st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st -> wf_tzone lv_zone ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_tzone lv_zone b p /\ (dt = false -> ct = false -> m1' b p = m2' b p))) ->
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
    + exfalso. apply Hnd. simpl. apply tz_join_sound; [exact Hd | exact Hv | right; exact Hin].
    + destruct ct eqn:Ect.
      * exfalso. apply Hnc. simpl. apply tz_join_sound; [exact Hc | exact Hv | right; exact Hin].
      * apply Hcl; reflexivity.
Qed.

Theorem ts_write_strong_sound : forall Val env dt ct lv_zone st
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  wf_single st -> wf_tzone lv_zone ->
  gamma_single_rel env st m1 m2 cd ->
  (forall b p, 0 <= b -> in_range env b p ->
     if tzone_memb lv_zone b p
     then (dt = false -> ct = false -> m1' b p = m2' b p)
     else (m1' b p = m1 b p /\ m2' b p = m2 b p)) ->
  gamma_single_rel env (ts_write dt ct true lv_zone st) m1' m2' cd.
Proof.
  intros Val env dt ct lv_zone st m1 m2 m1' m2' cd (Hd & Hc & Ha) Hv [Hmem Hcd] Hupd.
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  specialize (Hupd b p Hb Hr).
  destruct (tzone_memb lv_zone b p) eqn:Em.
  - apply tzone_memb_spec in Em.
    destruct dt eqn:Edt.
    + exfalso. apply Hnd. simpl. apply tz_join_sound; [exact Hd | exact Hv | right; exact Em].
    + destruct ct eqn:Ect.
      * exfalso. apply Hnc. simpl. apply tz_join_sound; [exact Hc | exact Hv | right; exact Em].
      * apply Hupd; reflexivity.
  - destruct Hupd as [E1 E2]. rewrite E1, E2.
    assert (Hnot : ~ gamma_tzone lv_zone b p) by (intros H; apply tzone_memb_spec in H; congruence).
    apply Hmem; try assumption.
    + intros H. apply Hnd. unfold ts_write, ts_update_zone; simpl.
      destruct dt; [apply tz_join_sound; [exact Hd | exact Hv | left; exact H]
                   | apply tz_diff_sound; [exact Hd | exact Hv | exact H | exact Hnot]].
    + intros H. apply Hnc. unfold ts_write, ts_update_zone; simpl.
      destruct ct; [apply tz_join_sound; [exact Hc | exact Hv | left; exact H]
                   | apply tz_diff_sound; [exact Hc | exact Hv | exact H | exact Hnot]].
Qed.

Theorem ts_write_prov_sound : forall Val env dt ct is_s lv_zone st
  (m1 m2 m1' m2' : base_id -> Z -> Val) prov prov' cd,
  wf_single st -> wf_tzone lv_zone ->
  gamma_single_prov env st m1 m2 prov cd ->
  prov_consistent env m1' m2' prov' ->
  (forall b p, 0 <= b -> in_range env b p ->
     if tzone_memb lv_zone b p then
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
  destruct (tzone_memb lv_zone b p) eqn:Em.
  - apply tzone_memb_spec in Em.
    destruct Hupd as [Hweak Hstr].
    destruct is_s eqn:Es.
    + destruct (Hstr eq_refl) as [Hd' Hc']. split.
      * intros Ep. pose proof (Hd' Ep) as Edt. subst dt. simpl.
        apply tz_join_sound; [exact Hd | exact Hv | right; exact Em].
      * intros Ep. destruct (Hc' Ep) as [Ect | Edt].
        -- subst ct. right. simpl. apply tz_join_sound; [exact Hc | exact Hv | right; exact Em].
        -- subst dt. left. simpl. apply tz_join_sound; [exact Hd | exact Hv | right; exact Em].
    + destruct (Hweak eq_refl) as [Hd' Hc']. split.
      * intros Ep. destruct (Hd' Ep) as [Hold | Edt].
        -- pose proof (Hpd Hold) as Hz.
           destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [H1 _].
           exact (H1 Hz).
        -- subst dt. simpl. apply tz_join_sound; [exact Hd | exact Hv | right; exact Em].
      * intros Ep. destruct (Hc' Ep) as [Hold | [Hold | [Ect | Edt]]].
        -- destruct (Hpc Hold) as [Hz | Hz].
           ++ left. destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [H1 _].
              exact (H1 Hz).
           ++ right. destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [_ H2].
              exact (H2 Hz).
        -- left. destruct (ts_write_weak_never_untaints dt ct lv_zone st b p (conj Hd (conj Hc Ha)) Hv) as [H1 _].
           exact (H1 (Hpd Hold)).
        -- subst ct. right. simpl. apply tz_join_sound; [exact Hc | exact Hv | right; exact Em].
        -- subst dt. left. simpl. apply tz_join_sound; [exact Hd | exact Hv | right; exact Em].
  - assert (Hnot : ~ gamma_tzone lv_zone b p) by (intros H; apply tzone_memb_spec in H; congruence).
    rewrite Hupd. split.
    + intros Ep. pose proof (Hpd Ep) as Hz.
      unfold ts_write, ts_update_zone; simpl.
      destruct dt; [apply tz_join_sound; [exact Hd | exact Hv | left; exact Hz] |].
      destruct is_s; [apply tz_diff_sound; [exact Hd | exact Hv | exact Hz | exact Hnot] | exact Hz].
    + intros Ep. destruct (Hpc Ep) as [Hz | Hz].
      * left. unfold ts_write, ts_update_zone; simpl.
        destruct dt; [apply tz_join_sound; [exact Hd | exact Hv | left; exact Hz] |].
        destruct is_s; [apply tz_diff_sound; [exact Hd | exact Hv | exact Hz | exact Hnot] | exact Hz].
      * right. unfold ts_write, ts_update_zone; simpl.
        destruct ct; [apply tz_join_sound; [exact Hc | exact Hv | left; exact Hz] |].
        destruct is_s; [apply tz_diff_sound; [exact Hc | exact Hv | exact Hz | exact Hnot] | exact Hz].
Qed.

(** ========================================================================= *)
(** Section 3: Base removal and MemExec filter / reuse (single taint)         *)
(** ========================================================================= *)

Definition base_in_list (bases : list base_id) (b : base_id) : bool :=
  existsb (Z.eqb b) bases.

Definition ts_remove_bases_hc (h : taint_hc_hooks) (bases : list base_id)
  (st : single_taint_state) : single_taint_state :=
  let ps := ps_of_list bases in
  mk_single_taint
    (tz_remove_pset_hc (thc_intern_tz h) ps (ts_data st))
    (tz_remove_pset_hc (thc_intern_tz h) ps (ts_control st))
    (ts_assumes st)
    (ts_tainted_call st).

Definition ts_remove_bases (bases : list base_id) (st : single_taint_state) : single_taint_state :=
  let keep b := negb (base_in_list bases b) in
  mk_single_taint
    (tz_filter_base keep (ts_data st))
    (tz_filter_base keep (ts_control st))
    (ts_assumes st)
    (ts_tainted_call st).

Definition ts_filter_memexec_hc (h : taint_hc_hooks) (bases : list base_id)
  (st : single_taint_state) : single_taint_state :=
  let ps := ps_of_list bases in
  mk_single_taint
    (tz_filter_pset_hc (thc_intern_tz h) ps (ts_data st))
    (tz_filter_pset_hc (thc_intern_tz h) ps (ts_control st))
    (ts_assumes st)
    (ts_tainted_call st).

Definition ts_filter_memexec (bases : list base_id) (st : single_taint_state) : single_taint_state :=
  let keep b := base_in_list bases b in
  mk_single_taint
    (tz_filter_base keep (ts_data st))
    (tz_filter_base keep (ts_control st))
    (ts_assumes st)
    (ts_tainted_call st).

Definition ts_reuse_memexec_hc (h : taint_hc_hooks) (bases : list base_id)
  (cur_in prev_out : single_taint_state) : single_taint_state :=
  let kept := ts_remove_bases_hc h bases cur_in in
  mk_single_taint
    (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_data kept) (ts_data prev_out))
    (tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) (ts_control kept) (ts_control prev_out))
    (ts_assumes cur_in)
    (ts_tainted_call cur_in).

Definition ts_reuse_memexec (bases : list base_id)
  (cur_in prev_out : single_taint_state) : single_taint_state :=
  let kept := ts_remove_bases bases cur_in in
  mk_single_taint
    (tz_join (ts_data kept) (ts_data prev_out))
    (tz_join (ts_control kept) (ts_control prev_out))
    (ts_assumes cur_in)
    (ts_tainted_call cur_in).

Lemma ps_of_list_mem_iff : forall l b,
  ps_mem b (ps_of_list l) = base_in_list l b.
Proof.
  induction l as [| x r IH]; intro b; simpl.
  - reflexivity.
  - unfold ps_of_list in *; simpl.
    unfold ps_add_hc, ps_mem, pt_mem.
    rewrite pt_find_add_hc by ((intro; reflexivity) || apply wf_ps_of_list).
    unfold base_in_list in *. simpl.
    destruct (Z.eqb_spec b x) as [-> | Hne].
    + reflexivity.
    + specialize (IH b). unfold ps_mem, pt_mem in IH. exact IH.
Qed.

Lemma tz_filter_base_ext : forall f1 f2 z,
  wf_tzone z -> (forall b, f1 b = f2 b) ->
  tz_filter_base f1 z = tz_filter_base f2 z.
Proof.
  intros f1 f2 [[| l] o | m] Hwf Hf; simpl; try reflexivity.
  - f_equal. f_equal. unfold ls_filter. f_equal.
    assert (Hgen : forall (m0 : list (Z * unit)),
              am_filter (fun k _ => f1 k) m0 = am_filter (fun k _ => f2 k) m0).
    { unfold am_filter. induction m0 as [| [k v] r IH]; simpl; [reflexivity | rewrite Hf, IH; reflexivity]. }
    apply Hgen.
  - f_equal. destruct Hwf as [Hm _].
    apply wf_ptree_canonical;
      [apply wf_pt_filter_hc; [intro; reflexivity | exact Hm]
      | apply wf_pt_filter_hc; [intro; reflexivity | exact Hm] |].
    intro k. rewrite !pt_find_filter_hc by ((intro; reflexivity) || exact Hm).
    destruct (pt_find k m); [rewrite Hf |]; reflexivity.
Qed.

Theorem ts_remove_bases_hc_eq : forall h bases st,
  wf_taint_hc_hooks h -> wf_single st ->
  ts_remove_bases_hc h bases st = ts_remove_bases bases st.
Proof.
  intros h bases st (Hiz & _) (Hd & Hc & _).
  unfold ts_remove_bases_hc, ts_remove_bases. f_equal;
    rewrite tz_remove_pset_hc_eq by (assumption || apply wf_ps_of_list);
    apply tz_filter_base_ext; [exact Hd | intro b; rewrite ps_of_list_mem_iff; reflexivity
                              | exact Hc | intro b; rewrite ps_of_list_mem_iff; reflexivity].
Qed.

Theorem ts_filter_memexec_hc_eq : forall h bases st,
  wf_taint_hc_hooks h -> wf_single st ->
  ts_filter_memexec_hc h bases st = ts_filter_memexec bases st.
Proof.
  intros h bases st (Hiz & _) (Hd & Hc & _).
  unfold ts_filter_memexec_hc, ts_filter_memexec. f_equal;
    rewrite tz_filter_pset_hc_eq by (assumption || apply wf_ps_of_list);
    apply tz_filter_base_ext; [exact Hd | intro b; rewrite ps_of_list_mem_iff; reflexivity
                              | exact Hc | intro b; rewrite ps_of_list_mem_iff; reflexivity].
Qed.

Theorem ts_remove_bases_wf : forall bases st,
  wf_single st -> wf_single (ts_remove_bases bases st).
Proof.
  intros bases st (Hd & Hc & Ha).
  split; [apply tz_filter_base_wf; exact Hd |].
  split; [apply tz_filter_base_wf; exact Hc | exact Ha].
Qed.

Theorem ts_filter_memexec_wf : forall bases st,
  wf_single st -> wf_single (ts_filter_memexec bases st).
Proof.
  intros bases st (Hd & Hc & Ha).
  split; [apply tz_filter_base_wf; exact Hd |].
  split; [apply tz_filter_base_wf; exact Hc | exact Ha].
Qed.

Theorem ts_reuse_memexec_hc_eq : forall h bases cur_in prev_out,
  wf_taint_hc_hooks h -> wf_single cur_in -> wf_single prev_out ->
  ts_reuse_memexec_hc h bases cur_in prev_out = ts_reuse_memexec bases cur_in prev_out.
Proof.
  intros h bases cur_in prev_out Hh H1 H2.
  unfold ts_reuse_memexec_hc, ts_reuse_memexec.
  rewrite ts_remove_bases_hc_eq by assumption.
  destruct (ts_remove_bases_wf bases cur_in H1) as (Hd1 & Hc1 & _).
  destruct H2 as (Hd2 & Hc2 & _).
  destruct Hh as (Hiz & Hfz & Hvi & _).
  f_equal; apply tz_join_hc_eq; assumption.
Qed.

Theorem ts_reuse_memexec_wf : forall bases cur_in prev_out,
  wf_single cur_in -> wf_single prev_out ->
  wf_single (ts_reuse_memexec bases cur_in prev_out).
Proof.
  intros bases cur_in prev_out H1 (Hd2 & Hc2 & _).
  destruct (ts_remove_bases_wf bases cur_in H1) as (Hd1 & Hc1 & _).
  destruct H1 as (_ & _ & Ha1).
  split; [apply tz_join_wf; assumption |].
  split; [apply tz_join_wf; assumption | exact Ha1].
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
      apply tz_filter_base_sound; [exact Hd | rewrite Eb; reflexivity | exact H].
    + intros H. apply Hnc. simpl.
      apply tz_filter_base_sound; [exact Hc | rewrite Eb; reflexivity | exact H].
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
  assert (Hkd : wf_tzone (tz_filter_base (fun b => negb (base_in_list bases b)) (ts_data cur_in)))
    by (apply tz_filter_base_wf; exact Hd1).
  assert (Hkc : wf_tzone (tz_filter_base (fun b => negb (base_in_list bases b)) (ts_control cur_in)))
    by (apply tz_filter_base_wf; exact Hc1).
  split; [| exact Hcd].
  intros b p Hb Hr Hnd Hnc.
  destruct (base_in_list bases b) eqn:Eb.
  - apply Hout; try assumption.
    + intros H. apply Hnd. simpl. apply tz_join_sound; [exact Hkd | exact Hd2 | right; exact H].
    + intros H. apply Hnc. simpl. apply tz_join_sound; [exact Hkc | exact Hc2 | right; exact H].
  - assert (Hnin : ~ In b bases) by (intros H; apply existsb_eqb_iff in H; unfold base_in_list in Eb; congruence).
    destruct (Hframe b p Hb Hr Hnin) as [E1 E2]. rewrite E1, E2.
    apply Hin; try assumption.
    + intros H. apply Hnd. simpl. apply tz_join_sound; [exact Hkd | exact Hd2 | left].
      apply tz_filter_base_sound; [exact Hd1 | rewrite Eb; reflexivity | exact H].
    + intros H. apply Hnc. simpl. apply tz_join_sound; [exact Hkc | exact Hc2 | left].
      apply tz_filter_base_sound; [exact Hc1 | rewrite Eb; reflexivity | exact H].
Qed.

(** ========================================================================= *)
(** Section 4: Multi-taint Patricia lattice and query operations              *)
(** ========================================================================= *)

Definition mt_empty : multi_taint_state := MTMap pt_empty.
Definition mt_top : multi_taint_state := MTTop.

Definition mt_join_map_hc (h : taint_hc_hooks) (m1 m2 : ptree single_taint_state)
  : ptree single_taint_state :=
  if thc_fast_eq_mt h m1 m2 then m1
  else
    pt_generic_merge_hc (thc_intern_mt h)
      (fun _ _ => None)
      (fun t => t) (fun t => t)
      (fun _ s1 s2 => Some (ts_join_hc h s1 s2))
      m1 m2.

Definition mt_join_map (m1 m2 : ptree single_taint_state) : ptree single_taint_state :=
  pt_generic_merge_hc (fun x => x)
    (fun _ _ => None)
    (fun t => t) (fun t => t)
    (fun _ s1 s2 => Some (ts_join s1 s2))
    m1 m2.

Definition mt_join_hc (h : taint_hc_hooks) (st1 st2 : multi_taint_state)
  : multi_taint_state :=
  match st1, st2 with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m1, MTMap m2 => MTMap (mt_join_map_hc h m1 m2)
  end.

Definition mt_join (st1 st2 : multi_taint_state) : multi_taint_state :=
  match st1, st2 with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m1, MTMap m2 => MTMap (mt_join_map m1 m2)
  end.

Definition mt_widen_hc (h : taint_hc_hooks) (st1 st2 : multi_taint_state)
  : multi_taint_state :=
  mt_join_hc h st1 st2.

Definition mt_widen (st1 st2 : multi_taint_state) : multi_taint_state :=
  mt_join st1 st2.

Definition mt_narrow_map_hc (h : taint_hc_hooks) (m1 m2 : ptree single_taint_state)
  : ptree single_taint_state :=
  if thc_fast_eq_mt h m1 m2 then m1
  else
    pt_generic_merge_hc (thc_intern_mt h)
      (fun _ _ => None)
      (fun _ => Empty) (fun _ => Empty)
      (fun _ s1 s2 => Some (ts_narrow_hc h s1 s2))
      m1 m2.

Definition mt_narrow_map (m1 m2 : ptree single_taint_state) : ptree single_taint_state :=
  pt_generic_merge_hc (fun x => x)
    (fun _ _ => None)
    (fun _ => Empty) (fun _ => Empty)
    (fun _ s1 s2 => Some (ts_narrow s1 s2))
    m1 m2.

Definition mt_narrow_hc (h : taint_hc_hooks) (st1 st2 : multi_taint_state)
  : multi_taint_state :=
  match st1, st2 with
  | MTTop, st | st, MTTop => st
  | MTMap m1, MTMap m2 => MTMap (mt_narrow_map_hc h m1 m2)
  end.

Definition mt_narrow (st1 st2 : multi_taint_state) : multi_taint_state :=
  match st1, st2 with
  | MTTop, st | st, MTTop => st
  | MTMap m1, MTMap m2 => MTMap (mt_narrow_map m1 m2)
  end.

Definition mt_is_included_hc (h : taint_hc_hooks) (st1 st2 : multi_taint_state) : bool :=
  match st1, st2 with
  | _, MTTop => true
  | MTTop, MTMap _ => false
  | MTMap m1, MTMap m2 =>
      if thc_fast_eq_mt h m1 m2 then true
      else
        pt_binary_predicate Pred_Universal
          (fun _ _ => FD_Unknown)
          (fun _ s1 s2 => ts_is_included_hc h s1 s2)
          (fun t => forallb (fun kv => ts_is_included_hc h (snd kv) ts_empty) (pt_to_list t))
          (fun _ => true)
          m1 m2
  end.

Definition mt_is_included (st1 st2 : multi_taint_state) : bool :=
  match st1, st2 with
  | _, MTTop => true
  | MTTop, MTMap _ => false
  | MTMap m1, MTMap m2 =>
      pt_binary_predicate Pred_Universal
        (fun _ _ => FD_Unknown)
        (fun _ s1 s2 => ts_is_included s1 s2)
        (fun t => forallb (fun kv => ts_is_included (snd kv) ts_empty) (pt_to_list t))
        (fun _ => true)
        m1 m2
  end.

Definition mt_fold_single (names : list taint_ns) (m : ptree single_taint_state)
  : single_taint_state :=
  match names with
  | [] => fold_left (fun acc kv => ts_join acc (snd kv)) (pt_to_list m) ts_empty
  | _ => fold_left (fun acc ns => ts_join acc (mt_find_or_empty ns m)) names ts_empty
  end.

Definition mt_is_tainted_hc (h : taint_hc_hooks) (names : list taint_ns)
  (st : multi_taint_state) (z : tzone) : taint_kind :=
  let ts :=
    match st with
    | MTTop => ts_top
    | MTMap m =>
        match names with
        | [] => fold_left (fun acc kv => ts_join_hc h acc (snd kv)) (pt_to_list m) ts_empty
        | _ => fold_left (fun acc ns => ts_join_hc h acc (mt_find_or_empty ns m)) names ts_empty
        end
    end in
  if tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) z (ts_data ts) then Direct
  else if tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) z (ts_control ts) then Indirect
  else Untainted.

Definition mt_is_tainted (names : list taint_ns) (st : multi_taint_state) (z : tzone) : taint_kind :=
  let ts :=
    match st with
    | MTTop => ts_top
    | MTMap m => mt_fold_single names m
    end in
  if tz_intersects z (ts_data ts) then Direct
  else if tz_intersects z (ts_control ts) then Indirect
  else Untainted.

Fixpoint mt_names_by_kind_aux (z : tzone) (m : list (taint_ns * single_taint_state))
  : list taint_ns * list taint_ns :=
  match m with
  | [] => ([], [])
  | (ns, ts) :: r =>
      let '(ds, cs) := mt_names_by_kind_aux z r in
      let ds' := if tz_intersects z (ts_data ts) then ns :: ds else ds in
      let cs' := if tz_intersects z (ts_control ts) then ns :: cs else cs in
      (ds', cs')
  end.

Definition mt_taint_names_by_kind (st : multi_taint_state) (z : tzone)
  : or_top taint_names_by_kind :=
  match st with
  | MTTop => OTTop
  | MTMap m =>
      let '(ds, cs) := mt_names_by_kind_aux z (pt_to_list m) in
      OTValue (mk_taint_names_by_kind ds cs)
  end.

Definition mt_relate (_bases : list base_id) (_st : multi_taint_state) : base_set :=
  CvalTypes.BSFin [].

Definition mt_remove_bases_hc (h : taint_hc_hooks) (bases : list base_id)
  (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map_hc (thc_intern_mt h) (ts_remove_bases_hc h bases) m)
  end.

Definition mt_remove_bases (bases : list base_id) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map (ts_remove_bases bases) m)
  end.

Definition mt_filter_hc (h : taint_hc_hooks) (bases : list base_id)
  (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map_hc (thc_intern_mt h) (ts_filter_memexec_hc h bases) m)
  end.

Definition mt_filter (bases : list base_id) (st : multi_taint_state) : multi_taint_state :=
  match st with
  | MTTop => MTTop
  | MTMap m => MTMap (pt_map (ts_filter_memexec bases) m)
  end.

Definition mt_reuse_hc (h : taint_hc_hooks) (bases : list base_id)
  (cur_in prev_out : multi_taint_state) : multi_taint_state :=
  match cur_in, prev_out with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_in, MTMap m_out =>
      MTMap (pt_generic_merge_hc (thc_intern_mt h)
               (fun _ _ => None)
               (fun t => pt_map_hc (thc_intern_mt h) (ts_remove_bases_hc h bases) t)
               (fun t => pt_map_hc (thc_intern_mt h)
                           (fun s_out => mk_single_taint (ts_data s_out) (ts_control s_out) ss_empty false) t)
               (fun _ s_in s_out => Some (ts_reuse_memexec_hc h bases s_in s_out))
               m_in m_out)
  end.

Definition mt_reuse (bases : list base_id) (cur_in prev_out : multi_taint_state)
  : multi_taint_state :=
  match cur_in, prev_out with
  | MTTop, _ | _, MTTop => MTTop
  | MTMap m_in, MTMap m_out =>
      MTMap (pt_generic_merge_hc (fun x => x)
               (fun _ _ => None)
               (fun t => pt_map (ts_remove_bases bases) t)
               (fun t => pt_map (fun s_out => mk_single_taint (ts_data s_out) (ts_control s_out) ss_empty false) t)
               (fun _ s_in s_out => Some (ts_reuse_memexec bases s_in s_out))
               m_in m_out)
  end.

(** ------------------------------------------------------------------------- *)
(** Well-formedness, [_hc] canonical equality, and soundness of multi-taint   *)
(** ------------------------------------------------------------------------- *)

Lemma wf_pt_map_hc : forall {A B : Type} intern (f : A -> B) t,
  (forall x, intern x = x) -> wf_ptree t -> wf_ptree (pt_map_hc intern f t).
Proof.
  intros A B intern f t Hi Hwf. unfold pt_map_hc.
  apply wf_pt_mapi_hc; assumption.
Qed.

Lemma pt_find_map_hc : forall {A B : Type} intern (f : A -> B) t k,
  (forall x, intern x = x) -> wf_ptree t ->
  pt_find k (pt_map_hc intern f t) =
  match pt_find k t with Some v => Some (f v) | None => None end.
Proof.
  intros A B intern f t k Hi Hwf. unfold pt_map_hc.
  apply pt_find_mapi_hc; assumption.
Qed.

Lemma wf_multi_find : forall m ns ts,
  wf_multi (MTMap m) -> pt_find ns m = Some ts -> 0 <= ns /\ wf_single ts.
Proof.
  intros m ns ts [_ Hf] Hfind. exact (Hf ns ts Hfind).
Qed.

Lemma wf_multi_find_or_empty : forall m ns,
  wf_multi (MTMap m) -> wf_single (mt_find_or_empty ns m).
Proof.
  intros m ns Hwf. unfold mt_find_or_empty.
  destruct (pt_find ns m) as [ts |] eqn:E.
  - exact (proj2 (wf_multi_find m ns ts Hwf E)).
  - apply ts_empty_wf.
Qed.

Lemma wf_multi_iff : forall m,
  wf_multi (MTMap m) <->
  wf_ptree m /\ forall ns ts, pt_find ns m = Some ts -> 0 <= ns /\ wf_single ts.
Proof. intro m; simpl; tauto. Qed.

Lemma mt_join_map_spec : forall m1 m2,
  wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (mt_join_map m1 m2) /\
  forall ns,
    pt_find ns (mt_join_map m1 m2) =
    match pt_find ns m1, pt_find ns m2 with
    | None, None => None
    | Some s1, None => Some s1
    | None, Some s2 => Some s2
    | Some s1, Some s2 => Some (ts_join s1 s2)
    end.
Proof.
  intros m1 m2 H1 H2. unfold mt_join_map.
  assert (Hres :
    wf_ptree (pt_generic_merge_hc (fun x => x) (fun _ _ => None)
                (fun t => t) (fun t => t) (fun _ s1 s2 => Some (ts_join s1 s2)) m1 m2) /\
    forall k,
      pt_find k (pt_generic_merge_hc (fun x => x) (fun _ _ => None)
                   (fun t => t) (fun t => t) (fun _ s1 s2 => Some (ts_join s1 s2)) m1 m2) =
      merge_spec (fun _ v => Some v) (fun _ v => Some v)
        (fun _ s1 s2 => Some (ts_join s1 s2)) k (pt_find k m1) (pt_find k m2)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate; try (intro; reflexivity).
    - intros t Hwf. split; [exact Hwf | intro k; destruct (pt_find k t); reflexivity].
    - intros t Hwf. split; [exact Hwf | intro k; destruct (pt_find k t); reflexivity]. }
  destruct Hres as [Hwf Hf]. split; [exact Hwf |].
  intro ns. rewrite Hf. unfold merge_spec.
  destruct (pt_find ns m1), (pt_find ns m2); reflexivity.
Qed.

Lemma mt_narrow_map_spec : forall m1 m2,
  wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (mt_narrow_map m1 m2) /\
  forall ns,
    pt_find ns (mt_narrow_map m1 m2) =
    match pt_find ns m1, pt_find ns m2 with
    | Some s1, Some s2 => Some (ts_narrow s1 s2)
    | _, _ => None
    end.
Proof.
  intros m1 m2 H1 H2. unfold mt_narrow_map.
  assert (Hres :
    wf_ptree (pt_generic_merge_hc (fun x => x) (fun _ _ => None)
                (fun _ => Empty) (fun _ => Empty) (fun _ s1 s2 => Some (ts_narrow s1 s2)) m1 m2) /\
    forall k,
      pt_find k (pt_generic_merge_hc (fun x => x) (fun _ _ => None)
                   (fun _ => Empty) (fun _ => Empty) (fun _ s1 s2 => Some (ts_narrow s1 s2)) m1 m2) =
      merge_spec (fun _ _ => None) (fun _ _ => None)
        (fun _ s1 s2 => Some (ts_narrow s1 s2)) k (pt_find k m1) (pt_find k m2)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate; try (intro; reflexivity).
    - intros t _. split; [exact wf_pt_empty | intro k; destruct (pt_find k t); reflexivity].
    - intros t _. split; [exact wf_pt_empty | intro k; destruct (pt_find k t); reflexivity]. }
  destruct Hres as [Hwf Hf]. split; [exact Hwf |].
  intro ns. rewrite Hf. unfold merge_spec.
  destruct (pt_find ns m1), (pt_find ns m2); reflexivity.
Qed.

Theorem mt_empty_wf : wf_multi mt_empty.
Proof. split; [exact wf_pt_empty | intros ns ts H; discriminate]. Qed.

Theorem mt_top_wf : wf_multi mt_top.
Proof. exact I. Qed.

Theorem mt_join_hc_eq : forall h st1 st2,
  wf_taint_hc_hooks h -> wf_multi st1 -> wf_multi st2 ->
  mt_join_hc h st1 st2 = mt_join st1 st2.
Proof.
  intros h [| m1] [| m2] Hh H1 H2; try reflexivity.
  unfold mt_join_hc, mt_join, mt_join_map_hc. f_equal.
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  destruct (mt_join_map_spec m1 m2 Hm1 Hm2) as [Hwb Hfb].
  destruct (thc_fast_eq_mt h m1 m2) eqn:Ef.
  - destruct Hh as (_ & _ & _ & _ & _ & _ & Hfm & _).
    apply wf_ptree_canonical; [exact Hm1 | exact Hwb |].
    intro k. rewrite Hfb, <- (Hfm _ _ Ef k).
    destruct (pt_find k m1) as [s1 |] eqn:E1; [| reflexivity].
    f_equal. symmetry. apply ts_join_idem. exact (proj2 (Hf1 k s1 E1)).
  - assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
    assert (Hres :
      wf_ptree (pt_generic_merge_hc (thc_intern_mt h) (fun _ _ => None)
                  (fun t => t) (fun t => t) (fun _ s1 s2 => Some (ts_join_hc h s1 s2)) m1 m2) /\
      forall k,
        pt_find k (pt_generic_merge_hc (thc_intern_mt h) (fun _ _ => None)
                     (fun t => t) (fun t => t) (fun _ s1 s2 => Some (ts_join_hc h s1 s2)) m1 m2) =
        merge_spec (fun _ v => Some v) (fun _ v => Some v)
          (fun _ s1 s2 => Some (ts_join_hc h s1 s2)) k (pt_find k m1) (pt_find k m2)).
    { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
      - intros t Hwf. split; [exact Hwf | intro k; destruct (pt_find k t); reflexivity].
      - intros t Hwf. split; [exact Hwf | intro k; destruct (pt_find k t); reflexivity]. }
    destruct Hres as [Hwa Hfa].
    apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
    intro k. rewrite Hfa, Hfb. unfold merge_spec.
    destruct (pt_find k m1) as [s1 |] eqn:E1, (pt_find k m2) as [s2 |] eqn:E2; try reflexivity.
    f_equal. apply ts_join_hc_eq; [exact Hh | exact (proj2 (Hf1 k s1 E1)) | exact (proj2 (Hf2 k s2 E2))].
Qed.

Theorem mt_narrow_hc_eq : forall h st1 st2,
  wf_taint_hc_hooks h -> wf_multi st1 -> wf_multi st2 ->
  mt_narrow_hc h st1 st2 = mt_narrow st1 st2.
Proof.
  intros h [| m1] [| m2] Hh H1 H2; try reflexivity.
  unfold mt_narrow_hc, mt_narrow, mt_narrow_map_hc. f_equal.
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  destruct (mt_narrow_map_spec m1 m2 Hm1 Hm2) as [Hwb Hfb].
  destruct (thc_fast_eq_mt h m1 m2) eqn:Ef.
  - destruct Hh as (_ & _ & _ & _ & _ & _ & Hfm & _).
    apply wf_ptree_canonical; [exact Hm1 | exact Hwb |].
    intro k. rewrite Hfb, <- (Hfm _ _ Ef k).
    destruct (pt_find k m1) as [s1 |] eqn:E1; [| reflexivity].
    f_equal. symmetry. apply ts_narrow_idem. exact (proj2 (Hf1 k s1 E1)).
  - assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
    assert (Hres :
      wf_ptree (pt_generic_merge_hc (thc_intern_mt h) (fun _ _ => None)
                  (fun _ => Empty) (fun _ => Empty) (fun _ s1 s2 => Some (ts_narrow_hc h s1 s2)) m1 m2) /\
      forall k,
        pt_find k (pt_generic_merge_hc (thc_intern_mt h) (fun _ _ => None)
                     (fun _ => Empty) (fun _ => Empty) (fun _ s1 s2 => Some (ts_narrow_hc h s1 s2)) m1 m2) =
        merge_spec (fun _ _ => None) (fun _ _ => None)
          (fun _ s1 s2 => Some (ts_narrow_hc h s1 s2)) k (pt_find k m1) (pt_find k m2)).
    { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
      - intros t _. split; [exact wf_pt_empty | intro k; destruct (pt_find k t); reflexivity].
      - intros t _. split; [exact wf_pt_empty | intro k; destruct (pt_find k t); reflexivity]. }
    destruct Hres as [Hwa Hfa].
    apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
    intro k. rewrite Hfa, Hfb. unfold merge_spec.
    destruct (pt_find k m1) as [s1 |] eqn:E1, (pt_find k m2) as [s2 |] eqn:E2; try reflexivity.
    f_equal. apply ts_narrow_hc_eq; [exact Hh | exact (proj2 (Hf1 k s1 E1)) | exact (proj2 (Hf2 k s2 E2))].
Qed.

Theorem mt_join_wf : forall st1 st2,
  wf_multi st1 -> wf_multi st2 -> wf_multi (mt_join st1 st2).
Proof.
  intros [| m1] [| m2] H1 H2; simpl; try exact I.
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  destruct (mt_join_map_spec m1 m2 Hm1 Hm2) as [Hwf Hfind].
  split; [exact Hwf |].
  intros ns ts H. rewrite Hfind in H.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2;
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
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  destruct (mt_narrow_map_spec m1 m2 Hm1 Hm2) as [Hwf Hfind].
  split; [exact Hwf |].
  intros ns ts H. rewrite Hfind in H.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2;
    try discriminate; inversion H; subst ts.
  destruct (Hf1 _ _ E1), (Hf2 _ _ E2).
  split; [assumption | apply ts_narrow_wf; assumption].
Qed.

Lemma gamma_single_rel_from_empty : forall Val env s (m1 m2 : base_id -> Z -> Val) cd,
  gamma_single_rel env ts_empty m1 m2 cd ->
  gamma_single_rel env s m1 m2 cd.
Proof.
  intros Val env s m1 m2 cd [Hmem Hcd]. split.
  - intros b p Hb Hr _ _. apply Hmem; try assumption; intros H; exact (tz_bottom_empty _ _ H).
  - intros Hc. specialize (Hcd Hc). discriminate.
Qed.

Theorem mt_join_sound_l : forall Val env ns st1 st2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_multi st1 -> wf_multi st2 ->
  gamma_multi_rel env ns st1 m1 m2 cd ->
  gamma_multi_rel env ns (mt_join st1 st2) m1 m2 cd.
Proof.
  intros Val env ns [| m1] [| m2] mm1 mm2 cd H1 H2 Hg; simpl in *; try exact I.
  destruct (mt_join_map_spec m1 m2 (proj1 H1) (proj1 H2)) as [_ Hfind].
  unfold mt_find_or_empty in *. rewrite Hfind.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2.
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
  destruct (mt_join_map_spec m1 m2 (proj1 H1) (proj1 H2)) as [_ Hfind].
  unfold mt_find_or_empty in *. rewrite Hfind.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2.
  - apply ts_join_sound_r; [exact (proj2 (wf_multi_find _ _ _ H1 E1))
                           | exact (proj2 (wf_multi_find _ _ _ H2 E2))
                           | exact Hg].
  - apply gamma_single_rel_from_empty. exact Hg.
  - exact Hg.
  - exact Hg.
Qed.

Lemma mt_is_included_map_spec : forall (le : single_taint_state -> single_taint_state -> bool) m1 m2,
  wf_ptree m1 -> wf_ptree m2 ->
  pt_binary_predicate Pred_Universal
    (fun _ _ => FD_Unknown)
    (fun _ s1 s2 => le s1 s2)
    (fun t => forallb (fun kv => le (snd kv) ts_empty) (pt_to_list t))
    (fun _ => true)
    m1 m2 = true <->
  forall ns,
    match pt_find ns m1, pt_find ns m2 with
    | Some s1, Some s2 => le s1 s2 = true
    | Some s1, None => le s1 ts_empty = true
    | None, _ => True
    end.
Proof.
  intros le m1 m2 Hm1 Hm2.
  rewrite (pt_binary_predicate_spec Pred_Universal _ _ _ _
             (fun _ s1 => le s1 ts_empty) (fun _ _ => true));
    try assumption.
  - simpl. split; intros H ns; specialize (H ns);
      destruct (pt_find ns m1), (pt_find ns m2); try exact H; try exact I; try reflexivity.
  - intros t Hwt. rewrite forallb_forall. split.
    + intros H k a Ha. apply (H (k, a)). apply (pt_to_list_In_iff t Hwt). exact Ha.
    + intros H [k a] Hin. apply (pt_to_list_In_iff t Hwt) in Hin. exact (H k a Hin).
  - intros t _. split; [intros _ _ _ _; reflexivity | intros _; reflexivity].
  - intros a b _ _. split; discriminate.
Qed.

Theorem mt_is_included_hc_eq : forall h st1 st2,
  wf_taint_hc_hooks h -> wf_multi st1 -> wf_multi st2 ->
  mt_is_included_hc h st1 st2 = mt_is_included st1 st2.
Proof.
  intros h [| m1] [| m2] Hh H1 H2; try reflexivity.
  unfold mt_is_included_hc, mt_is_included.
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  destruct (thc_fast_eq_mt h m1 m2) eqn:Ef.
  - destruct Hh as (_ & _ & _ & _ & _ & _ & Hfm & _).
    symmetry. apply mt_is_included_map_spec; [exact Hm1 | exact Hm2 |].
    intro ns. rewrite <- (Hfm _ _ Ef ns).
    destruct (pt_find ns m1) as [s1 |] eqn:E1; [| exact I].
    apply ts_is_included_refl. exact (proj2 (Hf1 ns s1 E1)).
  - apply eq_true_iff_eq.
    rewrite !mt_is_included_map_spec by assumption.
    split; intros H ns; specialize (H ns);
      destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2; try exact I.
    + rewrite <- (ts_is_included_hc_eq h s1 s2 Hh (proj2 (Hf1 ns s1 E1)) (proj2 (Hf2 ns s2 E2))). exact H.
    + rewrite <- (ts_is_included_hc_eq h s1 ts_empty Hh (proj2 (Hf1 ns s1 E1)) ts_empty_wf). exact H.
    + rewrite (ts_is_included_hc_eq h s1 s2 Hh (proj2 (Hf1 ns s1 E1)) (proj2 (Hf2 ns s2 E2))). exact H.
    + rewrite (ts_is_included_hc_eq h s1 ts_empty Hh (proj2 (Hf1 ns s1 E1)) ts_empty_wf). exact H.
Qed.

Theorem mt_is_included_sound : forall Val env ns st1 st2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_multi st1 -> wf_multi st2 ->
  mt_is_included st1 st2 = true ->
  gamma_multi_rel env ns st1 m1 m2 cd ->
  gamma_multi_rel env ns st2 m1 m2 cd.
Proof.
  intros Val env ns [| m1] [| m2] mm1 mm2 cd H1 H2 Hi Hg; simpl in *;
    try exact I; try discriminate.
  rewrite mt_is_included_map_spec in Hi by (exact (proj1 H1) || exact (proj1 H2)).
  specialize (Hi ns). unfold mt_find_or_empty in *.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2.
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
  simpl. apply mt_is_included_map_spec; [exact (proj1 Hwf) | exact (proj1 Hwf) |].
  intros ns. destruct (pt_find ns m) as [s |] eqn:E; [| exact I].
  apply ts_is_included_refl. exact (proj2 (wf_multi_find _ _ _ Hwf E)).
Qed.

Theorem mt_remove_bases_hc_eq : forall h bases st,
  wf_taint_hc_hooks h -> wf_multi st ->
  mt_remove_bases_hc h bases st = mt_remove_bases bases st.
Proof.
  intros h bases [| m] Hh Hwf; [reflexivity |].
  unfold mt_remove_bases_hc, mt_remove_bases. f_equal.
  destruct Hwf as [Hm Hf].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  apply wf_ptree_canonical; [apply wf_pt_map_hc; assumption | apply wf_pt_map; exact Hm |].
  intro k. rewrite pt_find_map_hc, pt_find_map by assumption.
  destruct (pt_find k m) as [s |] eqn:E; [| reflexivity].
  simpl. f_equal. apply ts_remove_bases_hc_eq; [exact Hh | exact (proj2 (Hf k s E))].
Qed.

Theorem mt_filter_hc_eq : forall h bases st,
  wf_taint_hc_hooks h -> wf_multi st ->
  mt_filter_hc h bases st = mt_filter bases st.
Proof.
  intros h bases [| m] Hh Hwf; [reflexivity |].
  unfold mt_filter_hc, mt_filter. f_equal.
  destruct Hwf as [Hm Hf].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  apply wf_ptree_canonical; [apply wf_pt_map_hc; assumption | apply wf_pt_map; exact Hm |].
  intro k. rewrite pt_find_map_hc, pt_find_map by assumption.
  destruct (pt_find k m) as [s |] eqn:E; [| reflexivity].
  simpl. f_equal. apply ts_filter_memexec_hc_eq; [exact Hh | exact (proj2 (Hf k s E))].
Qed.

Theorem mt_filter_wf : forall bases st,
  wf_multi st -> wf_multi (mt_filter bases st).
Proof.
  intros bases [| m] Hwf; [exact I |].
  destruct Hwf as [Hm Hf].
  split; [apply wf_pt_map; exact Hm |].
  intros ns ts H. rewrite pt_find_map in H by exact Hm.
  destruct (pt_find ns m) as [s |] eqn:E; simpl in H; [| discriminate].
  inversion H; subst ts. destruct (Hf _ _ E) as [Hns Hws].
  split; [exact Hns | apply ts_filter_memexec_wf; exact Hws].
Qed.

Lemma mt_reuse_map_spec : forall {V : Type} (intern : ptree V -> ptree V)
  (fl fr : V -> V) (fb : V -> V -> V) (m1 m2 : ptree V),
  (forall x, intern x = x) ->
  wf_ptree m1 -> wf_ptree m2 ->
  let res := pt_generic_merge_hc intern (fun _ _ => None)
               (fun t => pt_map_hc intern fl t)
               (fun t => pt_map_hc intern fr t)
               (fun _ s1 s2 => Some (fb s1 s2))
               m1 m2 in
  wf_ptree res /\
  forall ns,
    pt_find ns res =
    match pt_find ns m1, pt_find ns m2 with
    | Some s1, Some s2 => Some (fb s1 s2)
    | Some s1, None => Some (fl s1)
    | None, Some s2 => Some (fr s2)
    | None, None => None
    end.
Proof.
  intros V intern fl fr fb m1 m2 Hi Hm1 Hm2.
  assert (Hres :
    wf_ptree (pt_generic_merge_hc intern (fun _ _ => None)
                (fun t => pt_map_hc intern fl t)
                (fun t => pt_map_hc intern fr t)
                (fun _ s1 s2 => Some (fb s1 s2)) m1 m2) /\
    forall k,
      pt_find k (pt_generic_merge_hc intern (fun _ _ => None)
                   (fun t => pt_map_hc intern fl t)
                   (fun t => pt_map_hc intern fr t)
                   (fun _ s1 s2 => Some (fb s1 s2)) m1 m2) =
      merge_spec (fun _ v => Some (fl v)) (fun _ v => Some (fr v))
        (fun _ s1 s2 => Some (fb s1 s2)) k (pt_find k m1) (pt_find k m2)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros t Hwf. split; [apply wf_pt_map_hc; assumption | intro k; apply pt_find_map_hc; assumption].
    - intros t Hwf. split; [apply wf_pt_map_hc; assumption | intro k; apply pt_find_map_hc; assumption]. }
  destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
  intro ns. rewrite Hfind. unfold merge_spec.
  destruct (pt_find ns m1), (pt_find ns m2); reflexivity.
Qed.

Theorem mt_reuse_hc_eq : forall h bases cur_in prev_out,
  wf_taint_hc_hooks h -> wf_multi cur_in -> wf_multi prev_out ->
  mt_reuse_hc h bases cur_in prev_out = mt_reuse bases cur_in prev_out.
Proof.
  intros h bases [| m1] [| m2] Hh H1 H2; try reflexivity.
  unfold mt_reuse_hc, mt_reuse. f_equal.
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  assert (Him : forall x, thc_intern_mt h x = x) by (destruct Hh as (_ & _ & _ & _ & _ & Him & _); exact Him).
  destruct (mt_reuse_map_spec (thc_intern_mt h) (ts_remove_bases_hc h bases)
              (fun s_out => mk_single_taint (ts_data s_out) (ts_control s_out) ss_empty false)
              (ts_reuse_memexec_hc h bases) m1 m2 Him Hm1 Hm2) as [Hwa Hfa].
  unfold pt_map.
  destruct (mt_reuse_map_spec (fun x => x) (ts_remove_bases bases)
              (fun s_out => mk_single_taint (ts_data s_out) (ts_control s_out) ss_empty false)
              (ts_reuse_memexec bases) m1 m2 (fun _ => eq_refl) Hm1 Hm2) as [Hwb Hfb].
  apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
  intro ns. rewrite Hfa, Hfb.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2; try reflexivity.
  - f_equal. apply ts_reuse_memexec_hc_eq;
      [exact Hh | exact (proj2 (Hf1 ns s1 E1)) | exact (proj2 (Hf2 ns s2 E2))].
  - f_equal. apply ts_remove_bases_hc_eq; [exact Hh | exact (proj2 (Hf1 ns s1 E1))].
Qed.

Theorem mt_reuse_wf : forall bases cur_in prev_out,
  wf_multi cur_in -> wf_multi prev_out ->
  wf_multi (mt_reuse bases cur_in prev_out).
Proof.
  intros bases [| m1] [| m2] H1 H2; simpl; try exact I.
  destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
  unfold pt_map.
  destruct (mt_reuse_map_spec (fun x => x) (ts_remove_bases bases)
              (fun s_out => mk_single_taint (ts_data s_out) (ts_control s_out) ss_empty false)
              (ts_reuse_memexec bases) m1 m2 (fun _ => eq_refl) Hm1 Hm2) as [Hwf Hfind].
  split; [exact Hwf |].
  intros ns ts H. rewrite Hfind in H.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2;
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
  unfold mt_find_or_empty, pt_map in *.
  destruct (mt_reuse_map_spec (fun x => x) (ts_remove_bases bases)
              (fun s_out => mk_single_taint (ts_data s_out) (ts_control s_out) ss_empty false)
              (ts_reuse_memexec bases) m1 m2 (fun _ => eq_refl) (proj1 H1) (proj1 H2)) as [_ Hfind].
  rewrite Hfind.
  destruct (pt_find ns m1) as [s1 |] eqn:E1, (pt_find ns m2) as [s2 |] eqn:E2.
  - eapply ts_reuse_memexec_sound;
      [exact (proj2 (wf_multi_find _ _ _ H1 E1))
      | exact (proj2 (wf_multi_find _ _ _ H2 E2))
      | exact Hgin | exact Hgout | exact Hframe].
  - destruct Hgin as [Hin Hcd], Hgout as [Hout _].
    split; [| exact Hcd].
    intros b p Hb Hr Hnd Hnc.
    destruct (base_in_list bases b) eqn:Eb.
    + apply Hout; try assumption; intros H; exact (tz_bottom_empty _ _ H).
    + assert (Hnin : ~ In b bases) by (intros H; apply existsb_eqb_iff in H; unfold base_in_list in Eb; congruence).
      destruct (Hframe b p Hb Hr Hnin) as [E1' E2']. rewrite E1', E2'.
      destruct (proj2 (wf_multi_find _ _ _ H1 E1)) as (Hd1 & Hc1 & _).
      apply Hin; try assumption.
      * intros H. apply Hnd. simpl.
        apply tz_filter_base_sound; [exact Hd1 | rewrite Eb; reflexivity | exact H].
      * intros H. apply Hnc. simpl.
        apply tz_filter_base_sound; [exact Hc1 | rewrite Eb; reflexivity | exact H].
  - destruct Hgin as [Hin Hcd], Hgout as [Hout _].
    split.
    + intros b p Hb Hr Hnd Hnc. apply Hout; assumption.
    + intros Hc. specialize (Hcd Hc). discriminate.
  - destruct Hgin as [_ Hcd], Hgout as [Hout _].
    split; [exact Hout | exact Hcd].
Qed.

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
  gamma_tzone (ts_data acc) b p ->
  gamma_tzone (ts_data (fold_left (fun a x => ts_join a (f x)) l acc)) b p.
Proof.
  intros A f l. induction l as [| x r IH]; intros acc b p Hacc Hf Hg; simpl; [exact Hg |].
  apply IH.
  - apply ts_join_wf; [exact Hacc | apply Hf; left; reflexivity].
  - intros y Hy. apply Hf; right; exact Hy.
  - simpl. apply tz_join_sound; [exact (proj1 Hacc) | exact (proj1 (Hf x (or_introl eq_refl))) | left; exact Hg].
Qed.

Lemma fold_ts_join_ctrl_mono : forall A (f : A -> single_taint_state) l acc b p,
  wf_single acc -> (forall x, In x l -> wf_single (f x)) ->
  gamma_tzone (ts_control acc) b p ->
  gamma_tzone (ts_control (fold_left (fun a x => ts_join a (f x)) l acc)) b p.
Proof.
  intros A f l. induction l as [| x r IH]; intros acc b p Hacc Hf Hg; simpl; [exact Hg |].
  apply IH.
  - apply ts_join_wf; [exact Hacc | apply Hf; left; reflexivity].
  - intros y Hy. apply Hf; right; exact Hy.
  - simpl. apply tz_join_sound;
      [exact (proj1 (proj2 Hacc)) | exact (proj1 (proj2 (Hf x (or_introl eq_refl)))) | left; exact Hg].
Qed.

Lemma fold_ts_join_covers : forall A (f : A -> single_taint_state) l acc x b p,
  wf_single acc -> (forall y, In y l -> wf_single (f y)) -> In x l ->
  (gamma_tzone (ts_data (f x)) b p ->
   gamma_tzone (ts_data (fold_left (fun a y => ts_join a (f y)) l acc)) b p) /\
  (gamma_tzone (ts_control (f x)) b p ->
   gamma_tzone (ts_control (fold_left (fun a y => ts_join a (f y)) l acc)) b p).
Proof.
  intros A f l. induction l as [| y r IH]; intros acc x b p Hacc Hf Hin; simpl in *; [contradiction |].
  assert (Hwy : wf_single (f y)) by (apply Hf; left; reflexivity).
  assert (Hwr : forall z, In z r -> wf_single (f z)) by (intros z Hz; apply Hf; right; exact Hz).
  destruct Hin as [-> | Hin].
  - split; intros Hg.
    + apply fold_ts_join_data_mono; [apply ts_join_wf; assumption | exact Hwr |].
      simpl. apply tz_join_sound; [exact (proj1 Hacc) | exact (proj1 Hwy) | right; exact Hg].
    + apply fold_ts_join_ctrl_mono; [apply ts_join_wf; assumption | exact Hwr |].
      simpl. apply tz_join_sound; [exact (proj1 (proj2 Hacc)) | exact (proj1 (proj2 Hwy)) | right; exact Hg].
  - apply IH; [apply ts_join_wf; assumption | exact Hwr | exact Hin].
Qed.

Theorem mt_is_tainted_sound : forall Val env names ns st z (m1 m2 : base_id -> Z -> Val) cd b p,
  wf_multi st -> wf_tzone z ->
  (names = [] \/ In ns names) ->
  gamma_multi_rel env ns st m1 m2 cd ->
  0 <= b -> in_range env b p ->
  gamma_tzone z b p ->
  mt_is_tainted names st z = Untainted ->
  m1 b p = m2 b p.
Proof.
  intros Val env names ns [| m] z m1 m2 cd b p Hwf Hwz Hns Hg Hb Hr Hz Hunt.
  - unfold mt_is_tainted in Hunt; simpl in Hunt.
    assert (Hi : tz_intersects z tz_top = true).
    { apply tz_intersects_sound; [exact Hwz | apply tz_top_wf | exists b, p; split; [exact Hz | apply tz_top_full; exact Hb]]. }
    rewrite Hi in Hunt. discriminate.
  - unfold mt_is_tainted in Hunt.
    set (ts := mt_fold_single names m) in *.
    assert (Hwts : wf_single ts).
    { unfold ts, mt_fold_single. destruct names as [| n0 nr].
      - apply fold_ts_join_wf; [apply ts_empty_wf |].
        intros [k v] Hkv. apply (pt_to_list_In_iff m (proj1 Hwf)) in Hkv.
        exact (proj2 (wf_multi_find m k v Hwf Hkv)).
      - apply fold_ts_join_wf; [apply ts_empty_wf |].
        intros n _. apply wf_multi_find_or_empty. exact Hwf. }
    destruct (tz_intersects z (ts_data ts)) eqn:Ed; [discriminate |].
    destruct (tz_intersects z (ts_control ts)) eqn:Ec; [discriminate |].
    destruct Hg as [Hmem _]. apply Hmem; try assumption.
    + intros Hzd.
      assert (Hzd' : gamma_tzone (ts_data ts) b p).
      { unfold ts, mt_fold_single. destruct names as [| n0 nr].
        - unfold mt_find_or_empty in Hzd. destruct (pt_find ns m) as [s |] eqn:Ef.
          + pose proof (proj2 (pt_to_list_In_iff m (proj1 Hwf) ns s) Ef) as Hin.
            destruct (fold_ts_join_covers _ snd (pt_to_list m) ts_empty (ns, s) b p ts_empty_wf) as [Hcov _].
            * intros [k v] Hkv. apply (pt_to_list_In_iff m (proj1 Hwf)) in Hkv.
              exact (proj2 (wf_multi_find m k v Hwf Hkv)).
            * exact Hin.
            * exact (Hcov Hzd).
          + exfalso. exact (tz_bottom_empty _ _ Hzd).
        - destruct Hns as [Habs | Hin]; [discriminate |].
          destruct (fold_ts_join_covers _ (fun n => mt_find_or_empty n m) (n0 :: nr) ts_empty ns b p ts_empty_wf) as [Hcov _].
          + intros n _. apply wf_multi_find_or_empty. exact Hwf.
          + exact Hin.
          + exact (Hcov Hzd). }
      assert (Hi : tz_intersects z (ts_data ts) = true)
        by (apply tz_intersects_sound; [exact Hwz | exact (proj1 Hwts) | exists b, p; split; assumption]).
      congruence.
    + intros Hzc.
      assert (Hzc' : gamma_tzone (ts_control ts) b p).
      { unfold ts, mt_fold_single. destruct names as [| n0 nr].
        - unfold mt_find_or_empty in Hzc. destruct (pt_find ns m) as [s |] eqn:Ef.
          + pose proof (proj2 (pt_to_list_In_iff m (proj1 Hwf) ns s) Ef) as Hin.
            destruct (fold_ts_join_covers _ snd (pt_to_list m) ts_empty (ns, s) b p ts_empty_wf) as [_ Hcov].
            * intros [k v] Hkv. apply (pt_to_list_In_iff m (proj1 Hwf)) in Hkv.
              exact (proj2 (wf_multi_find m k v Hwf Hkv)).
            * exact Hin.
            * exact (Hcov Hzc).
          + exfalso. exact (tz_bottom_empty _ _ Hzc).
        - destruct Hns as [Habs | Hin]; [discriminate |].
          destruct (fold_ts_join_covers _ (fun n => mt_find_or_empty n m) (n0 :: nr) ts_empty ns b p ts_empty_wf) as [_ Hcov].
          + intros n _. apply wf_multi_find_or_empty. exact Hwf.
          + exact Hin.
          + exact (Hcov Hzc). }
      assert (Hi : tz_intersects z (ts_control ts) = true)
        by (apply tz_intersects_sound; [exact Hwz | exact (proj1 (proj2 Hwts)) | exists b, p; split; assumption]).
      congruence.
Qed.

Lemma mt_names_by_kind_aux_in : forall z l ns ts,
  In (ns, ts) l ->
  (tz_intersects z (ts_data ts) = true -> In ns (fst (mt_names_by_kind_aux z l))) /\
  (tz_intersects z (ts_control ts) = true -> In ns (snd (mt_names_by_kind_aux z l))).
Proof.
  intros z l. induction l as [| [k s] r IH]; intros ns ts Hin; simpl in *; [contradiction |].
  destruct (mt_names_by_kind_aux z r) as [ds cs] eqn:Erec.
  destruct Hin as [Heq | Hin].
  - inversion Heq; subst k s. split; intros Hi; rewrite Hi; simpl; left; reflexivity.
  - destruct (IH ns ts Hin) as [IHd IHc]. simpl in *.
    split; intros Hi.
    + destruct (tz_intersects z (ts_data s)); simpl; [right |]; apply IHd; exact Hi.
    + destruct (tz_intersects z (ts_control s)); simpl; [right |]; apply IHc; exact Hi.
Qed.

Theorem mt_taint_names_by_kind_sound : forall Val env ns st z res (m1 m2 : base_id -> Z -> Val) prov cd b p,
  wf_multi st -> wf_tzone z ->
  mt_taint_names_by_kind st z = OTValue res ->
  gamma_multi_prov env ns st m1 m2 prov cd ->
  0 <= b -> in_range env b p ->
  gamma_tzone z b p ->
  (prov b p = Direct -> In ns (direct_taint_names res)) /\
  (prov b p = Indirect -> In ns (direct_taint_names res) \/ In ns (indirect_taint_names res)).
Proof.
  intros Val env ns [| m] z res m1 m2 prov cd b p Hwf Hwz Hres Hg Hb Hr Hz; [discriminate |].
  simpl in Hres. destruct (mt_names_by_kind_aux z (pt_to_list m)) as [ds cs] eqn:Erec.
  inversion Hres; subst res; simpl.
  destruct Hg as (_ & Hprov & _). destruct (Hprov b p Hb Hr) as [Hpd Hpc].
  unfold mt_find_or_empty in Hpd, Hpc.
  destruct (pt_find ns m) as [ts |] eqn:Ef.
  - destruct (proj2 (wf_multi_find _ _ _ Hwf Ef)) as (Htd & Htc & _).
    pose proof (proj2 (pt_to_list_In_iff m (proj1 Hwf) ns ts) Ef) as Hin.
    destruct (mt_names_by_kind_aux_in z (pt_to_list m) ns ts Hin) as [Hd_in Hc_in].
    rewrite Erec in Hd_in, Hc_in. simpl in Hd_in, Hc_in.
    split; intros Ep.
    + apply Hd_in. apply tz_intersects_sound; [exact Hwz | exact Htd | exists b, p; split; [exact Hz | exact (Hpd Ep)]].
    + destruct (Hpc Ep) as [H | H].
      * left. apply Hd_in. apply tz_intersects_sound; [exact Hwz | exact Htd | exists b, p; split; [exact Hz | exact H]].
      * right. apply Hc_in. apply tz_intersects_sound; [exact Hwz | exact Htc | exists b, p; split; [exact Hz | exact H]].
  - split; intros Ep.
    + exfalso. exact (tz_bottom_empty _ _ (Hpd Ep)).
    + exfalso. destruct (Hpc Ep) as [H | H]; exact (tz_bottom_empty _ _ H).
Qed.
