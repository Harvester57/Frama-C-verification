(** * CtSpecialFloat: special-float contract rewriting

    Model of [src/kernel/services/ast_transformations/contract_special_float.ml]
    (active by default, [-warn-special-float non-finite]). A contract
    has default [requires] / [assigns] and behaviors with [assumes],
    [requires], [assigns]; a behavior is *special* when one of its
    ensures states that the result is NaN or infinite. Under the
    warning, calls that would produce a special value are forbidden, so
    the rewritten contract must be BOTH sound AND complete:
    - accept a call [x] if and only if the original contract accepts [x]
      and no special behavior applies (ruling out vacuous
      [requires \false] implementations);
    - allow at most the writes the original contract allows.

    [sf_fixed] handles both branches faithfully:
    - when a single complete/disjoint normal behavior [b] remains, it
      merges [b] into the default behavior while *intersecting* the
      default and behavior [assigns] frames (fixing #249);
    - otherwise it removes the special behaviors and adds
      [requires !assumes_d] for each of them (fixing #248).
    [sf_upstream] adds [requires !req_d || !assumes_d]
    ([contract_special_float.ml:42-49,93-102], #248), and in the merge
    branch replaces the default [assigns] with [b]'s when [b] has an
    [assigns] clause ([contract_special_float.ml:80-88], #249).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes.
Import ListNotations.
Open Scope Z_scope.

Record bhv : Type := mkB {
  b_assumes : Z -> bool;
  b_requires : list (Z -> bool);
  b_special : bool;
  b_assigns : option (list ident)   (* None: WritesAny *)
}.

Record ctr : Type := mkC {
  c_requires : list (Z -> bool);
  c_assigns : option (list ident);
  c_bhvs : list bhv;
  c_cd : bool   (* behaviors complete and disjoint *)
}.

Definition holds_all (rs : list (Z -> bool)) (x : Z) : bool := forallb (fun r => r x) rs.

Definition allows (a : option (list ident)) (y : ident) : bool :=
  match a with None => true | Some l => existsb (Z.eqb y) l end.

Definition intersect_assigns (a1 a2 : option (list ident)) : option (list ident) :=
  match a1, a2 with
  | None, a2 => a2
  | a1, None => a1
  | Some l1, Some l2 => Some (filter (fun y => existsb (Z.eqb y) l2) l1)
  end.

Definition pre (c : ctr) (x : Z) : bool :=
  holds_all (c_requires c) x &&
  forallb (fun b => negb (b_assumes b x) || holds_all (b_requires b) x) (c_bhvs c).

Definition allowed (c : ctr) (x : Z) (y : ident) : bool :=
  allows (c_assigns c) y &&
  forallb (fun b => negb (b_assumes b x) || allows (b_assigns b) y) (c_bhvs c).

Definition no_special (c : ctr) (x : Z) : bool :=
  forallb (fun b => negb (b_special b && b_assumes b x)) (c_bhvs c).

Definition kept (c : ctr) : list bhv := filter (fun b => negb (b_special b)) (c_bhvs c).
Definition removed (c : ctr) : list bhv := filter b_special (c_bhvs c).

(** Semantic well-formedness of [c_cd]: when [c_cd c = true], the
    behaviors cover every state [x] (complete) and whenever a normal
    behavior assumes [x] no special behavior assumes [x] (disjoint). *)
Definition wf_cd (c : ctr) : Prop :=
  c_cd c = true ->
  forall x,
    (exists b, In b (c_bhvs c) /\ b_assumes b x = true) /\
    (forall b1 b2, In b1 (c_bhvs c) -> In b2 (c_bhvs c) ->
       b_special b1 = false -> b_special b2 = true ->
       b_assumes b1 x = true -> b_assumes b2 x = false).

Definition sf_fixed (c : ctr) : ctr :=
  let nonmerge :=
    mkC (c_requires c ++ map (fun d x => negb (b_assumes d x)) (removed c))
        (c_assigns c) (kept c) false in
  match kept c with
  | [b] =>
      if c_cd c then
        mkC (c_requires c ++ b_requires b ++ [b_assumes b])
            (intersect_assigns (c_assigns c) (b_assigns b)) [] true
      else nonmerge
  | _ => nonmerge
  end.

Definition sf_upstream (c : ctr) : ctr :=
  let nonmerge :=
    mkC (c_requires c ++ map (fun d x => negb (holds_all (b_requires d) x) || negb (b_assumes d x)) (removed c))
        (c_assigns c) (kept c) (c_cd c) in
  match kept c with
  | [b] => if c_cd c then
             mkC (c_requires c ++ b_requires b ++ [b_assumes b])
               (match b_assigns b with None => c_assigns c | Some l => Some l end) [] true
           else nonmerge
  | _ => nonmerge
  end.

(** Two-sided soundness and completeness specification: [t] accepts [x]
    if and only if [c] accepts [x] and no special behavior applies, and
    for every accepted [x] allows at most the writes [c] allows. *)
Definition sf_spec (c t : ctr) : Prop :=
  (forall x, pre t x = true <-> pre c x = true /\ no_special c x = true) /\
  (forall x, pre t x = true -> forall y, allowed t x y = true -> allowed c x y = true).

Lemma holds_all_app : forall a b x, holds_all (a ++ b) x = holds_all a x && holds_all b x.
Proof. intros; unfold holds_all; apply forallb_app. Qed.

Lemma allows_intersect : forall a1 a2 y,
  allows (intersect_assigns a1 a2) y = allows a1 y && allows a2 y.
Proof.
  intros [l1|] [l2|] y; simpl; try (rewrite andb_true_r; reflexivity); auto.
  apply eq_true_iff_eq; rewrite !andb_true_iff, !existsb_exists; split.
  - intros (z & Iz & Ez); apply filter_In in Iz; destruct Iz as [Iz1 Iz2].
    apply Z.eqb_eq in Ez; subst z; split; [exists y; split; [exact Iz1|apply Z.eqb_refl]|].
    apply existsb_exists in Iz2; exact Iz2.
  - intros [(z1 & I1 & E1) (z2 & I2 & E2)].
    apply Z.eqb_eq in E1, E2; subst z1 z2.
    exists y; split; [apply filter_In; split; [exact I1|apply existsb_exists; exists y; split; [exact I2|apply Z.eqb_refl]]|apply Z.eqb_refl].
Qed.

Lemma forallb_filter_split : forall (f : bhv -> bool) (p : bhv -> bool) l,
  forallb f (filter (fun b => negb (p b)) l) = true ->
  (forall b, In b l -> p b = true -> f b = true) ->
  forallb f l = true.
Proof.
  intros f p l H1 H2; apply forallb_forall; intros b I.
  destruct (p b) eqn:E; [apply H2; auto|].
  rewrite forallb_forall in H1; apply H1, filter_In; rewrite E; auto.
Qed.

Lemma nonmerge_sound : forall c,
  sf_spec c (mkC (c_requires c ++ map (fun d x => negb (b_assumes d x)) (removed c))
                 (c_assigns c) (kept c) false).
Proof.
  intro c; split.
  - intro x; unfold pre; simpl; rewrite holds_all_app, !andb_true_iff; split.
    + intros [[Hrc Hns] Hk].
      assert (Hrem : forall d, In d (c_bhvs c) -> b_special d = true -> b_assumes d x = false).
      { intros d Id Sp. unfold holds_all in Hns; rewrite forallb_forall in Hns.
        assert (Im : In (fun z => negb (b_assumes d z)) (map (fun d0 z => negb (b_assumes d0 z)) (removed c))).
        { apply (in_map (fun d0 z => negb (b_assumes d0 z)) (removed c) d); apply filter_In; auto. }
        specialize (Hns _ Im); apply negb_true_iff in Hns; exact Hns. }
      split; [split; [exact Hrc|]|].
      * eapply forallb_filter_split with (p := b_special); [exact Hk|].
        intros d Id Sp; rewrite (Hrem d Id Sp); reflexivity.
      * unfold no_special; apply forallb_forall; intros d Id.
        destruct (b_special d) eqn:Sp; simpl; [rewrite (Hrem d Id Sp); reflexivity|reflexivity].
    + intros [[Hrc Hb] Hns]; split; [split; [exact Hrc|]|].
      * unfold holds_all; apply forallb_forall; intros f If.
        apply in_map_iff in If; destruct If as (d & <- & Id).
        apply filter_In in Id; destruct Id as [Id Sp].
        unfold no_special in Hns; rewrite forallb_forall in Hns; specialize (Hns d Id).
        rewrite Sp in Hns; exact Hns.
      * apply forallb_forall; intros b Ib; apply filter_In in Ib; destruct Ib as [Ib _].
        rewrite forallb_forall in Hb; apply Hb; exact Ib.
  - intros x H y Ha; unfold pre in H; simpl in H; rewrite holds_all_app, !andb_true_iff in H.
    destruct H as [[_ Hns] _].
    unfold allowed in *; simpl in *; apply andb_prop in Ha; destruct Ha as [Ha1 Ha2].
    apply andb_true_intro; split; [exact Ha1|].
    eapply forallb_filter_split with (p := b_special); [exact Ha2|].
    intros d Id Sp. unfold holds_all in Hns; rewrite forallb_forall in Hns.
    assert (Im : In (fun z => negb (b_assumes d z)) (map (fun d0 z => negb (b_assumes d0 z)) (removed c))).
    { apply (in_map (fun d0 z => negb (b_assumes d0 z)) (removed c) d); apply filter_In; auto. }
    specialize (Hns _ Im); simpl; rewrite Hns; reflexivity.
Qed.

Theorem sf_fixed_sound : forall c, wf_cd c -> sf_spec c (sf_fixed c).
Proof.
  intros c Wf; unfold sf_fixed.
  destruct (kept c) as [|b [|b2 bs]] eqn:Hk; try (rewrite <- Hk; apply nonmerge_sound).
  destruct (c_cd c) eqn:Cd; [|rewrite <- Hk; apply nonmerge_sound].
  pose proof (Wf Cd) as Wfx.
  assert (Ib : In b (c_bhvs c) /\ b_special b = false).
  { assert (I : In b (kept c)) by (rewrite Hk; left; reflexivity).
    unfold kept in I; apply filter_In in I; destruct I as [I S]; apply negb_true_iff in S; auto. }
  destruct Ib as [Ib Sb].
  assert (OnlyB : forall b', In b' (c_bhvs c) -> b_special b' = false -> b' = b).
  { intros b' Ib' Sb'.
    assert (I : In b' (kept c)) by (unfold kept; apply filter_In; rewrite Sb'; auto).
    rewrite Hk in I; simpl in I; destruct I as [<-|[]]; reflexivity. }
  split.
  - intro x; unfold pre; simpl; rewrite !holds_all_app; simpl; rewrite !andb_true_r, !andb_true_iff; split.
    + intros [Hrc [Hbr Hba]].
      destruct (Wfx x) as [_ Hdisj].
      split; [split; [exact Hrc|]|].
      * apply forallb_forall; intros b' Ib'.
        destruct (b_special b') eqn:Sp'.
        -- rewrite (Hdisj b b' Ib Ib' Sb Sp' Hba); reflexivity.
        -- rewrite (OnlyB b' Ib' Sp'), Hbr, orb_true_r; reflexivity.
      * unfold no_special; apply forallb_forall; intros b' Ib'.
        destruct (b_special b') eqn:Sp'; simpl; [|reflexivity].
        rewrite (Hdisj b b' Ib Ib' Sb Sp' Hba); reflexivity.
    + intros [[Hrc Hb] Hns].
      destruct (Wfx x) as [(b0 & Ib0 & Ha0) _].
      assert (Sb0 : b_special b0 = false).
      { unfold no_special in Hns; rewrite forallb_forall in Hns; specialize (Hns b0 Ib0).
        destruct (b_special b0); simpl in *; [rewrite Ha0 in Hns; discriminate|reflexivity]. }
      pose proof (OnlyB b0 Ib0 Sb0) as Eb0; subst b0.
      rewrite forallb_forall in Hb; specialize (Hb b Ib); rewrite Ha0 in Hb; simpl in Hb.
      auto.
  - intros x H y Ha; unfold pre in H; simpl in H; rewrite !holds_all_app in H; simpl in H;
      rewrite !andb_true_r, !andb_true_iff in H; destruct H as [_ [_ Hba]].
    unfold allowed in *; simpl in *; rewrite andb_true_r, allows_intersect in Ha.
    apply andb_prop in Ha; destruct Ha as [Ha1 Ha2].
    destruct (Wfx x) as [_ Hdisj].
    apply andb_true_intro; split; [exact Ha1|].
    apply forallb_forall; intros b' Ib'.
    destruct (b_special b') eqn:Sp'.
    + rewrite (Hdisj b b' Ib Ib' Sb Sp' Hba); reflexivity.
    + rewrite (OnlyB b' Ib' Sp'), Ha2, orb_true_r; reflexivity.
Qed.
