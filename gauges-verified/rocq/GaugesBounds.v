From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice IvalArith.
From CvalueVerified Require CvalTypes.
From GaugesVerified Require Import GaugesTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Soundness of the primitives of [GaugesTypes.v]:                           *)
(**   1. bounds ([G.Bounds]),                                                 *)
(**   2. displacements ([in_scaled]),                                         *)
(**   3. values, gauges and state accessors (the frozen contract),            *)
(**   4. the map layer ([MV], [MC], [delta_mv], [mv_minus_mc], [forget]).     *)
(** ========================================================================= *)

Ltac gbs :=
  unfold gamma_gb, wf_gb, IvalSpec.bound_le, IvalSpec.bound_ge in *;
  cbn [gb_lo gb_hi option_map opt2] in *.

(** ------------------------------------------------------------------------- *)
(** 1. Bounds                                                                 *)
(** ------------------------------------------------------------------------- *)

Lemma opt_z_eqb_eq : forall o1 o2, opt_z_eqb o1 o2 = true -> o1 = o2.
Proof.
  intros [a|] [b|] E; simpl in E; try discriminate; try reflexivity.
  apply Z.eqb_eq in E. congruence.
Qed.

Lemma opt_z_eqb_refl : forall o, opt_z_eqb o o = true.
Proof.
  intros [a|]; simpl; [apply Z.eqb_refl | reflexivity].
Qed.

Theorem gb_zero_sound : gamma_gb gb_zero 0.
Proof.
  unfold gb_zero. gbs. split; lia.
Qed.

Theorem gb_zero_wf : wf_gb gb_zero.
Proof.
  unfold gb_zero. gbs. lia.
Qed.

Theorem gb_zero_inv : forall x, gamma_gb gb_zero x -> x = 0.
Proof.
  intros x [A B]. unfold gb_zero in *. gbs. lia.
Qed.

Theorem gb_singleton_sound : forall n, gamma_gb (gb_singleton n) n.
Proof.
  intros n. unfold gb_singleton. gbs. split; lia.
Qed.

Theorem gb_singleton_wf : forall n, wf_gb (gb_singleton n).
Proof.
  intros n. unfold gb_singleton. gbs. lia.
Qed.

Theorem gb_singleton_inv : forall n x, gamma_gb (gb_singleton n) x -> x = n.
Proof.
  intros n x [A B]. unfold gb_singleton in *. gbs. lia.
Qed.

Theorem gb_equal_eq : forall b1 b2, gb_equal b1 b2 = true -> b1 = b2.
Proof.
  intros [l1 h1] [l2 h2]. unfold gb_equal. cbn [gb_lo gb_hi]. intro H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  rewrite (opt_z_eqb_eq _ _ H1), (opt_z_eqb_eq _ _ H2). reflexivity.
Qed.

Theorem gb_equal_refl : forall b, gb_equal b b = true.
Proof.
  intros [l h]. unfold gb_equal. cbn [gb_lo gb_hi].
  rewrite !opt_z_eqb_refl. reflexivity.
Qed.

Theorem gb_is_included_sound : forall b1 b2 x,
  gb_is_included b1 b2 = true -> gamma_gb b1 x -> gamma_gb b2 x.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x H [A B];
    unfold gb_is_included in H; cbn [gb_lo gb_hi] in H;
    apply andb_true_iff in H; destruct H as [H1 H2];
    try discriminate;
    try apply Z.leb_le in H1; try apply Z.leb_le in H2;
    gbs; split; try exact I; lia.
Qed.

Theorem gb_add_sound : forall b1 b2 x y,
  gamma_gb b1 x -> gamma_gb b2 y -> gamma_gb (gb_add b1 b2) (x + y).
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x y [A B] [C D];
    unfold gb_add, gb_lift; gbs; split; try exact I; lia.
Qed.

Theorem gb_add_wf : forall b1 b2, wf_gb b1 -> wf_gb b2 -> wf_gb (gb_add b1 b2).
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] A B;
    unfold gb_add, gb_lift; gbs; try exact I; lia.
Qed.

Theorem gb_neg_sound : forall b x, gamma_gb b x -> gamma_gb (gb_neg b) (- x).
Proof.
  intros [[l|] [h|]] x [A B]; unfold gb_neg; gbs; split; try exact I; lia.
Qed.

Theorem gb_neg_wf : forall b, wf_gb b -> wf_gb (gb_neg b).
Proof.
  intros [[l|] [h|]] A; unfold gb_neg; gbs; try exact I; lia.
Qed.

Theorem gb_mul_ct_sound : forall k b x,
  gamma_gb b x -> gamma_gb (gb_mul_ct k b) (k * x).
Proof.
  intros k [[l|] [h|]] x [A B]; unfold gb_mul_ct;
    destruct (Z.leb_spec k 0); gbs; split; try exact I; nia.
Qed.

Theorem gb_mul_ct_wf : forall k b, wf_gb b -> wf_gb (gb_mul_ct k b).
Proof.
  intros k [[l|] [h|]] A; unfold gb_mul_ct;
    destruct (Z.leb_spec k 0); gbs; try exact I; nia.
Qed.

Theorem gb_join_sound_l : forall b1 b2 x, gamma_gb b1 x -> gamma_gb (gb_join b1 b2) x.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x [A B];
    unfold gb_join, gb_lift; gbs; split; try exact I; lia.
Qed.

Theorem gb_join_sound_r : forall b1 b2 x, gamma_gb b2 x -> gamma_gb (gb_join b1 b2) x.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x [A B];
    unfold gb_join, gb_lift; gbs; split; try exact I; lia.
Qed.

Theorem gb_join_wf : forall b1 b2, wf_gb b1 -> wf_gb b2 -> wf_gb (gb_join b1 b2).
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] A B;
    unfold gb_join, gb_lift; gbs; try exact I; lia.
Qed.

(** The join is convex: anything between a point of each side is inside. *)
Lemma gb_join_between : forall A B a b z,
  gamma_gb A a -> gamma_gb B b ->
  (a <= z <= b \/ b <= z <= a) ->
  gamma_gb (gb_join A B) z.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] a b z [P Q] [R S] H;
    unfold gb_join, gb_lift; gbs; split; try exact I; lia.
Qed.

Lemma gb_convex : forall b x y z,
  gamma_gb b x -> gamma_gb b y -> x <= z <= y -> gamma_gb b z.
Proof.
  intros [[l|] [h|]] x y z [A B] [C D] H; gbs; split; try exact I; lia.
Qed.

(** A non-positive number times an element of [b] is in "minus infinity
    times [b]". *)
Lemma gb_mul_neg_inf : forall t b y,
  t <= 0 -> gamma_gb b y ->
  gamma_gb (mk_gb (gb_mul_inf (gb_hi b)) (gb_mul_inf (gb_lo b))) (t * y).
Proof.
  intros t [[l|] [h|]] y Ht [A B]; unfold gb_mul_inf; cbn [gb_lo gb_hi] in *;
    repeat match goal with
           | |- context [Z.eqb ?a 0] => destruct (Z.eqb_spec a 0)
           end;
    gbs; split; try exact I; nia.
Qed.

Lemma gb_mul_pos_inf : forall t b y,
  0 <= t -> gamma_gb b y ->
  gamma_gb (mk_gb (gb_mul_inf (gb_lo b)) (gb_mul_inf (gb_hi b))) (t * y).
Proof.
  intros t [[l|] [h|]] y Ht [A B]; unfold gb_mul_inf; cbn [gb_lo gb_hi] in *;
    repeat match goal with
           | |- context [Z.eqb ?a 0] => destruct (Z.eqb_spec a 0)
           end;
    gbs; split; try exact I; nia.
Qed.

Theorem gb_mul_sound : forall b1 b2 x y,
  gamma_gb b1 x -> gamma_gb b2 y -> gamma_gb (gb_mul b1 b2) (x * y).
Proof.
  intros b1 b2 x y H1 H2. unfold gb_mul. cbv zeta.
  destruct H1 as [L U].
  assert (Ha : exists a, a <= x /\
            gamma_gb (match gb_lo b1 with
                      | None => mk_gb (gb_mul_inf (gb_hi b2)) (gb_mul_inf (gb_lo b2))
                      | Some m => gb_mul_ct m b2
                      end) (a * y)).
  { destruct (gb_lo b1) as [m|].
    - exists m. split; [exact L | apply gb_mul_ct_sound; exact H2].
    - exists (Z.min x 0). split; [lia | apply gb_mul_neg_inf; [lia | exact H2]]. }
  assert (Hb : exists b, x <= b /\
            gamma_gb (match gb_hi b1 with
                      | None => mk_gb (gb_mul_inf (gb_lo b2)) (gb_mul_inf (gb_hi b2))
                      | Some m => gb_mul_ct m b2
                      end) (b * y)).
  { destruct (gb_hi b1) as [m|].
    - exists m. split; [exact U | apply gb_mul_ct_sound; exact H2].
    - exists (Z.max x 0). split; [lia | apply gb_mul_pos_inf; [lia | exact H2]]. }
  destruct Ha as [a [La Ga]]. destruct Hb as [b [Lb Gb]].
  eapply gb_join_between; [exact Ga | exact Gb |].
  destruct (Z.le_gt_cases 0 y); [left | right]; split; nia.
Qed.

Lemma gb_mul_inf_pair_wf : forall b,
  wf_gb (mk_gb (gb_mul_inf (gb_hi b)) (gb_mul_inf (gb_lo b))) /\
  wf_gb (mk_gb (gb_mul_inf (gb_lo b)) (gb_mul_inf (gb_hi b))).
Proof.
  intros [[l|] [h|]]; unfold gb_mul_inf; cbn [gb_lo gb_hi];
    repeat match goal with
           | |- context [Z.eqb ?a 0] => destruct (Z.eqb_spec a 0)
           end;
    gbs; split; try exact I; lia.
Qed.

Theorem gb_mul_wf : forall b1 b2, wf_gb b1 -> wf_gb b2 -> wf_gb (gb_mul b1 b2).
Proof.
  intros b1 b2 H1 H2. unfold gb_mul. cbv zeta.
  destruct (gb_mul_inf_pair_wf b2) as [W1 W2].
  apply gb_join_wf.
  - destruct (gb_lo b1); [apply gb_mul_ct_wf; exact H2 | exact W1].
  - destruct (gb_hi b1); [apply gb_mul_ct_wf; exact H2 | exact W2].
Qed.

Theorem gb_narrow_sound : forall b1 b2 x,
  gamma_gb b1 x -> gamma_gb b2 x ->
  exists b, gb_narrow b1 b2 = Some b /\ gamma_gb b x.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x [A B] [C D];
    unfold gb_narrow; cbn [gb_lo gb_hi] in *;
    repeat match goal with
           | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
           end;
    gbs; try lia;
    (eexists; split; [reflexivity |]); gbs; split; try exact I; lia.
Qed.

Theorem gb_narrow_wf_nb_r : forall b1 b2 b,
  wf_nb b2 -> gb_narrow b1 b2 = Some b -> wf_nb b.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] b [W P] H;
    unfold gb_narrow in H; cbn [gb_lo gb_hi] in *;
    try contradiction;
    repeat match type of H with
           | context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
           end;
    try discriminate;
    inversion H; subst b; clear H;
    unfold wf_nb; gbs; split; try exact I; lia.
Qed.

Theorem gb_narrow_wf : forall b1 b2 b,
  gb_narrow b1 b2 = Some b -> wf_gb b.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] b H;
    unfold gb_narrow in H; cbn [gb_lo gb_hi] in *;
    repeat match type of H with
           | context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
           end;
    try discriminate;
    inversion H; subst b; clear H;
    gbs; try exact I; lia.
Qed.

Theorem gb_to_itv_wf : forall b, wf_gb b -> IvalSpec.wf (gb_to_itv b).
Proof.
  intros b H. unfold gb_to_itv. apply IvalSpec.inject_range_wf. exact H.
Qed.

Theorem gb_to_itv_sound : forall b x, gamma_gb b x -> IvalSpec.gamma (gb_to_itv b) x.
Proof.
  intros b x H. unfold gb_to_itv. apply IvalSpec.inject_range_sound. exact H.
Qed.

Theorem gb_from_itv_sound : forall i x, IvalSpec.gamma i x -> gamma_gb (gb_from_itv i) x.
Proof.
  intros i x [A [B _]]. unfold gb_from_itv. split; assumption.
Qed.

Theorem gb_from_itv_wf : forall i, IvalSpec.wf i -> wf_gb (gb_from_itv i).
Proof.
  intros i [_ [_ [_ [_ H]]]]. unfold gb_from_itv, wf_gb. exact H.
Qed.

(** --- Remaining [Bounds] facts -------------------------------------------- *)

Theorem gb_inject_range_sound_l : forall n1 n2, gamma_gb (gb_inject_range n1 n2) n1.
Proof.
  intros n1 n2. unfold gb_inject_range. gbs. split; lia.
Qed.

Theorem gb_inject_range_sound_r : forall n1 n2, gamma_gb (gb_inject_range n1 n2) n2.
Proof.
  intros n1 n2. unfold gb_inject_range. gbs. split; lia.
Qed.

Theorem gb_inject_range_wf : forall n1 n2, wf_gb (gb_inject_range n1 n2).
Proof.
  intros n1 n2. unfold gb_inject_range. gbs. lia.
Qed.

Theorem gb_inject_range_wf_nb : forall n1 n2,
  0 <= n1 -> 0 <= n2 -> wf_nb (gb_inject_range n1 n2).
Proof.
  intros n1 n2 H1 H2. split; [apply gb_inject_range_wf |].
  unfold gb_inject_range. cbn [gb_lo]. lia.
Qed.

Theorem gb_singleton_wf_nb : forall n, 0 <= n -> wf_nb (gb_singleton n).
Proof.
  intros n H. split; [apply gb_singleton_wf | exact H].
Qed.

Theorem gb_enlarge_sound_i : forall i b, gamma_gb (gb_enlarge i b) i.
Proof.
  intros i [[l|] [h|]]; unfold gb_enlarge; gbs; split; try exact I; lia.
Qed.

Lemma gb_join_included_l : forall c1 c2, gb_is_included c1 (gb_join c1 c2) = true.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]];
    unfold gb_is_included, gb_join, gb_lift; cbn [gb_lo gb_hi opt2];
    rewrite ?andb_true_iff, ?Z.leb_le; repeat split; try reflexivity; lia.
Qed.

Lemma gb_join_included_r : forall c1 c2, gb_is_included c2 (gb_join c1 c2) = true.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]];
    unfold gb_is_included, gb_join, gb_lift; cbn [gb_lo gb_hi opt2];
    rewrite ?andb_true_iff, ?Z.leb_le; repeat split; try reflexivity; lia.
Qed.

Lemma gb_is_included_refl : forall c, gb_is_included c c = true.
Proof.
  intros [[l|] [h|]]; unfold gb_is_included; cbn [gb_lo gb_hi];
    rewrite ?Z.leb_refl; reflexivity.
Qed.

Lemma gb_widen_included_r : forall c1 c2,
  gb_is_included c2 (gb_widen None c1 c2) = true.
Proof.
  intros [l1 h1] [l2 h2]. unfold gb_widen, gb_is_included. cbn [gb_lo gb_hi].
  destruct (opt_z_eqb l1 l2) eqn:E1; destruct (opt_z_eqb h1 h2) eqn:E2;
    try (apply opt_z_eqb_eq in E1; subst l1);
    try (apply opt_z_eqb_eq in E2; subst h1);
    destruct l2; destruct h2; rewrite ?Z.leb_refl; reflexivity.
Qed.

Lemma gb_widen_included_l : forall c1 c2,
  gb_is_included c1 (gb_widen None c1 c2) = true.
Proof.
  intros [l1 h1] [l2 h2]. unfold gb_widen, gb_is_included. cbn [gb_lo gb_hi].
  destruct (opt_z_eqb l1 l2); destruct (opt_z_eqb h1 h2);
    destruct l1; destruct h1; rewrite ?Z.leb_refl; reflexivity.
Qed.

Theorem gb_enlarge_sound : forall i b x, gamma_gb b x -> gamma_gb (gb_enlarge i b) x.
Proof.
  intros i [[l|] [h|]] x [A B]; unfold gb_enlarge; gbs; split; try exact I; lia.
Qed.

Theorem gb_enlarge_wf : forall i b, wf_gb b -> wf_gb (gb_enlarge i b).
Proof.
  intros i [[l|] [h|]] W; unfold gb_enlarge; gbs; try exact I; lia.
Qed.

Theorem gb_enlarge_wf_nb : forall i b, 0 <= i -> wf_nb b -> wf_nb (gb_enlarge i b).
Proof.
  intros i [[l|] [h|]] Hi [W P]; unfold gb_enlarge, wf_nb; gbs;
    try contradiction; split; try exact I; lia.
Qed.

Theorem gb_succ_sound : forall b x, gamma_gb b x -> gamma_gb (gb_succ b) (x + 1).
Proof.
  intros [[l|] [h|]] x [A B]; unfold gb_succ; gbs; split; try exact I; lia.
Qed.

Theorem gb_succ_wf : forall b, wf_gb b -> wf_gb (gb_succ b).
Proof.
  intros [[l|] [h|]] W; unfold gb_succ; gbs; try exact I; lia.
Qed.

Theorem gb_succ_wf_nb : forall b, wf_nb b -> wf_nb (gb_succ b).
Proof.
  intros [[l|] [h|]] [W P]; unfold gb_succ, wf_nb; gbs;
    try contradiction; split; try exact I; lia.
Qed.

Theorem gb_join_wf_nb : forall b1 b2, wf_nb b1 -> wf_nb b2 -> wf_nb (gb_join b1 b2).
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] [W1 P1] [W2 P2];
    unfold gb_join, gb_lift, wf_nb; gbs;
    try contradiction; split; try exact I; lia.
Qed.

(** [gb_delta] reorders its ends, so it is well formed whatever its inputs. *)
Theorem gb_delta_wf : forall i1 i2, wf_gb (gb_delta i1 i2).
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]]; unfold gb_delta; gbs; try exact I; lia.
Qed.

(** What [gb_delta] really guarantees: every point [x] of [i2] is a point of
    the result plus a point [k] of [i1], as soon as [i1] is not empty.  It is
    NOT true that every difference [x - k] lies in the result. *)
Theorem gb_delta_sound : forall i1 i2 x,
  wf_gb i1 -> gamma_gb i2 x ->
  exists k, gamma_gb i1 k /\ gamma_gb (gb_delta i1 i2) (x - k).
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x W [A B]; unfold gb_delta; gbs.
  - (* all four ends are finite *)
    destruct (Z.le_gt_cases (l2 - l1) (h2 - h1)) as [Hle | Hgt].
    + destruct (Z.le_gt_cases (x - l1) (h2 - h1)) as [C | C].
      * exists l1. repeat split; lia.
      * exists (x - (h2 - h1)). repeat split; lia.
    + exists (x - (h2 - h1)). repeat split; lia.
  - exists l1. repeat split; try exact I; lia.
  - exists l1. repeat split; try exact I; lia.
  - exists l1. repeat split; try exact I; lia.
  - exists l1. repeat split; try exact I; lia.
  - exists l1. repeat split; try exact I; lia.
  - exists l1. repeat split; try exact I; lia.
  - exists l1. repeat split; try exact I; lia.
  - exists h1. repeat split; try exact I; lia.
  - exists h1. repeat split; try exact I; lia.
  - exists h1. repeat split; try exact I; lia.
  - exists h1. repeat split; try exact I; lia.
  - exists 0. repeat split; exact I.
  - exists 0. repeat split; exact I.
  - exists 0. repeat split; exact I.
  - exists 0. repeat split; exact I.
Qed.

(** Negative witness for the stronger reading: with the coefficient [0 .. 1]
    and the value [0 .. 10] the result is [0 .. 9], and [0 - 1] is not in it. *)
Theorem gb_delta_not_pointwise :
  exists i1 i2 x k,
    wf_gb i1 /\ gamma_gb i2 x /\ gamma_gb i1 k /\ ~ gamma_gb (gb_delta i1 i2) (x - k).
Proof.
  exists (mk_gb (Some 0) (Some 1)), (mk_gb (Some 0) (Some 10)), 0, 1.
  unfold gb_delta. gbs. repeat split; try lia; intros [A B]; lia.
Qed.

(** [gb_widen] does not assume that its first argument is included in the
    second one: both are included in the result, with or without threshold. *)
Theorem gb_widen_sound_l : forall t b1 b2 x,
  gamma_gb b1 x -> gamma_gb (gb_widen t b1 b2) x.
Proof.
  intros t [l1 h1] [l2 h2] x [A B]. unfold gb_widen. split; cbn [gb_lo gb_hi] in *.
  - destruct (opt_z_eqb l1 l2); [exact A | exact I].
  - destruct t as [n|].
    + destruct h1 as [i1|]; [| exact I]. destruct h2 as [i2|]; [| exact I].
      destruct (Z.eqb_spec i1 i2); [exact B |].
      destruct (Z.leb_spec i1 n); destruct (Z.leb_spec i2 n); simpl; try exact I.
      simpl in B. lia.
    + destruct (opt_z_eqb h1 h2); [exact B | exact I].
Qed.

Theorem gb_widen_sound_r : forall t b1 b2 x,
  gamma_gb b2 x -> gamma_gb (gb_widen t b1 b2) x.
Proof.
  intros t [l1 h1] [l2 h2] x [A B]. unfold gb_widen. split; cbn [gb_lo gb_hi] in *.
  - destruct (opt_z_eqb l1 l2) eqn:E; [| exact I].
    apply opt_z_eqb_eq in E. subst l2. exact A.
  - destruct t as [n|].
    + destruct h1 as [i1|]; [| exact I]. destruct h2 as [i2|]; [| exact I].
      destruct (Z.eqb_spec i1 i2); [subst i2; exact B |].
      destruct (Z.leb_spec i1 n); destruct (Z.leb_spec i2 n); simpl; try exact I.
      simpl in B. lia.
    + destruct (opt_z_eqb h1 h2) eqn:E; [| exact I].
      apply opt_z_eqb_eq in E. subst h2. exact B.
Qed.

Theorem gb_widen_wf : forall t b1 b2, wf_gb b1 -> wf_gb b2 -> wf_gb (gb_widen t b1 b2).
Proof.
  intros t [l1 h1] [l2 h2] W1 W2. unfold gb_widen, wf_gb in *. cbn [gb_lo gb_hi] in *.
  destruct (opt_z_eqb l1 l2) eqn:El; [| exact I].
  apply opt_z_eqb_eq in El. subst l2.
  destruct l1 as [l|]; [| exact I].
  destruct t as [n|].
  - destruct h1 as [i1|]; [| exact I]. destruct h2 as [i2|]; [| exact I].
    destruct (Z.eqb_spec i1 i2); [exact W1 |].
    destruct (Z.leb_spec i1 n); destruct (Z.leb_spec i2 n); simpl; try exact I. lia.
  - destruct (opt_z_eqb h1 h2); [exact W1 | exact I].
Qed.

Lemma gb_classify_sign_spec : forall b,
  match gb_classify_sign b with
  | GSContainsZero => Logic.True
  | GSPositive mn mx => gb_lo b = Some mn /\ gb_hi b = mx /\ 0 < mn
  | GSNegative mn mx => gb_lo b = mn /\ gb_hi b = Some mx /\ mx < 0
  end.
Proof.
  intros [[l|] [h|]]; unfold gb_classify_sign; cbn [gb_lo gb_hi];
    repeat match goal with
           | |- context [Z.gtb ?a 0] => destruct (Z.gtb_spec a 0)
           | |- context [Z.ltb ?a 0] => destruct (Z.ltb_spec a 0)
           end;
    try exact I; repeat split; lia.
Qed.

(** A [GSContainsZero] answer is exact when the bounds are well formed. *)
Lemma gb_classify_sign_zero : forall b,
  wf_gb b -> gb_classify_sign b = GSContainsZero -> gamma_gb b 0.
Proof.
  intros [[l|] [h|]] W; unfold gb_classify_sign; cbn [gb_lo gb_hi];
    repeat match goal with
           | |- context [Z.gtb ?a 0] => destruct (Z.gtb_spec a 0)
           | |- context [Z.ltb ?a 0] => destruct (Z.ltb_spec a 0)
           end;
    intro E; try discriminate; gbs; split; try exact I; lia.
Qed.

Lemma div_towards_minus_infty_pos : forall x y,
  0 < y ->
  div_towards_minus_infty x y * y <= x < (div_towards_minus_infty x y + 1) * y.
Proof.
  intros x y Hy. unfold div_towards_minus_infty.
  destruct (Z.gtb_spec y 0); [| lia].
  rewrite IvalSpec.ediv_eucl_pos by lia.
  pose proof (Z.div_mod x y ltac:(lia)).
  pose proof (Z.mod_pos_bound x y ltac:(lia)).
  nia.
Qed.

Lemma div_towards_minus_infty_neg : forall x y,
  y < 0 ->
  (div_towards_minus_infty x y + 1) * y < x <= div_towards_minus_infty x y * y.
Proof.
  intros x y Hy. unfold div_towards_minus_infty.
  destruct (Z.gtb_spec y 0); [lia |].
  rewrite IvalSpec.ediv_eucl_pos by lia.
  pose proof (Z.div_mod (- x) (- y) ltac:(lia)).
  pose proof (Z.mod_pos_bound (- x) (- y) ltac:(lia)).
  nia.
Qed.

Lemma div_towards_plus_infty_pos : forall x y,
  0 < y ->
  (div_towards_plus_infty x y - 1) * y < x <= div_towards_plus_infty x y * y.
Proof.
  intros x y Hy. unfold div_towards_plus_infty.
  destruct (Z.ltb_spec y 0); [lia |].
  rewrite IvalSpec.ediv_eucl_neg by lia.
  rewrite Z.opp_involutive.
  pose proof (Z.div_mod (- x) y ltac:(lia)).
  pose proof (Z.mod_pos_bound (- x) y ltac:(lia)).
  nia.
Qed.

Lemma div_towards_plus_infty_neg : forall x y,
  y < 0 ->
  div_towards_plus_infty x y * y <= x < (div_towards_plus_infty x y - 1) * y.
Proof.
  intros x y Hy. unfold div_towards_plus_infty.
  destruct (Z.ltb_spec y 0); [| lia].
  rewrite IvalSpec.ediv_eucl_neg by lia.
  pose proof (Z.div_mod x (- y) ltac:(lia)).
  pose proof (Z.mod_pos_bound x (- y) ltac:(lia)).
  nia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Displacements                                                          *)
(** ------------------------------------------------------------------------- *)

Ltac iss :=
  unfold in_scaled in *; cbn [gb_lo gb_hi option_map opt2] in *.

Theorem in_scaled_zero : forall lam, in_scaled lam gb_zero 0.
Proof.
  intros lam. unfold gb_zero. iss. repeat split; lia.
Qed.

Theorem in_scaled_zero_inv : forall lam d, in_scaled lam gb_zero d -> d = 0.
Proof.
  intros lam d H. unfold gb_zero in H. iss. lia.
Qed.

Theorem in_scaled_add : forall lam c1 c2 d1 d2,
  in_scaled lam c1 d1 -> in_scaled lam c2 d2 -> in_scaled lam (gb_add c1 c2) (d1 + d2).
Proof.
  intros lam [[l1|] [h1|]] [[l2|] [h2|]] d1 d2 [Z1 [A1 B1]] [Z2 [A2 B2]];
    unfold gb_add, gb_lift; iss; repeat split; try exact I; try lia;
    intro E; rewrite (Z1 E), (Z2 E); reflexivity.
Qed.

Theorem in_scaled_neg : forall lam c d,
  in_scaled lam c d -> in_scaled lam (gb_neg c) (- d).
Proof.
  intros lam [[l|] [h|]] d [Z1 [A B]];
    unfold gb_neg; iss; repeat split; try exact I; try lia;
    intro E; rewrite (Z1 E); reflexivity.
Qed.

Theorem in_scaled_mul_ct : forall lam k c d,
  in_scaled lam c d -> in_scaled lam (gb_mul_ct k c) (k * d).
Proof.
  intros lam k [[l|] [h|]] d [Z1 [A B]];
    unfold gb_mul_ct; destruct (Z.leb_spec k 0);
    iss; repeat split; try exact I; try nia;
    intro E; rewrite (Z1 E); lia.
Qed.

(** Displacements are monotone in the coefficient. *)
Theorem in_scaled_mono : forall lam c c' d,
  0 <= lam ->
  (forall k, gamma_gb c k -> gamma_gb c' k) ->
  wf_gb c ->
  in_scaled lam c d -> in_scaled lam c' d.
Proof.
  intros lam [[l|] [h|]] [[l'|] [h'|]] d Hlam Hinc W [Z1 [A B]];
    iss; gbs; repeat split; try exact I; try exact Z1;
    try (pose proof (Hinc l ltac:(split; try exact I; lia)) as [P Q]);
    try (pose proof (Hinc h ltac:(split; try exact I; lia)) as [P' Q']);
    try nia.
  (* the remaining cases have an infinite end on the left and a finite one on
     the right: the inclusion hypothesis is contradictory *)
  all: try (pose proof (Hinc (Z.min l' (h - 1) - 1) ltac:(split; try exact I; lia)) as [P1 Q1]; lia).
  all: try (pose proof (Hinc (Z.max h' (l + 1) + 1) ltac:(split; try exact I; lia)) as [P1 Q1]; lia).
  all: try (pose proof (Hinc (l' - 1) ltac:(split; try exact I; lia)) as [P1 Q1]; lia).
  all: try (pose proof (Hinc (h' + 1) ltac:(split; try exact I; lia)) as [P1 Q1]; lia).
Qed.

Theorem in_scaled_included : forall lam c c' d,
  0 <= lam -> gb_is_included c c' = true ->
  in_scaled lam c d -> in_scaled lam c' d.
Proof.
  intros lam [[l|] [h|]] [[l'|] [h'|]] d Hlam H [Z1 [A B]];
    unfold gb_is_included in H; cbn [gb_lo gb_hi] in H;
    apply andb_true_iff in H; destruct H as [H1 H2];
    try discriminate;
    try apply Z.leb_le in H1; try apply Z.leb_le in H2;
    iss; repeat split; try exact I; try exact Z1; nia.
Qed.

(** The total displacement of one loop lies in [coefficient * counter]. *)
Theorem in_scaled_gb_mul : forall lam nb c d,
  0 <= lam -> gamma_gb nb lam -> in_scaled lam c d -> gamma_gb (gb_mul c nb) d.
Proof.
  intros lam nb c d Hlam Hnb [Hz [Hlo Hhi]]. unfold gb_mul. cbv zeta.
  assert (Ha : exists a, a <= d /\
            gamma_gb (match gb_lo c with
                      | None => mk_gb (gb_mul_inf (gb_hi nb)) (gb_mul_inf (gb_lo nb))
                      | Some m => gb_mul_ct m nb
                      end) a).
  { destruct (gb_lo c) as [m|].
    - exists (m * lam). split; [lia | apply gb_mul_ct_sound; exact Hnb].
    - exists (Z.min d 0 * lam). split.
      + destruct (Z.eq_dec lam 0) as [E | E].
        * rewrite (Hz E). subst lam. lia.
        * nia.
      + apply gb_mul_neg_inf; [lia | exact Hnb]. }
  assert (Hb : exists b, d <= b /\
            gamma_gb (match gb_hi c with
                      | None => mk_gb (gb_mul_inf (gb_lo nb)) (gb_mul_inf (gb_hi nb))
                      | Some m => gb_mul_ct m nb
                      end) b).
  { destruct (gb_hi c) as [m|].
    - exists (m * lam). split; [lia | apply gb_mul_ct_sound; exact Hnb].
    - exists (Z.max d 0 * lam). split.
      + destruct (Z.eq_dec lam 0) as [E | E].
        * rewrite (Hz E). subst lam. lia.
        * nia.
      + apply gb_mul_pos_inf; [lia | exact Hnb]. }
  destruct Ha as [a [La Ga]]. destruct Hb as [b [Lb Gb]].
  eapply gb_join_between; [exact Ga | exact Gb |]. left. lia.
Qed.

(** A displacement is bracketed by two "constant slope" displacements. *)
Lemma in_scaled_witness : forall lam c d,
  wf_gb c -> 0 <= lam -> in_scaled lam c d ->
  exists k1 k2, gamma_gb c k1 /\ gamma_gb c k2 /\ lam * k1 <= d <= lam * k2.
Proof.
  intros lam [[l|] [h|]] d W Hlam [Hz [A B]]; iss; gbs.
  - exists l, h. repeat split; lia.
  - exists l, (Z.max l (Z.max d 0)). repeat split; try exact I; try lia.
    destruct (Z.eq_dec lam 0) as [E | E]; [rewrite (Hz E); subst lam; lia | nia].
  - exists (Z.min h (Z.min d 0)), h. repeat split; try exact I; try lia.
    destruct (Z.eq_dec lam 0) as [E | E]; [rewrite (Hz E); subst lam; lia | nia].
  - exists (Z.min d 0), (Z.max d 0). repeat split; try exact I.
    + destruct (Z.eq_dec lam 0) as [E | E]; [rewrite (Hz E); subst lam; lia | nia].
    + destruct (Z.eq_dec lam 0) as [E | E]; [rewrite (Hz E); subst lam; lia | nia].
Qed.

(** The same fact with the counter first, as [forget] computes it.  This order
    needs a non-empty coefficient. *)
Theorem in_scaled_gb_mul_nb : forall lam nb c d,
  wf_gb c -> 0 <= lam -> gamma_gb nb lam -> in_scaled lam c d ->
  gamma_gb (gb_mul nb c) d.
Proof.
  intros lam nb c d W Hlam Hnb Hd.
  destruct (in_scaled_witness lam c d W Hlam Hd) as [k1 [k2 [G1 [G2 Hb]]]].
  eapply gb_convex; [| | exact Hb]; apply gb_mul_sound; assumption.
Qed.

(** One more iteration: add one step [k] of the coefficient. *)
Theorem in_scaled_succ : forall lam c d k,
  0 <= lam -> in_scaled lam c d -> gamma_gb c k -> in_scaled (lam + 1) c (d + k).
Proof.
  intros lam [[l|] [h|]] d k Hlam [Hz [A B]] [C D]; iss; gbs;
    repeat split; try exact I; try lia.
Qed.

(** Before the first iteration nothing has moved. *)
Theorem in_scaled_0 : forall c, in_scaled 0 c 0.
Proof.
  intros [[l|] [h|]]; iss; repeat split; try exact I; lia.
Qed.

(** Backward reduction of the number of iterations. *)
Theorem gb_backward_nb_sound : forall c r lam d,
  0 <= lam -> in_scaled lam c d -> gamma_gb r d ->
  gamma_gb (gb_backward_nb c r) lam.
Proof.
  intros c r lam d Hlam [Hz [Hlo Hhi]] [Rlo Rhi].
  unfold gb_backward_nb. split; cbn [gb_lo gb_hi]; unfold IvalSpec.bound_le, IvalSpec.bound_ge in *.
  - (* lower end *)
    pose proof (gb_classify_sign_spec r) as Hs.
    destruct (gb_classify_sign r) as [| minr mxr | mnr maxr].
    + exact Hlam.
    + destruct Hs as [E1 [E2 P]]. rewrite E1 in Rlo.
      destruct (gb_hi c) as [maxb|]; [| exact Hlam].
      destruct (Z.gtb_spec maxb 0); [| exact I].
      pose proof (div_towards_plus_infty_pos minr maxb ltac:(lia)). nia.
    + destruct Hs as [E1 [E2 P]]. rewrite E2 in Rhi.
      destruct (gb_lo c) as [minb|]; [| exact Hlam].
      destruct (Z.ltb_spec minb 0); [| exact I].
      pose proof (div_towards_plus_infty_neg maxr minb ltac:(lia)). nia.
  - (* upper end *)
    pose proof (gb_classify_sign_spec c) as Hs.
    destruct (gb_classify_sign c) as [| minb mxb | mnb maxb].
    + exact I.
    + destruct Hs as [E1 [E2 P]]. rewrite E1 in Hlo.
      destruct (gb_hi r) as [maxr|]; [| exact I].
      destruct (Z.gtb_spec maxr 0).
      * pose proof (div_towards_minus_infty_pos maxr minb ltac:(lia)). nia.
      * nia.
    + destruct Hs as [E1 [E2 P]]. rewrite E2 in Hhi.
      destruct (gb_lo r) as [minr|]; [| exact I].
      destruct (Z.ltb_spec minr 0).
      * pose proof (div_towards_minus_infty_neg minr maxb ltac:(lia)). nia.
      * nia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Values                                                                 *)
(** ------------------------------------------------------------------------- *)

Ltac gvs :=
  unfold gamma_gv, wf_gv in *; cbn [gv_base gv_itv fst snd] in *.

Theorem gv_of_int_wf : forall z, wf_gv (gv_of_int z).
Proof.
  intros z. unfold gv_of_int. gvs. apply IvalSpec.inject_singleton_wf.
Qed.

Theorem gv_of_int_sound : forall z, gamma_gv (gv_of_int z) (base_null, z).
Proof.
  intros z. unfold gv_of_int. gvs. split; [reflexivity |].
  apply IvalSpec.inject_singleton_sound. reflexivity.
Qed.

Theorem gv_add_wf : forall v1 v2 v,
  wf_gv v1 -> wf_gv v2 -> gv_add v1 v2 = Some v -> wf_gv v.
Proof.
  intros v1 v2 v W1 W2 H. unfold gv_add in H.
  destruct (Z.eqb (gv_base v1) base_null).
  - inversion H; subst v. gvs. apply IvalArith.add_wf; assumption.
  - destruct (Z.eqb (gv_base v2) base_null); [| discriminate].
    inversion H; subst v. gvs. apply IvalArith.add_wf; assumption.
Qed.

Theorem gv_add_sound : forall v1 v2 v c1 c2,
  wf_gv v1 -> wf_gv v2 -> gv_add v1 v2 = Some v ->
  gamma_gv v1 c1 -> gamma_gv v2 c2 -> gamma_gv v (gc_add c1 c2).
Proof.
  intros v1 v2 v [b1 z1] [b2 z2] W1 W2 H [B1 G1] [B2 G2].
  unfold gc_add. cbn [fst snd] in *. subst b1 b2.
  unfold gv_add in H.
  destruct (Z.eqb_spec (gv_base v1) base_null) as [E | E].
  - inversion H; subst v. gvs. split; [reflexivity |].
    apply IvalArith.add_sound; assumption.
  - destruct (Z.eqb_spec (gv_base v2) base_null) as [E2 | E2]; [| discriminate].
    inversion H; subst v. gvs. split; [reflexivity |].
    apply IvalArith.add_sound; assumption.
Qed.

Theorem gv_neg_wf : forall v v', wf_gv v -> gv_neg v = Some v' -> wf_gv v'.
Proof.
  intros v v' W H. unfold gv_neg in H.
  destruct (Z.eqb (gv_base v) base_null); [| discriminate].
  inversion H; subst v'. gvs. apply IvalArith.neg_wf; assumption.
Qed.

Theorem gv_neg_sound : forall v v' c,
  wf_gv v -> gv_neg v = Some v' -> gamma_gv v c -> gamma_gv v' (gc_neg c).
Proof.
  intros v v' [b z] W H [B G]. unfold gc_neg. cbn [fst snd] in *. subst b.
  unfold gv_neg in H.
  destruct (Z.eqb_spec (gv_base v) base_null) as [E | E]; [| discriminate].
  inversion H; subst v'. gvs. split; [exact E |].
  apply IvalArith.neg_sound; assumption.
Qed.

Theorem gv_scale_wf : forall k v v', wf_gv v -> gv_scale k v = Some v' -> wf_gv v'.
Proof.
  intros k v v' W H. unfold gv_scale in H.
  destruct (Z.eqb (gv_base v) base_null); [| discriminate].
  inversion H; subst v'. gvs. apply IvalArith.scale_wf; assumption.
Qed.

Theorem gv_scale_sound : forall k v v' c,
  wf_gv v -> gv_scale k v = Some v' -> gamma_gv v c -> gamma_gv v' (gc_scale k c).
Proof.
  intros k v v' [b z] W H [B G]. unfold gc_scale. cbn [fst snd] in *. subst b.
  unfold gv_scale in H.
  destruct (Z.eqb_spec (gv_base v) base_null) as [E | E]; [| discriminate].
  inversion H; subst v'. gvs. split; [exact E |].
  apply IvalArith.scale_sound; assumption.
Qed.

Lemma gv_scale_base : forall k v v',
  gv_scale k v = Some v' -> gv_base v = base_null /\ gv_base v' = base_null.
Proof.
  intros k v v' H. unfold gv_scale in H.
  destruct (Z.eqb_spec (gv_base v) base_null) as [E | E]; [| discriminate].
  inversion H; subst v'. split; [exact E | reflexivity].
Qed.

Theorem gv_shift_wf : forall v b, wf_gv v -> wf_gb b -> wf_gv (gv_shift v b).
Proof.
  intros v b W Wb. unfold gv_shift. gvs.
  apply IvalArith.add_wf; [exact W | apply gb_to_itv_wf; exact Wb].
Qed.

Theorem gv_shift_sound : forall v b bb z d,
  wf_gv v -> wf_gb b -> gamma_gv v (bb, z) -> gamma_gb b d ->
  gamma_gv (gv_shift v b) (bb, z + d).
Proof.
  intros v b bb z d W Wb [B G] Hd. unfold gv_shift. gvs. split; [exact B |].
  apply IvalArith.add_sound;
    [exact W | apply gb_to_itv_wf; exact Wb | exact G | apply gb_to_itv_sound; exact Hd].
Qed.

Theorem gv_project_int_sound : forall v k c,
  gv_project_int v = Some k -> gamma_gv v c -> c = (base_null, k).
Proof.
  intros v k [b z] H [B G]. cbn [fst snd] in *. unfold gv_project_int in H.
  destruct (Z.eqb_spec (gv_base v) base_null) as [E | E]; [| discriminate].
  destruct G as [L [U _]].
  destruct (IvalSpec.min (gv_itv v)) as [a|]; [| discriminate].
  destruct (IvalSpec.max (gv_itv v)) as [a'|]; [| discriminate].
  destruct (Z.eqb_spec a a') as [Ea | Ea]; [| discriminate].
  injection H as Hk. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *.
  f_equal; [congruence | lia].
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Gauges                                                                 *)
(** ------------------------------------------------------------------------- *)

Lemma sum_list_cons : forall d q, sum_list (d :: q) = d + sum_list q.
Proof.
  reflexivity.
Qed.

Lemma disp_ok_length : forall lams cs ds, disp_ok cs lams ds -> length ds = length lams.
Proof.
  induction lams as [| lam lq IH]; intros cs [| d dq] H; cbn [disp_ok] in H;
    try contradiction; [reflexivity |].
  destruct H as [_ H]. cbn [length]. rewrite (IH _ _ H). reflexivity.
Qed.

Lemma disp_ok_nil_sum : forall lams ds, disp_ok [] lams ds -> sum_list ds = 0.
Proof.
  induction lams as [| lam lq IH]; intros [| d dq] H; cbn [disp_ok hd tl] in H;
    try contradiction; [reflexivity |].
  destruct H as [H1 H2]. apply in_scaled_zero_inv in H1.
  rewrite sum_list_cons, (IH _ H2). lia.
Qed.

Lemma disp_ok_nil_zeros : forall lams,
  disp_ok [] lams (map (fun _ : Z => 0) lams) /\
  sum_list (map (fun _ : Z => 0) lams) = 0.
Proof.
  induction lams as [| lam lq [IH1 IH2]]; cbn [map disp_ok hd tl].
  - split; [exact I | reflexivity].
  - split; [split; [apply in_scaled_zero | exact IH1] |].
    rewrite sum_list_cons, IH2. reflexivity.
Qed.

Lemma disp_ok_map2_add : forall lams cs1 cs2 ds1 ds2,
  disp_ok cs1 lams ds1 -> disp_ok cs2 lams ds2 ->
  exists ds,
    disp_ok (coeffs_map2 gb_add cs1 cs2) lams ds /\
    sum_list ds = sum_list ds1 + sum_list ds2.
Proof.
  induction lams as [| lam lq IH]; intros cs1 cs2 [| d1 q1] [| d2 q2] H1 H2;
    cbn [disp_ok] in H1, H2; try contradiction.
  - exists []. split; [exact I | reflexivity].
  - destruct cs1 as [| c1 r1].
    + exists (d2 :: q2). split.
      * destruct cs2; exact H2.
      * rewrite (disp_ok_nil_sum (lam :: lq) (d1 :: q1) H1). lia.
    + destruct cs2 as [| c2 r2].
      * exists (d1 :: q1). split.
        -- exact H1.
        -- rewrite (disp_ok_nil_sum (lam :: lq) (d2 :: q2) H2). lia.
      * cbn [hd tl] in H1, H2. destruct H1 as [A1 B1]. destruct H2 as [A2 B2].
        destruct (IH r1 r2 q1 q2 B1 B2) as [ds [D S]].
        exists ((d1 + d2) :: ds). cbn [coeffs_map2 disp_ok hd tl]. split.
        -- split; [apply in_scaled_add; assumption | exact D].
        -- rewrite !sum_list_cons, S. lia.
Qed.

Lemma disp_ok_map : forall (f : gbounds -> gbounds) (g : Z -> Z),
  (forall lam c d, in_scaled lam c d -> in_scaled lam (f c) (g d)) ->
  (forall lam d, in_scaled lam gb_zero d -> in_scaled lam gb_zero (g d)) ->
  forall lams cs ds, disp_ok cs lams ds -> disp_ok (map f cs) lams (map g ds).
Proof.
  intros f g Hf Hz.
  induction lams as [| lam lq IH]; intros cs [| d dq] H; cbn [disp_ok] in H;
    try contradiction; cbn [map disp_ok]; [exact I |].
  destruct H as [H1 H2]. split.
  - destruct cs as [| c r]; cbn [map hd] in *; [apply Hz | apply Hf]; exact H1.
  - replace (tl (map f cs)) with (map f (tl cs)) by (destruct cs; reflexivity).
    apply IH. exact H2.
Qed.

Lemma sum_list_map_opp : forall ds, sum_list (map Z.opp ds) = - sum_list ds.
Proof.
  induction ds as [| d q IH]; cbn [map]; [reflexivity |].
  rewrite !sum_list_cons, IH. lia.
Qed.

Lemma sum_list_map_mul : forall k ds, sum_list (map (Z.mul k) ds) = k * sum_list ds.
Proof.
  induction ds as [| d q IH]; cbn [map]; [unfold sum_list; simpl; lia |].
  rewrite !sum_list_cons, IH. lia.
Qed.

Lemma coeffs_map2_wf : forall l1 l2,
  Forall wf_gb l1 -> Forall wf_gb l2 -> Forall wf_gb (coeffs_map2 gb_add l1 l2).
Proof.
  induction l1 as [| a q IH]; intros l2 W1 W2; [exact W2 |].
  destruct l2 as [| b r]; [exact W1 |].
  cbn [coeffs_map2]. inversion W1; subst. inversion W2; subst.
  constructor; [apply gb_add_wf; assumption | apply IH; assumption].
Qed.

Lemma Forall_map_wf : forall (f : gbounds -> gbounds) l,
  (forall b, wf_gb b -> wf_gb (f b)) -> Forall wf_gb l -> Forall wf_gb (map f l).
Proof.
  intros f l Hf W. induction W; cbn [map]; constructor; auto.
Qed.

Theorem gauge_ct_wf : forall v, wf_gv v -> wf_gauge (gauge_ct v).
Proof.
  intros v W. split; [exact W | constructor].
Qed.

Theorem gauge_ct_sound : forall lams v c,
  gamma_gv v c -> gamma_gauge lams (gauge_ct v) c.
Proof.
  intros lams v [b z] H. destruct (disp_ok_nil_zeros lams) as [D S].
  exists z, (map (fun _ : Z => 0) lams). cbn [gauge_ct g_ct g_coeffs fst snd].
  split; [exact H | split; [exact D | rewrite S; lia]].
Qed.

Theorem gauge_add_wf : forall g1 g2 g,
  wf_gauge g1 -> wf_gauge g2 -> gauge_add g1 g2 = Some g -> wf_gauge g.
Proof.
  intros g1 g2 g [W1 C1] [W2 C2] H. unfold gauge_add in H.
  destruct (gv_add (g_ct g1) (g_ct g2)) as [v|] eqn:E; [| discriminate].
  inversion H; subst g. split; cbn [g_ct g_coeffs].
  - exact (gv_add_wf _ _ _ W1 W2 E).
  - apply coeffs_map2_wf; assumption.
Qed.

Theorem gauge_add_sound : forall lams g1 g2 g c1 c2,
  wf_gauge g1 -> wf_gauge g2 -> gauge_add g1 g2 = Some g ->
  gamma_gauge lams g1 c1 -> gamma_gauge lams g2 c2 ->
  gamma_gauge lams g (gc_add c1 c2).
Proof.
  intros lams g1 g2 g c1 c2 [W1 _] [W2 _] H
         [x1 [ds1 [G1 [D1 S1]]]] [x2 [ds2 [G2 [D2 S2]]]].
  unfold gauge_add in H.
  destruct (gv_add (g_ct g1) (g_ct g2)) as [v|] eqn:E; [| discriminate].
  inversion H; subst g; clear H.
  destruct (disp_ok_map2_add _ _ _ _ _ D1 D2) as [ds [D S]].
  exists (x1 + x2), ds. cbn [g_ct g_coeffs].
  pose proof (gv_add_sound _ _ _ _ _ W1 W2 E G1 G2) as P.
  unfold gc_add in *. cbn [fst snd] in *.
  split; [exact P | split; [exact D | lia]].
Qed.

Theorem gauge_neg_wf : forall g g', wf_gauge g -> gauge_neg g = Some g' -> wf_gauge g'.
Proof.
  intros g g' [W C] H. unfold gauge_neg in H.
  destruct (gv_neg (g_ct g)) as [v|] eqn:E; [| discriminate].
  inversion H; subst g'. split; cbn [g_ct g_coeffs].
  - eapply gv_neg_wf; eassumption.
  - apply Forall_map_wf; [exact gb_neg_wf | exact C].
Qed.

Theorem gauge_neg_sound : forall lams g g' c,
  wf_gauge g -> gauge_neg g = Some g' ->
  gamma_gauge lams g c -> gamma_gauge lams g' (gc_neg c).
Proof.
  intros lams g g' c [W _] H [x [ds [G [D S]]]]. unfold gauge_neg in H.
  destruct (gv_neg (g_ct g)) as [v|] eqn:E; [| discriminate].
  inversion H; subst g'; clear H.
  exists (- x), (map Z.opp ds). cbn [g_ct g_coeffs].
  pose proof (gv_neg_sound _ _ _ W E G) as P.
  unfold gc_neg in *. cbn [fst snd] in *.
  split; [exact P | split].
  - apply disp_ok_map; [exact in_scaled_neg | | exact D].
    intros lam d Hd. apply in_scaled_zero_inv in Hd. subst d. apply in_scaled_zero.
  - rewrite sum_list_map_opp. lia.
Qed.

Theorem gauge_mul_ct_wf : forall k g g',
  wf_gauge g -> gauge_mul_ct k g = Some g' -> wf_gauge g'.
Proof.
  intros k g g' [W C] H. unfold gauge_mul_ct in H.
  destruct (gv_scale k (g_ct g)) as [v|] eqn:E; [| discriminate].
  inversion H; subst g'. split; cbn [g_ct g_coeffs].
  - eapply gv_scale_wf; eassumption.
  - apply Forall_map_wf; [exact (gb_mul_ct_wf k) | exact C].
Qed.

Theorem gauge_mul_ct_sound : forall lams k g g' c,
  wf_gauge g -> gauge_mul_ct k g = Some g' ->
  gamma_gauge lams g c -> gamma_gauge lams g' (gc_scale k c).
Proof.
  intros lams k g g' c [W _] H [x [ds [G [D S]]]]. unfold gauge_mul_ct in H.
  destruct (gv_scale k (g_ct g)) as [v|] eqn:E; [| discriminate].
  inversion H; subst g'; clear H.
  exists (k * x), (map (Z.mul k) ds). cbn [g_ct g_coeffs].
  pose proof (gv_scale_sound _ _ _ _ W E G) as P.
  unfold gc_scale in *. cbn [fst snd] in *.
  split; [exact P | split].
  - apply disp_ok_map; [exact (fun lam => in_scaled_mul_ct lam k) | | exact D].
    intros lam d Hd. apply in_scaled_zero_inv in Hd. subst d.
    rewrite Z.mul_0_r. apply in_scaled_zero.
  - rewrite sum_list_map_mul. lia.
Qed.

(** A gauge without coefficients whose constant part is a singleton. *)
Lemma gauge_const_inv : forall lams g k c,
  g_coeffs g = [] -> gv_project_int (g_ct g) = Some k ->
  gamma_gauge lams g c -> c = (base_null, k).
Proof.
  intros lams g k [b z] E P [x [ds [G [D S]]]]. cbn [fst snd] in *.
  rewrite E in D. pose proof (disp_ok_nil_sum _ _ D) as Z0.
  pose proof (gv_project_int_sound _ _ _ P G) as Q.
  injection Q as Q1 Q2. f_equal; [exact Q1 | lia].
Qed.

Lemma gauge_mul_ct_base : forall lams k g g' c,
  gauge_mul_ct k g = Some g' -> gamma_gauge lams g c -> fst c = base_null.
Proof.
  intros lams k g g' c H [x [ds [[B _] _]]]. unfold gauge_mul_ct in H.
  destruct (gv_scale k (g_ct g)) as [v|] eqn:E; [| discriminate].
  destruct (gv_scale_base _ _ _ E) as [E1 _]. cbn [fst] in B. congruence.
Qed.

Theorem gauge_mul_wf : forall g1 g2 g,
  wf_gauge g1 -> wf_gauge g2 -> gauge_mul g1 g2 = Some g -> wf_gauge g.
Proof.
  intros g1 g2 g W1 W2 H. unfold gauge_mul in H.
  destruct (g_coeffs g1) as [| a1 r1].
  - destruct (gv_project_int (g_ct g1)) as [k|]; [| discriminate].
    exact (gauge_mul_ct_wf _ _ _ W2 H).
  - destruct (g_coeffs g2) as [| a2 r2]; [| discriminate].
    destruct (gv_project_int (g_ct g2)) as [k|]; [| discriminate].
    exact (gauge_mul_ct_wf _ _ _ W1 H).
Qed.

Theorem gauge_mul_sound : forall lams g1 g2 g c1 c2,
  wf_gauge g1 -> wf_gauge g2 -> gauge_mul g1 g2 = Some g ->
  gamma_gauge lams g1 c1 -> gamma_gauge lams g2 c2 ->
  gamma_gauge lams g (base_null, snd c1 * snd c2).
Proof.
  intros lams g1 g2 g c1 c2 W1 W2 H G1 G2. unfold gauge_mul in H.
  destruct (g_coeffs g1) as [| a1 r1] eqn:E1.
  - destruct (gv_project_int (g_ct g1)) as [k|] eqn:P; [| discriminate].
    pose proof (gauge_const_inv _ _ _ _ E1 P G1) as C1. subst c1.
    pose proof (gauge_mul_ct_base _ _ _ _ _ H G2) as B2.
    pose proof (gauge_mul_ct_sound _ _ _ _ _ W2 H G2) as R.
    unfold gc_scale in R. rewrite B2 in R. exact R.
  - destruct (g_coeffs g2) as [| a2 r2] eqn:E2; [| discriminate].
    destruct (gv_project_int (g_ct g2)) as [k|] eqn:P; [| discriminate].
    pose proof (gauge_const_inv _ _ _ _ E2 P G2) as C2. subst c2.
    pose proof (gauge_mul_ct_base _ _ _ _ _ H G1) as B1.
    pose proof (gauge_mul_ct_sound _ _ _ _ _ W1 H G1) as R.
    unfold gc_scale in R. rewrite B1 in R. cbn [snd].
    rewrite Z.mul_comm. exact R.
Qed.

Theorem gauge_sub_wf : forall g1 g2 g,
  wf_gauge g1 -> wf_gauge g2 -> gauge_sub g1 g2 = Some g -> wf_gauge g.
Proof.
  intros g1 g2 g W1 W2 H. unfold gauge_sub in H.
  destruct (gauge_neg g2) as [n|] eqn:E; [| discriminate].
  eapply gauge_add_wf; [exact W1 | eapply gauge_neg_wf; eassumption | exact H].
Qed.

Theorem gauge_sub_sound : forall lams g1 g2 g c1 c2,
  wf_gauge g1 -> wf_gauge g2 -> gauge_sub g1 g2 = Some g ->
  gamma_gauge lams g1 c1 -> gamma_gauge lams g2 c2 ->
  gamma_gauge lams g (gc_add c1 (gc_neg c2)).
Proof.
  intros lams g1 g2 g c1 c2 W1 W2 H G1 G2. unfold gauge_sub in H.
  destruct (gauge_neg g2) as [n|] eqn:E; [| discriminate].
  eapply gauge_add_sound;
    [exact W1 | eapply gauge_neg_wf; eassumption | exact H | exact G1 |].
  eapply gauge_neg_sound; eassumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. State accessors                                                        *)
(** ------------------------------------------------------------------------- *)

Lemma gamma_loops_nil_inv : forall lams, gamma_loops [] lams -> lams = [].
Proof.
  intros lams H. inversion H. reflexivity.
Qed.

Lemma gamma_loops_cons_inv : forall sl l lams,
  gamma_loops (sl :: l) lams ->
  exists lam lq, lams = lam :: lq /\ gamma_lam (snd sl) lam /\ gamma_loops l lq.
Proof.
  intros sl l lams H. inversion H; subst. eexists. eexists.
  split; [reflexivity | split; assumption].
Qed.

Lemma gamma_loops_cons : forall sl l lam lq,
  gamma_lam (snd sl) lam -> gamma_loops l lq -> gamma_loops (sl :: l) (lam :: lq).
Proof.
  intros sl l lam lq H1 H2. constructor; assumption.
Qed.

Lemma gamma_loops_nonneg : forall l lams,
  gamma_loops l lams -> Forall (fun lam => 0 <= lam) lams.
Proof.
  intros l lams H. induction H as [| sl lam l lq [H0 _] _ IH]; constructor; assumption.
Qed.

Lemma coeff_of_wf : forall b ii, wf_iter_info ii -> wf_gb (coeff_of b ii).
Proof.
  intros b [n | nb coeffs] W; cbn [coeff_of]; [apply gb_zero_wf |].
  destruct W as [_ [_ W]]. destruct (am_find b coeffs) as [c|] eqn:E.
  - exact (W _ _ E).
  - apply gb_zero_wf.
Qed.

Lemma nb_of_wf : forall ii, wf_iter_info ii -> wf_gb (nb_of ii).
Proof.
  intros [n | nb coeffs] W; cbn [nb_of]; [apply gb_singleton_wf |].
  destruct W as [[W _] _]. exact W.
Qed.

Lemma nb_of_wf_nb : forall ii, wf_iter_info ii -> wf_nb (nb_of ii).
Proof.
  intros [n | nb coeffs] W; cbn [nb_of]; [apply gb_singleton_wf_nb; exact W |].
  destruct W as [W _]. exact W.
Qed.

Lemma coeffs_of_wf : forall b l,
  Forall (fun sl => wf_iter_info (snd sl)) l -> Forall wf_gb (coeffs_of b l).
Proof.
  intros b l W. unfold coeffs_of. induction W; cbn [map]; constructor.
  - apply coeff_of_wf. assumption.
  - assumption.
Qed.

Theorem g_extract_gauge_wf : forall s b g,
  wf_gstate s -> g_extract_gauge s b = Some g -> wf_gauge g.
Proof.
  intros s b g [[_ Wm] Wl] H. unfold g_extract_gauge in H.
  destruct (am_find b (gs_mv s)) as [v|] eqn:E; [| discriminate].
  inversion H; subst g. split; cbn [g_ct g_coeffs].
  - exact (Wm _ _ E).
  - apply coeffs_of_wf. exact Wl.
Qed.

Theorem g_extract_gauge_sound : forall s cs b g,
  gamma_gstate s cs -> g_extract_gauge s b = Some g ->
  gamma_gauge (gc_lams cs) g (gc_env cs b).
Proof.
  intros s cs b g [_ Hs] H. unfold g_extract_gauge in H.
  destruct (am_find b (gs_mv s)) as [v|] eqn:E; [| discriminate].
  inversion H; subst g. apply Hs. exact E.
Qed.

Lemma g_eval_shift_wf : forall l cs,
  Forall (fun sl => wf_iter_info (snd sl)) l -> Forall wf_gb cs ->
  wf_gb (g_eval_shift l cs).
Proof.
  induction l as [| [id ii] q IH]; intros [| c qc] Wl Wc; cbn [g_eval_shift];
    try apply gb_zero_wf.
  inversion Wl; subst. inversion Wc; subst.
  apply gb_add_wf; [apply gb_mul_wf; [assumption | apply nb_of_wf; assumption] |].
  apply IH; assumption.
Qed.

Lemma g_eval_shift_sound : forall l lams cs ds,
  gamma_loops l lams -> disp_ok cs lams ds ->
  gamma_gb (g_eval_shift l cs) (sum_list ds).
Proof.
  induction l as [| [id ii] q IH]; intros lams cs ds HL HD.
  - apply gamma_loops_nil_inv in HL. subst lams.
    destruct ds as [| d dq]; [| contradiction].
    destruct cs; cbn [g_eval_shift]; apply gb_zero_sound.
  - apply gamma_loops_cons_inv in HL. destruct HL as [lam [lq [E [[H0 HG] HQ]]]].
    subst lams. cbn [snd] in *.
    destruct ds as [| d dq]; [contradiction |].
    destruct cs as [| c qc].
    + cbn [g_eval_shift]. rewrite (disp_ok_nil_sum _ _ HD). apply gb_zero_sound.
    + cbn [g_eval_shift]. cbn [disp_ok hd tl] in HD. destruct HD as [A B].
      rewrite sum_list_cons. apply gb_add_sound.
      * eapply in_scaled_gb_mul; eassumption.
      * apply IH with (lams := lq); assumption.
Qed.

Theorem g_eval_gauge_wf : forall s g,
  wf_gstate s -> wf_gauge g -> wf_gv (g_eval_gauge s g).
Proof.
  intros s g [_ Wl] [Wv Wc]. unfold g_eval_gauge.
  apply gv_shift_wf; [exact Wv | apply g_eval_shift_wf; assumption].
Qed.

Theorem g_eval_gauge_sound : forall s g lams c,
  wf_gstate s -> wf_gauge g ->
  gamma_loops (gs_loops s) lams -> gamma_gauge lams g c ->
  gamma_gv (g_eval_gauge s g) c.
Proof.
  intros s g lams [b z] [_ Wl] [Wv Wc] HL [x [ds [G [D S]]]].
  cbn [fst snd] in *. subst z. unfold g_eval_gauge.
  apply gv_shift_sound;
    [exact Wv | apply g_eval_shift_wf; assumption | exact G |].
  eapply g_eval_shift_sound; eassumption.
Qed.

Lemma am_add_hc_wf : forall (A : Type) (P : A -> Prop) (intern : ptree A -> ptree A) b v m,
  (forall x, intern x = x) -> am_wf P m -> P v -> am_wf P (am_add_hc intern b v m).
Proof.
  intros A P intern b v m Hintern [Hpt W] Pv. split.
  - apply wf_pt_add_hc; assumption.
  - intros b' v' H. destruct (Z.eq_dec b' b) as [E | E].
    + subst b'. rewrite am_find_add_hc_same in H by assumption. inversion H; subst. exact Pv.
    + rewrite am_find_add_hc_other in H by assumption. exact (W _ _ H).
Qed.

Lemma am_add_wf : forall (A : Type) (P : A -> Prop) b v m,
  am_wf P m -> P v -> am_wf P (am_add b v m).
Proof.
  intros A P b v m W Pv. apply am_add_hc_wf; [auto | exact W | exact Pv].
Qed.

Lemma am_remove_hc_wf : forall (A : Type) (P : A -> Prop) (intern : ptree A -> ptree A) b m,
  (forall x, intern x = x) -> am_wf P m -> am_wf P (am_remove_hc intern b m).
Proof.
  intros A P intern b m Hintern [Hpt W]. split.
  - apply wf_pt_remove_hc; assumption.
  - intros b' v' H. destruct (Z.eq_dec b' b) as [E | E].
    + subst b'. rewrite am_find_remove_hc_same in H by assumption. discriminate.
    + rewrite am_find_remove_hc_other in H by assumption. exact (W _ _ H).
Qed.

Lemma am_remove_wf : forall (A : Type) (P : A -> Prop) b m,
  am_wf P m -> am_wf P (am_remove b m).
Proof.
  intros A P b m W. apply am_remove_hc_wf; [auto | exact W].
Qed.

Lemma g_store_coeffs_wf : forall b l cs l',
  Forall (fun sl => wf_iter_info (snd sl)) l -> Forall wf_gb cs ->
  g_store_coeffs b l cs = Some l' ->
  Forall (fun sl => wf_iter_info (snd sl)) l'.
Proof.
  induction l as [| [id ii] q IH]; intros cs l' Wl Wc H;
    unfold g_store_coeffs in H; cbn [g_store_coeffs_hc] in H.
  - inversion H. constructor.
  - inversion Wl as [| x y Wii Wq]; subst.
    assert (Wtl : Forall wf_gb (tl cs)) by (destruct Wc; [constructor | assumption]).
    assert (Whd : wf_gb (hd gb_zero cs)) by (destruct Wc; [apply gb_zero_wf | assumption]).
    destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q'|] eqn:E; [| discriminate].
    pose proof (IH _ _ Wq Wtl E) as Wq'.
    destruct ii as [n | nb coeffs].
    + destruct (gb_equal (hd gb_zero cs) gb_zero); [| discriminate].
      inversion H; subst. constructor; assumption.
    + inversion H; subst. constructor; [| assumption].
      cbn [snd] in *. destruct Wii as [Wnb Wco]. split; [exact Wnb |].
      apply am_add_hc_wf; [auto | exact Wco | exact Whd].
Qed.

Lemma g_store_coeffs_loops : forall b l cs l' lams,
  g_store_coeffs b l cs = Some l' -> gamma_loops l lams -> gamma_loops l' lams.
Proof.
  induction l as [| [id ii] q IH]; intros cs l' lams H HL;
    unfold g_store_coeffs in H; cbn [g_store_coeffs_hc] in H.
  - inversion H; subst. exact HL.
  - apply gamma_loops_cons_inv in HL. destruct HL as [lam [lq [E [HG HQ]]]]. subst lams.
    destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q'|] eqn:Eq; [| discriminate].
    pose proof (IH _ _ _ Eq HQ) as HQ'.
    destruct ii as [n | nb coeffs].
    + destruct (gb_equal (hd gb_zero cs) gb_zero); [| discriminate].
      inversion H; subst. apply gamma_loops_cons; assumption.
    + inversion H; subst. apply gamma_loops_cons; [exact HG | exact HQ'].
Qed.

Lemma g_store_coeffs_other : forall b b' l cs l',
  Forall (fun sl => wf_iter_info (snd sl)) l ->
  b' <> b -> g_store_coeffs b l cs = Some l' -> coeffs_of b' l' = coeffs_of b' l.
Proof.
  induction l as [| [id ii] q IH]; intros cs l' Wl Hne H;
    unfold g_store_coeffs in H; cbn [g_store_coeffs_hc] in H.
  - inversion H; subst. reflexivity.
  - inversion Wl as [| ? ? Wii Wq]; subst.
    destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q'|] eqn:Eq; [| discriminate].
    pose proof (IH _ _ Wq Hne Eq) as IHq. unfold coeffs_of in *.
    destruct ii as [n | nb coeffs].
    + destruct (gb_equal (hd gb_zero cs) gb_zero); [| discriminate].
      inversion H; subst. cbn [map]. rewrite IHq. reflexivity.
    + inversion H; subst. cbn [map snd coeff_of]. rewrite IHq.
      cbn [snd wf_iter_info] in Wii. destruct Wii as [_ [Hpt _]].
      rewrite am_find_add_hc_other by (auto || assumption). reflexivity.
Qed.

Lemma g_store_coeffs_same : forall b l cs l' lams ds,
  Forall (fun sl => wf_iter_info (snd sl)) l ->
  g_store_coeffs b l cs = Some l' -> gamma_loops l lams ->
  disp_ok cs lams ds -> disp_ok (coeffs_of b l') lams ds.
Proof.
  induction l as [| [id ii] q IH]; intros cs l' lams ds Wl H HL HD;
    unfold g_store_coeffs in H; cbn [g_store_coeffs_hc] in H.
  - inversion H; subst. apply gamma_loops_nil_inv in HL. subst lams.
    destruct ds; [exact I | contradiction].
  - inversion Wl as [| ? ? Wii Wq]; subst.
    apply gamma_loops_cons_inv in HL. destruct HL as [lam [lq [E [HG HQ]]]]. subst lams.
    destruct ds as [| d dq]; [contradiction |].
    cbn [disp_ok] in HD. destruct HD as [A B].
    destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q'|] eqn:Eq; [| discriminate].
    pose proof (IH _ _ _ _ Wq Eq HQ B) as IHq. unfold coeffs_of in *.
    destruct ii as [n | nb coeffs].
    + destruct (gb_equal (hd gb_zero cs) gb_zero) eqn:Ez; [| discriminate].
      apply gb_equal_eq in Ez. rewrite Ez in A.
      inversion H; subst. cbn [map disp_ok hd tl snd coeff_of]. split; assumption.
    + inversion H; subst. cbn [map disp_ok hd tl snd coeff_of].
      cbn [snd wf_iter_info] in Wii. destruct Wii as [_ [Hpt _]].
      rewrite am_find_add_hc_same by (auto || assumption). split; assumption.
Qed.

Theorem g_store_gauge_wf : forall b g s s',
  wf_gstate s -> wf_gauge g -> g_store_gauge b g s = Some s' -> wf_gstate s'.
Proof.
  intros b g s s' [Wm Wl] [Wv Wc] H. unfold g_store_gauge, g_store_gauge_hc in H.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b (gs_loops s) (g_coeffs g)) as [l|] eqn:E; [| discriminate].
  inversion H; subst s'. split; cbn [gs_mv gs_loops].
  - apply am_add_hc_wf; [auto | exact Wm | exact Wv].
  - eapply g_store_coeffs_wf; eassumption.
Qed.

Theorem g_store_gauge_sound : forall b g s s' cs c,
  wf_gstate s -> wf_gauge g -> g_store_gauge b g s = Some s' ->
  gamma_gstate s cs -> gamma_gauge (gc_lams cs) g c ->
  gamma_gstate s' (mk_gcs (env_set (gc_env cs) b c) (gc_lams cs)).
Proof.
  intros b g s s' cs c [[Hmv _] Wl] _ H [HL Hs] [x [ds [G [D S]]]].
  unfold g_store_gauge, g_store_gauge_hc in H.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b (gs_loops s) (g_coeffs g)) as [l|] eqn:E; [| discriminate].
  inversion H; subst s'; clear H. split; cbn [gs_mv gs_loops gc_lams gc_env].
  - eapply g_store_coeffs_loops; eassumption.
  - intros b' v Hf. unfold env_set.
    destruct (Z.eqb_spec b' b) as [Eb | Eb].
    + subst b'. rewrite am_find_add_hc_same in Hf by (auto || assumption). inversion Hf; subst v.
      exists x, ds. cbn [g_ct g_coeffs]. split; [exact G | split; [| exact S]].
      eapply g_store_coeffs_same; eassumption.
    + rewrite am_find_add_hc_other in Hf by (auto || assumption).
      rewrite (g_store_coeffs_other _ _ _ _ _ Wl Eb E). apply Hs. exact Hf.
Qed.

(** Loop stacks rewritten pointwise. *)
Lemma gamma_loops_map : forall (f : loop_id * iter_info -> loop_id * iter_info) l lams,
  (forall sl, nb_of (snd (f sl)) = nb_of (snd sl)) ->
  gamma_loops l lams -> gamma_loops (map f l) lams.
Proof.
  intros f l lams Hf H. induction H as [| sl lam l lq Hh _ IH]; cbn [map].
  - constructor.
  - apply gamma_loops_cons; [| exact IH].
    unfold gamma_lam in *. rewrite Hf. exact Hh.
Qed.

Lemma coeffs_of_map_in : forall b (f : loop_id * iter_info -> loop_id * iter_info) l,
  (forall sl, In sl l -> coeff_of b (snd (f sl)) = coeff_of b (snd sl)) ->
  coeffs_of b (map f l) = coeffs_of b l.
Proof.
  intros b f l. induction l as [| sl q IH]; intros Hf; cbn [coeffs_of map].
  - reflexivity.
  - f_equal.
    + apply Hf. left. reflexivity.
    + apply IH. intros x Hin. apply Hf. right. exact Hin.
Qed.

Lemma coeffs_of_map : forall b (f : loop_id * iter_info -> loop_id * iter_info) l,
  (forall sl, coeff_of b (snd (f sl)) = coeff_of b (snd sl)) ->
  coeffs_of b (map f l) = coeffs_of b l.
Proof.
  intros b f l Hf. apply coeffs_of_map_in. intros sl _. exact (Hf sl).
Qed.

Lemma wf_loops_map : forall (f : loop_id * iter_info -> loop_id * iter_info) l,
  (forall sl, wf_iter_info (snd sl) -> wf_iter_info (snd (f sl))) ->
  Forall (fun sl => wf_iter_info (snd sl)) l ->
  Forall (fun sl => wf_iter_info (snd sl)) (map f l).
Proof.
  intros f l Hf W. induction W; cbn [map]; constructor; auto.
Qed.

Theorem g_kill_base_wf : forall b s, wf_gstate s -> wf_gstate (g_kill_base b s).
Proof.
  intros b s [Wm Wl]. split; cbn [g_kill_base g_kill_base_hc gs_mv gs_loops].
  - apply am_remove_hc_wf; [auto | exact Wm].
  - apply wf_loops_map; [| exact Wl].
    intros [id [n | nb coeffs]] W; cbn [snd fst] in *; [exact W |].
    destruct W as [Wn Wc]. split; [exact Wn | apply am_remove_hc_wf; [auto | exact Wc]].
Qed.

(** Pointwise version: the environment may change arbitrarily on [b]. *)
Theorem g_kill_base_sound_gen : forall b s cs env',
  wf_gstate s ->
  gamma_gstate s cs ->
  (forall b', b' <> b -> env' b' = gc_env cs b') ->
  gamma_gstate (g_kill_base b s) (mk_gcs env' (gc_lams cs)).
Proof.
  intros b s cs env' [[Hmv _] Wl] [HL Hs] Henv.
  split; cbn [g_kill_base g_kill_base_hc gs_mv gs_loops gc_lams gc_env].
  - apply gamma_loops_map; [| exact HL].
    intros [id [n | nb coeffs]]; reflexivity.
  - intros b' v Hf.
    destruct (Z.eq_dec b' b) as [E | E].
    + subst b'. rewrite am_find_remove_hc_same in Hf by (auto || assumption). discriminate.
    + rewrite am_find_remove_hc_other in Hf by (auto || assumption).
      rewrite (Henv _ E).
      rewrite coeffs_of_map_in; [apply Hs; exact Hf |].
      intros [id [n | nb coeffs]] Hin; cbn [snd fst coeff_of]; [reflexivity |].
      rewrite Forall_forall in Wl. specialize (Wl (id, MultipleIterations nb coeffs) Hin).
      cbn [snd wf_iter_info] in Wl. destruct Wl as [_ [Hpt _]].
      rewrite am_find_remove_hc_other by (auto || assumption). reflexivity.
Qed.

Theorem g_kill_base_sound : forall b s cs c,
  wf_gstate s ->
  gamma_gstate s cs ->
  gamma_gstate (g_kill_base b s) (mk_gcs (env_set (gc_env cs) b c) (gc_lams cs)).
Proof.
  intros b s cs c Hwf H. apply g_kill_base_sound_gen; [exact Hwf | exact H |].
  intros b' Hne. unfold env_set.
  destruct (Z.eqb_spec b' b); [contradiction | reflexivity].
Qed.

Theorem g_kill_pset_wf : forall ks s,
  wf_pset ks -> wf_gstate s -> wf_gstate (g_kill_pset ks s).
Proof.
  intros ks s Hks [[Hmv Wmv] Wl].
  split; cbn [g_kill_pset g_kill_pset_hc gs_mv gs_loops gh_mv_intern gh_mc_intern gauges_hc_hooks_default].
  - pose proof (pt_diff_with_shape_hc_spec (fun x => x) ks (gs_mv s) (fun _ => eq_refl) Hks Hmv)
      as [Hpt Hfind].
    split; [exact Hpt |].
    intros b v Hf. unfold am_find in Hf. rewrite Hfind in Hf.
    destruct (pt_find b ks); [discriminate | exact (Wmv b v Hf)].
  - apply wf_loops_map; [| exact Wl].
    intros [id [n | nb coeffs]] W; cbn [snd fst] in *; [exact W |].
    destruct W as [Wn [Hpt Wc]]. split; [exact Wn |].
    pose proof (pt_diff_with_shape_hc_spec (fun x => x) ks coeffs (fun _ => eq_refl) Hks Hpt)
      as [Hpt' Hfind].
    split; [exact Hpt' |].
    intros b c Hf. unfold am_find in Hf. rewrite Hfind in Hf.
    destruct (pt_find b ks); [discriminate | exact (Wc b c Hf)].
Qed.

Theorem g_kill_pset_sound : forall ks s cs env',
  wf_pset ks -> wf_gstate s ->
  gamma_gstate s cs ->
  (forall b', ps_mem b' ks = false -> env' b' = gc_env cs b') ->
  gamma_gstate (g_kill_pset ks s) (mk_gcs env' (gc_lams cs)).
Proof.
  intros ks s cs env' Hks [[Hmv _] Wl] [HL Hs] Henv.
  split; cbn [g_kill_pset g_kill_pset_hc gs_mv gs_loops gc_lams gc_env
              gh_mv_intern gh_mc_intern gauges_hc_hooks_default].
  - apply gamma_loops_map; [| exact HL].
    intros [id [n | nb coeffs]]; reflexivity.
  - intros b' v Hf. unfold am_find in Hf.
    rewrite (proj2 (pt_diff_with_shape_hc_spec (fun x => x) ks (gs_mv s) (fun _ => eq_refl) Hks Hmv)) in Hf.
    destruct (pt_find b' ks) as [u|] eqn:Ek; [discriminate |].
    assert (Hmem : ps_mem b' ks = false).
    { unfold ps_mem, pt_mem. rewrite Ek. reflexivity. }
    rewrite (Henv b' Hmem).
    rewrite coeffs_of_map_in; [apply Hs; exact Hf |].
    intros [id [n | nb coeffs]] Hin; cbn [snd fst coeff_of]; [reflexivity |].
    rewrite Forall_forall in Wl. specialize (Wl (id, MultipleIterations nb coeffs) Hin).
    cbn [snd wf_iter_info] in Wl. destruct Wl as [_ [Hpt _]].
    unfold am_find.
    rewrite (proj2 (pt_diff_with_shape_hc_spec (fun x => x) ks coeffs (fun _ => eq_refl) Hks Hpt)).
    rewrite Ek. reflexivity.
Qed.

Theorem g_top_wf : forall s, wf_gstate s -> wf_gstate (g_top s).
Proof.
  intros s [Wm Wl]. split; cbn [g_top gs_mv gs_loops].
  - apply am_wf_empty.
  - apply wf_loops_map; [| exact Wl].
    intros [id [n | nb coeffs]] W; cbn [snd fst] in *; [exact W |].
    destruct W as [Wn Wc]. split; [exact Wn | apply am_wf_empty].
Qed.

Theorem g_top_sound : forall s cs env,
  gamma_gstate s cs -> gamma_gstate (g_top s) (mk_gcs env (gc_lams cs)).
Proof.
  intros s cs env [HL Hs]. split; cbn [g_top gs_mv gs_loops gc_lams gc_env].
  - apply gamma_loops_map; [| exact HL].
    intros [id [n | nb coeffs]]; reflexivity.
  - intros b v H. discriminate H.
Qed.

(** ------------------------------------------------------------------------- *)
(** 6. Patricia tree helpers for MV and MC                                    *)
(** ------------------------------------------------------------------------- *)

Fixpoint pt_forall {V : Type} (p : V -> bool) (t : ptree V) : bool :=
  match t with
  | Empty => true
  | Leaf _ v => p v
  | Branch _ _ l r => pt_forall p l && pt_forall p r
  end.

Lemma pt_forall_iff : forall {V : Type} (p : V -> bool) (t : ptree V),
  wf_ptree t ->
  pt_forall p t = true <-> forall k v, pt_find k t = Some v -> p v = true.
Proof.
  intros V p t Hwf. destruct Hwf as [| t Hne].
  - simpl. split; [intros _ k v H; discriminate | intros _; reflexivity].
  - induction Hne as [k0 v0 | p0 b l r Hb Hp Hmp Hwl IHl Hwr IHr Hbl Hbr Hpl Hpr Htl Htr].
    + simpl. split.
      * intros Hp0 k v Hf. unfold pt_find in Hf. simpl in Hf.
        destruct (Z.eqb k k0); [inversion Hf; subst; exact Hp0 | discriminate].
      * intros H. apply (H k0 v0). unfold pt_find. simpl. rewrite Z.eqb_refl. reflexivity.
    + simpl. rewrite andb_true_iff, IHl, IHr. split.
      * intros [Hl Hr] k v Hf. unfold pt_find in Hf. simpl in Hf.
        destruct (Z.testbit (encode_key k) b); [apply (Hr k v Hf) | apply (Hl k v Hf)].
      * intros H. split; intros k v Hf.
        -- apply (H k v). unfold pt_find. simpl.
           assert (Hne' : wf_ne (Branch p0 b l r)) by (constructor; assumption).
           destruct (wf_ne_find_l p0 b l r Hne' k v Hf) as [_ Hbit].
           rewrite Hbit. exact Hf.
        -- apply (H k v). unfold pt_find. simpl.
           assert (Hne' : wf_ne (Branch p0 b l r)) by (constructor; assumption).
           destruct (wf_ne_find_r p0 b l r Hne' k v Hf) as [_ Hbit].
           rewrite Hbit. exact Hf.
Qed.

Definition gv_eqb (v1 v2 : gval) : bool :=
  Z.eqb (gv_base v1) (gv_base v2) && IvalSpec.itv_eqb (gv_itv v1) (gv_itv v2).

Lemma gv_eqb_eq : forall v1 v2, gv_eqb v1 v2 = true -> v1 = v2.
Proof.
  intros [b1 i1] [b2 i2] H. unfold gv_eqb in H. cbn [gv_base gv_itv] in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply Z.eqb_eq in H1. apply IvalLattice.itv_eqb_eq in H2. congruence.
Qed.

Lemma bound_eqb_refl : forall o, IvalSpec.bound_eqb o o = true.
Proof.
  intros [x|]; simpl; [apply Z.eqb_refl | reflexivity].
Qed.

Lemma gv_eqb_refl : forall v, gv_eqb v v = true.
Proof.
  intros [b [mn mx r m]]. unfold gv_eqb, IvalSpec.itv_eqb. cbn.
  rewrite Z.eqb_refl, !bound_eqb_refl, !Z.eqb_refl. reflexivity.
Qed.

Lemma gv_eqb_iff : forall v1 v2, gv_eqb v1 v2 = true <-> v1 = v2.
Proof.
  intros v1 v2. split; [apply gv_eqb_eq | intro E; subst; apply gv_eqb_refl].
Qed.

Lemma gb_equal_iff : forall b1 b2, gb_equal b1 b2 = true <-> b1 = b2.
Proof.
  intros b1 b2. split; [apply gb_equal_eq | intro E; subst; apply gb_equal_refl].
Qed.

(** ------------------------------------------------------------------------- *)
(** 7. [MV]: Patricia maps from bases to values                               *)
(** ------------------------------------------------------------------------- *)

(** [decide] of [join_same_lambda]: the join is kept only when both values
    live in the same base (invariant 2.1). *)
Definition gv_join_same (v1 v2 : gval) : option gval :=
  if Z.eqb (gv_base v1) (gv_base v2)
  then Some (mk_gv (gv_base v1) (IvalLattice.join (gv_itv v1) (gv_itv v2)))
  else None.

Definition gv_join_same_idem (v1 v2 : gval) : option gval :=
  if gv_eqb v1 v2 then Some v1 else gv_join_same v1 v2.

Theorem gv_join_same_wf : forall v1 v2 v,
  wf_gv v1 -> wf_gv v2 -> gv_join_same v1 v2 = Some v -> wf_gv v.
Proof.
  intros v1 v2 v W1 W2 H. unfold gv_join_same in H.
  destruct (Z.eqb (gv_base v1) (gv_base v2)); [| discriminate].
  inversion H; subst v. gvs. apply IvalLattice.join_wf; assumption.
Qed.

Theorem gv_join_same_sound_l : forall v1 v2 v c,
  wf_gv v1 -> wf_gv v2 -> gv_join_same v1 v2 = Some v ->
  gamma_gv v1 c -> gamma_gv v c.
Proof.
  intros v1 v2 v c W1 W2 H [B G]. unfold gv_join_same in H.
  destruct (Z.eqb_spec (gv_base v1) (gv_base v2)) as [E | E]; [| discriminate].
  inversion H; subst v. gvs. split; [exact B |].
  apply IvalLattice.join_sound_l; assumption.
Qed.

Theorem gv_join_same_sound_r : forall v1 v2 v c,
  wf_gv v1 -> wf_gv v2 -> gv_join_same v1 v2 = Some v ->
  gamma_gv v2 c -> gamma_gv v c.
Proof.
  intros v1 v2 v c W1 W2 H [B G]. unfold gv_join_same in H.
  destruct (Z.eqb_spec (gv_base v1) (gv_base v2)) as [E | E]; [| discriminate].
  inversion H; subst v. gvs. split; [congruence |].
  apply IvalLattice.join_sound_r; assumption.
Qed.

Lemma gv_join_same_idem_wf : forall v1 v2 v,
  wf_gv v1 -> wf_gv v2 -> gv_join_same_idem v1 v2 = Some v -> wf_gv v.
Proof.
  intros v1 v2 v W1 W2 H. unfold gv_join_same_idem in H.
  destruct (gv_eqb v1 v2); [inversion H; subst; exact W1 | exact (gv_join_same_wf _ _ _ W1 W2 H)].
Qed.

Lemma gv_join_same_idem_sound_l : forall v1 v2 v c,
  wf_gv v1 -> wf_gv v2 -> gv_join_same_idem v1 v2 = Some v ->
  gamma_gv v1 c -> gamma_gv v c.
Proof.
  intros v1 v2 v c W1 W2 H G. unfold gv_join_same_idem in H.
  destruct (gv_eqb v1 v2); [inversion H; subst; exact G | exact (gv_join_same_sound_l _ _ _ _ W1 W2 H G)].
Qed.

Lemma gv_join_same_idem_sound_r : forall v1 v2 v c,
  wf_gv v1 -> wf_gv v2 -> gv_join_same_idem v1 v2 = Some v ->
  gamma_gv v2 c -> gamma_gv v c.
Proof.
  intros v1 v2 v c W1 W2 H G. unfold gv_join_same_idem in H.
  destruct (gv_eqb v1 v2) eqn:E.
  - apply gv_eqb_eq in E. inversion H; subst; exact G.
  - exact (gv_join_same_sound_r _ _ _ _ W1 W2 H G).
Qed.

(** [join_same_lambda]: [MV.inter], keys bound on one side only are dropped.
    Uses [pt_inter_hc] so identical subtrees and leaves skip work in O(1). *)
Definition mv_join_same_hc (h : gauges_hc_hooks) (m1 m2 : amap gval) : amap gval :=
  pt_inter_hc (gh_mv_intern h) (gh_mv_fast_eq h) (gh_gv_fast_eq h)
    (fun _ v1 v2 => gv_join_same_idem v1 v2) m1 m2.

Definition mv_join_same (m1 m2 : amap gval) : amap gval :=
  mv_join_same_hc gauges_hc_hooks_default m1 m2.

Lemma mv_join_same_hc_spec : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (mv_join_same_hc h m1 m2) /\
  forall b, am_find b (mv_join_same_hc h m1 m2) =
            match am_find b m1, am_find b m2 with
            | Some v1, Some v2 => gv_join_same_idem v1 v2
            | _, _ => None
            end.
Proof.
  intros h m1 m2 [Hi [Hfe [Hvfe _]]] H1 H2.
  unfold mv_join_same_hc, am_find.
  apply pt_inter_hc_spec; try assumption.
  intros _ v. unfold gv_join_same_idem. rewrite gv_eqb_refl. reflexivity.
Qed.

Lemma mv_join_same_hc_eq : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mv_join_same_hc h m1 m2 = mv_join_same m1 m2.
Proof.
  intros h m1 m2 Hh H1 H2.
  destruct (mv_join_same_hc_spec h m1 m2 Hh H1 H2) as [Wa Fa].
  destruct (mv_join_same_hc_spec gauges_hc_hooks_default m1 m2 wf_gauges_hc_hooks_default H1 H2)
    as [Wb Fb].
  apply wf_ptree_canonical; [exact Wa | exact Wb | intro k; rewrite Fa, Fb; reflexivity].
Qed.

Lemma am_find_mv_join_same : forall m1 m2 b,
  wf_ptree m1 -> wf_ptree m2 ->
  am_find b (mv_join_same m1 m2) =
  match am_find b m1, am_find b m2 with
  | Some v1, Some v2 => gv_join_same_idem v1 v2
  | _, _ => None
  end.
Proof.
  intros m1 m2 b H1 H2.
  exact (proj2 (mv_join_same_hc_spec gauges_hc_hooks_default m1 m2
                  wf_gauges_hc_hooks_default H1 H2) b).
Qed.

Theorem mv_join_same_wf : forall m1 m2,
  am_wf wf_gv m1 -> am_wf wf_gv m2 -> am_wf wf_gv (mv_join_same m1 m2).
Proof.
  intros m1 m2 [H1 W1] [H2 W2].
  destruct (mv_join_same_hc_spec gauges_hc_hooks_default m1 m2
              wf_gauges_hc_hooks_default H1 H2) as [Hpt Hfind].
  split; [exact Hpt |].
  intros b v H. rewrite Hfind in H.
  destruct (am_find b m1) as [v1|] eqn:E1; [| discriminate].
  destruct (am_find b m2) as [v2|] eqn:E2; [| discriminate].
  exact (gv_join_same_idem_wf _ _ _ (W1 _ _ E1) (W2 _ _ E2) H).
Qed.

(** [Cvalue.V.widen] on two values of the same base. *)
Definition gv_widen (hints : list Z) (v1 v2 : gval) : option gval :=
  if Z.eqb (gv_base v1) (gv_base v2)
  then Some (mk_gv (gv_base v1) (IvalLattice.widen hints (gv_itv v1) (gv_itv v2)))
  else None.

Definition gv_widen_idem (hints : list Z) (v1 v2 : gval) : option gval :=
  if gv_eqb v1 v2 then Some v1 else gv_widen hints v1 v2.

Theorem gv_widen_wf : forall hints v1 v2 v,
  wf_gv v1 -> wf_gv v2 -> gv_widen hints v1 v2 = Some v -> wf_gv v.
Proof.
  intros hints v1 v2 v W1 W2 H. unfold gv_widen in H.
  destruct (Z.eqb (gv_base v1) (gv_base v2)); [| discriminate].
  inversion H; subst v. gvs. apply IvalLattice.widen_wf; assumption.
Qed.

Theorem gv_widen_sound_l : forall hints v1 v2 v c,
  wf_gv v1 -> wf_gv v2 -> gv_widen hints v1 v2 = Some v ->
  gamma_gv v1 c -> gamma_gv v c.
Proof.
  intros hints v1 v2 v c W1 W2 H [B G]. unfold gv_widen in H.
  destruct (Z.eqb_spec (gv_base v1) (gv_base v2)) as [E | E]; [| discriminate].
  inversion H; subst v. gvs. split; [exact B |].
  apply IvalLattice.widen_sound; [assumption | assumption | left; exact G].
Qed.

Theorem gv_widen_sound_r : forall hints v1 v2 v c,
  wf_gv v1 -> wf_gv v2 -> gv_widen hints v1 v2 = Some v ->
  gamma_gv v2 c -> gamma_gv v c.
Proof.
  intros hints v1 v2 v c W1 W2 H [B G]. unfold gv_widen in H.
  destruct (Z.eqb_spec (gv_base v1) (gv_base v2)) as [E | E]; [| discriminate].
  inversion H; subst v. gvs. split; [congruence |].
  apply IvalLattice.widen_sound; [assumption | assumption | right; exact G].
Qed.

Lemma gv_widen_idem_wf : forall hints v1 v2 v,
  wf_gv v1 -> wf_gv v2 -> gv_widen_idem hints v1 v2 = Some v -> wf_gv v.
Proof.
  intros hints v1 v2 v W1 W2 H. unfold gv_widen_idem in H.
  destruct (gv_eqb v1 v2); [inversion H; subst; exact W1 | exact (gv_widen_wf _ _ _ _ W1 W2 H)].
Qed.

Lemma gv_widen_idem_sound_l : forall hints v1 v2 v c,
  wf_gv v1 -> wf_gv v2 -> gv_widen_idem hints v1 v2 = Some v ->
  gamma_gv v1 c -> gamma_gv v c.
Proof.
  intros hints v1 v2 v c W1 W2 H G. unfold gv_widen_idem in H.
  destruct (gv_eqb v1 v2); [inversion H; subst; exact G | exact (gv_widen_sound_l _ _ _ _ _ W1 W2 H G)].
Qed.

Lemma gv_widen_idem_sound_r : forall hints v1 v2 v c,
  wf_gv v1 -> wf_gv v2 -> gv_widen_idem hints v1 v2 = Some v ->
  gamma_gv v2 c -> gamma_gv v c.
Proof.
  intros hints v1 v2 v c W1 W2 H G. unfold gv_widen_idem in H.
  destruct (gv_eqb v1 v2) eqn:E.
  - apply gv_eqb_eq in E. inversion H; subst; exact G.
  - exact (gv_widen_sound_r _ _ _ _ _ W1 W2 H G).
Qed.

(** [MV.widen]: [MV.inter] via [pt_inter_hc] with O(1) subtree skip. *)
Definition mv_widen_hc (h : gauges_hc_hooks) (hints : list Z) (m1 m2 : amap gval) : amap gval :=
  pt_inter_hc (gh_mv_intern h) (gh_mv_fast_eq h) (gh_gv_fast_eq h)
    (fun _ v1 v2 => gv_widen_idem hints v1 v2) m1 m2.

Definition mv_widen (hints : list Z) (m1 m2 : amap gval) : amap gval :=
  mv_widen_hc gauges_hc_hooks_default hints m1 m2.

Lemma mv_widen_hc_spec : forall h hints m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (mv_widen_hc h hints m1 m2) /\
  forall b, am_find b (mv_widen_hc h hints m1 m2) =
            match am_find b m1, am_find b m2 with
            | Some v1, Some v2 => gv_widen_idem hints v1 v2
            | _, _ => None
            end.
Proof.
  intros h hints m1 m2 [Hi [Hfe [Hvfe _]]] H1 H2.
  unfold mv_widen_hc, am_find.
  apply pt_inter_hc_spec; try assumption.
  intros _ v. unfold gv_widen_idem. rewrite gv_eqb_refl. reflexivity.
Qed.

Lemma mv_widen_hc_eq : forall h hints m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mv_widen_hc h hints m1 m2 = mv_widen hints m1 m2.
Proof.
  intros h hints m1 m2 Hh H1 H2.
  destruct (mv_widen_hc_spec h hints m1 m2 Hh H1 H2) as [Wa Fa].
  destruct (mv_widen_hc_spec gauges_hc_hooks_default hints m1 m2 wf_gauges_hc_hooks_default H1 H2)
    as [Wb Fb].
  apply wf_ptree_canonical; [exact Wa | exact Wb | intro k; rewrite Fa, Fb; reflexivity].
Qed.

Lemma am_find_mv_widen : forall hints m1 m2 b,
  wf_ptree m1 -> wf_ptree m2 ->
  am_find b (mv_widen hints m1 m2) =
  match am_find b m1, am_find b m2 with
  | Some v1, Some v2 => gv_widen_idem hints v1 v2
  | _, _ => None
  end.
Proof.
  intros hints m1 m2 b H1 H2.
  exact (proj2 (mv_widen_hc_spec gauges_hc_hooks_default hints m1 m2
                  wf_gauges_hc_hooks_default H1 H2) b).
Qed.

Theorem mv_widen_wf : forall hints m1 m2,
  am_wf wf_gv m1 -> am_wf wf_gv m2 -> am_wf wf_gv (mv_widen hints m1 m2).
Proof.
  intros hints m1 m2 [H1 W1] [H2 W2].
  destruct (mv_widen_hc_spec gauges_hc_hooks_default hints m1 m2
              wf_gauges_hc_hooks_default H1 H2) as [Hpt Hfind].
  split; [exact Hpt |].
  intros b v H. rewrite Hfind in H.
  destruct (am_find b m1) as [v1|] eqn:E1; [| discriminate].
  destruct (am_find b m2) as [v2|] eqn:E2; [| discriminate].
  exact (gv_widen_idem_wf _ _ _ _ (W1 _ _ E1) (W2 _ _ E2) H).
Qed.

(** [Cvalue.V.is_included] on single-base values. *)
Definition gv_is_included (v1 v2 : gval) : bool :=
  Z.eqb (gv_base v1) (gv_base v2) && IvalSpec.is_included (gv_itv v1) (gv_itv v2).

Definition gv_is_included_refl_b (v1 v2 : gval) : bool :=
  if gv_eqb v1 v2 then true else gv_is_included v1 v2.

Theorem gv_is_included_sound : forall v1 v2 c,
  wf_gv v1 -> wf_gv v2 -> gv_is_included v1 v2 = true ->
  gamma_gv v1 c -> gamma_gv v2 c.
Proof.
  intros v1 v2 c W1 W2 H [B G]. unfold gv_is_included in H.
  apply andb_true_iff in H. destruct H as [H1 H2]. apply Z.eqb_eq in H1.
  split; [congruence |].
  exact (IvalSpec.is_included_sound _ _ W1 W2 H2 _ G).
Qed.

Lemma gv_is_included_refl_b_sound : forall v1 v2 c,
  wf_gv v1 -> wf_gv v2 -> gv_is_included_refl_b v1 v2 = true ->
  gamma_gv v1 c -> gamma_gv v2 c.
Proof.
  intros v1 v2 c W1 W2 H G. unfold gv_is_included_refl_b in H.
  destruct (gv_eqb v1 v2) eqn:E.
  - apply gv_eqb_eq in E. subst; exact G.
  - exact (gv_is_included_sound v1 v2 c W1 W2 H G).
Qed.

(** [MV.is_included]: a base missing on the right is top there, a base missing
    on the left only is a failure.  Implemented via [pt_is_included] on [(m2, m1)]
    so equal subtrees and empty right subtrees return [true] in O(1). *)
Definition mv_is_included_hc (h : gauges_hc_hooks) (m1 m2 : amap gval) : bool :=
  pt_is_included (gh_mv_fast_eq h) (gh_gv_fast_eq h)
    (fun v2 v1 => gv_is_included_refl_b v1 v2) m2 m1.

Definition mv_is_included (m1 m2 : amap gval) : bool :=
  mv_is_included_hc gauges_hc_hooks_default m1 m2.

Lemma mv_is_included_hc_iff : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mv_is_included_hc h m1 m2 = true <->
  forall b v2, am_find b m2 = Some v2 ->
    exists v1, am_find b m1 = Some v1 /\ gv_is_included_refl_b v1 v2 = true.
Proof.
  intros h m1 m2 [_ [Hfe [Hvfe _]]] H1 H2.
  unfold mv_is_included_hc, am_find.
  apply pt_is_included_iff; try assumption.
  intro v. unfold gv_is_included_refl_b. rewrite gv_eqb_refl. reflexivity.
Qed.

Lemma mv_is_included_hc_eq : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mv_is_included_hc h m1 m2 = mv_is_included m1 m2.
Proof.
  intros h m1 m2 Hh H1 H2.
  apply eq_true_iff_eq.
  rewrite (mv_is_included_hc_iff h m1 m2 Hh H1 H2).
  rewrite (mv_is_included_hc_iff gauges_hc_hooks_default m1 m2 wf_gauges_hc_hooks_default H1 H2).
  reflexivity.
Qed.

Theorem mv_is_included_spec : forall m1 m2 b v2,
  wf_ptree m1 -> wf_ptree m2 ->
  mv_is_included m1 m2 = true -> am_find b m2 = Some v2 ->
  exists v1, am_find b m1 = Some v1 /\ gv_is_included_refl_b v1 v2 = true.
Proof.
  intros m1 m2 b v2 H1 H2 H Hf.
  apply (proj1 (mv_is_included_hc_iff gauges_hc_hooks_default m1 m2
                  wf_gauges_hc_hooks_default H1 H2) H b v2 Hf).
Qed.

(** [MV.equal]: O(1) subtree skip via [pt_equal]. *)
Definition mv_equal_hc (h : gauges_hc_hooks) (m1 m2 : amap gval) : bool :=
  pt_equal (gh_mv_fast_eq h) (gh_gv_fast_eq h) gv_eqb m1 m2.

Definition mv_equal (m1 m2 : amap gval) : bool :=
  mv_equal_hc gauges_hc_hooks_default m1 m2.

Lemma mv_equal_hc_iff : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mv_equal_hc h m1 m2 = true <-> m1 = m2.
Proof.
  intros h m1 m2 [_ [Hfe [Hvfe _]]] H1 H2.
  unfold mv_equal_hc. apply pt_equal_iff; try assumption; exact gv_eqb_iff.
Qed.

Lemma mv_equal_hc_eq : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mv_equal_hc h m1 m2 = mv_equal m1 m2.
Proof.
  intros h m1 m2 Hh H1 H2. apply eq_true_iff_eq.
  rewrite (mv_equal_hc_iff h m1 m2 Hh H1 H2).
  rewrite (mv_equal_hc_iff gauges_hc_hooks_default m1 m2 wf_gauges_hc_hooks_default H1 H2).
  reflexivity.
Qed.

Theorem mv_equal_spec : forall m1 m2,
  wf_ptree m1 -> wf_ptree m2 ->
  mv_equal m1 m2 = true -> forall b, am_find b m1 = am_find b m2.
Proof.
  intros m1 m2 H1 H2 H b.
  apply (proj1 (mv_equal_hc_iff gauges_hc_hooks_default m1 m2
                  wf_gauges_hc_hooks_default H1 H2)) in H.
  subst. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 8. [MC]: Patricia maps from bases to coefficients (missing: zero)         *)
(** ------------------------------------------------------------------------- *)

Definition mc_default (o : option gbounds) : gbounds :=
  match o with
  | Some c => c
  | None => gb_zero
  end.

Definition mc_get (b : base_id) (m : amap gbounds) : gbounds :=
  mc_default (am_find b m).

Lemma coeff_of_multiple : forall b nb coeffs,
  coeff_of b (MultipleIterations nb coeffs) = mc_get b coeffs.
Proof.
  reflexivity.
Qed.

Lemma mc_get_wf : forall b m, am_wf wf_gb m -> wf_gb (mc_get b m).
Proof.
  intros b m [_ W]. unfold mc_get, mc_default.
  destruct (am_find b m) as [c|] eqn:E; [exact (W _ _ E) | apply gb_zero_wf].
Qed.

(** [generic_join] with a pointwise idempotent function of the two defaults.
    Uses [pt_merge_hc] with [idempotent = true] so identical subtrees skip
    work in O(1). *)
Definition mc_merge_hc (h : gauges_hc_hooks) (f : gbounds -> gbounds -> gbounds)
    (m1 m2 : amap gbounds) : amap gbounds :=
  pt_merge_hc (gh_mc_intern h) (gh_mc_fast_eq h) true
    (fun _ c1 c2 =>
       Some (if gh_gb_fast_eq h c1 c2 then c1
             else if gb_equal c1 c2 then c1
             else f c1 c2))
    (HEA_Traversing (fun _ c1 => Some (f c1 gb_zero)))
    (HEA_Traversing (fun _ c2 => Some (f gb_zero c2)))
    m1 m2.

Definition mc_merge (f : gbounds -> gbounds -> gbounds) (m1 m2 : amap gbounds)
  : amap gbounds :=
  mc_merge_hc gauges_hc_hooks_default f m1 m2.

Lemma mc_merge_hc_spec : forall h f m1 m2,
  wf_gauges_hc_hooks h ->
  (forall c, f c c = c) ->
  wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (mc_merge_hc h f m1 m2) /\
  forall b, am_find b (mc_merge_hc h f m1 m2) =
            match am_find b m1, am_find b m2 with
            | None, None => None
            | o1, o2 => Some (f (mc_default o1) (mc_default o2))
            end.
Proof.
  intros h f m1 m2 [_ [_ [_ [Hi [Hfe Hvfe]]]]] Hidem H1 H2.
  unfold mc_merge_hc.
  assert (Hres : wf_ptree (pt_merge_hc (gh_mc_intern h) (gh_mc_fast_eq h) true
                             (fun _ c1 c2 =>
                                Some (if gh_gb_fast_eq h c1 c2 then c1
                                      else if gb_equal c1 c2 then c1
                                      else f c1 c2))
                             (HEA_Traversing (fun _ c1 => Some (f c1 gb_zero)))
                             (HEA_Traversing (fun _ c2 => Some (f gb_zero c2)))
                             m1 m2) /\
                 forall k, pt_find k (pt_merge_hc (gh_mc_intern h) (gh_mc_fast_eq h) true
                             (fun _ c1 c2 =>
                                Some (if gh_gb_fast_eq h c1 c2 then c1
                                      else if gb_equal c1 c2 then c1
                                      else f c1 c2))
                             (HEA_Traversing (fun _ c1 => Some (f c1 gb_zero)))
                             (HEA_Traversing (fun _ c2 => Some (f gb_zero c2)))
                             m1 m2) =
                           merge_spec
                             (fun _ c1 => Some (f c1 gb_zero))
                             (fun _ c2 => Some (f gb_zero c2))
                             (fun _ c1 c2 =>
                                Some (if gh_gb_fast_eq h c1 c2 then c1
                                      else if gb_equal c1 c2 then c1
                                      else f c1 c2))
                             k (pt_find k m1) (pt_find k m2)).
  { apply pt_merge_hc_spec; try assumption.
    intros _ k v. destruct (gh_gb_fast_eq h v v); [reflexivity |].
    rewrite gb_equal_refl. reflexivity. }
  destruct Hres as [Hpt Hfind].
  split; [exact Hpt |].
  intro b. unfold am_find. rewrite Hfind. unfold merge_spec.
  destruct (pt_find b m1) as [c1|]; destruct (pt_find b m2) as [c2|]; try reflexivity.
  cbn [mc_default].
  destruct (gh_gb_fast_eq h c1 c2) eqn:Ef.
  - apply Hvfe in Ef. subst c2. rewrite Hidem. reflexivity.
  - destruct (gb_equal c1 c2) eqn:Ee.
    + apply gb_equal_eq in Ee. subst c2. rewrite Hidem. reflexivity.
    + reflexivity.
Qed.

Lemma mc_merge_hc_eq : forall h f m1 m2,
  wf_gauges_hc_hooks h -> (forall c, f c c = c) ->
  wf_ptree m1 -> wf_ptree m2 ->
  mc_merge_hc h f m1 m2 = mc_merge f m1 m2.
Proof.
  intros h f m1 m2 Hh Hidem H1 H2.
  destruct (mc_merge_hc_spec h f m1 m2 Hh Hidem H1 H2) as [Wa Fa].
  destruct (mc_merge_hc_spec gauges_hc_hooks_default f m1 m2
              wf_gauges_hc_hooks_default Hidem H1 H2) as [Wb Fb].
  apply wf_ptree_canonical; [exact Wa | exact Wb | intro k; rewrite Fa, Fb; reflexivity].
Qed.

Lemma mc_get_merge : forall f m1 m2 b,
  (forall c, f c c = c) ->
  wf_ptree m1 -> wf_ptree m2 ->
  mc_get b (mc_merge f m1 m2) = f (mc_get b m1) (mc_get b m2).
Proof.
  intros f m1 m2 b Hidem H1 H2. unfold mc_get, mc_merge.
  rewrite (proj2 (mc_merge_hc_spec gauges_hc_hooks_default f m1 m2
                    wf_gauges_hc_hooks_default Hidem H1 H2) b).
  destruct (am_find b m1); destruct (am_find b m2); cbn [mc_default];
    try reflexivity. symmetry. apply Hidem.
Qed.

Lemma mc_merge_wf : forall f m1 m2,
  (forall c, f c c = c) ->
  (forall c1 c2, wf_gb c1 -> wf_gb c2 -> wf_gb (f c1 c2)) ->
  am_wf wf_gb m1 -> am_wf wf_gb m2 -> am_wf wf_gb (mc_merge f m1 m2).
Proof.
  intros f m1 m2 Hidem Hf [H1 W1] [H2 W2].
  destruct (mc_merge_hc_spec gauges_hc_hooks_default f m1 m2
              wf_gauges_hc_hooks_default Hidem H1 H2) as [Hpt Hfind].
  split; [exact Hpt |].
  intros b c H. rewrite Hfind in H.
  assert (Wa : wf_gb (mc_default (am_find b m1))) by (apply (mc_get_wf b m1 (conj H1 W1))).
  assert (Wb : wf_gb (mc_default (am_find b m2))) by (apply (mc_get_wf b m2 (conj H2 W2))).
  destruct (am_find b m1); destruct (am_find b m2); try discriminate;
    inversion H; subst c; apply Hf; assumption.
Qed.

Lemma gb_join_idem : forall c, gb_join c c = c.
Proof.
  intros [[l|] [h|]]; unfold gb_join, gb_lift, opt2; cbn [gb_lo gb_hi];
    try rewrite Z.min_id; try rewrite Z.max_id; reflexivity.
Qed.

Lemma gb_widen_none_idem : forall c, gb_widen None c c = c.
Proof.
  intros [[l|] [h|]]; unfold gb_widen; cbn [gb_lo gb_hi];
    unfold opt_z_eqb; repeat rewrite Z.eqb_refl; reflexivity.
Qed.

(** [MC.join] and [MC.widen] (no threshold). *)
Definition mc_join_hc (h : gauges_hc_hooks) : amap gbounds -> amap gbounds -> amap gbounds :=
  mc_merge_hc h gb_join.
Definition mc_widen_hc (h : gauges_hc_hooks) : amap gbounds -> amap gbounds -> amap gbounds :=
  mc_merge_hc h (gb_widen None).

Definition mc_join : amap gbounds -> amap gbounds -> amap gbounds :=
  mc_join_hc gauges_hc_hooks_default.
Definition mc_widen : amap gbounds -> amap gbounds -> amap gbounds :=
  mc_widen_hc gauges_hc_hooks_default.

Lemma mc_join_hc_eq : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mc_join_hc h m1 m2 = mc_join m1 m2.
Proof.
  intros h m1 m2 Hh H1 H2. apply mc_merge_hc_eq; [exact Hh | exact gb_join_idem | exact H1 | exact H2].
Qed.

Lemma mc_widen_hc_eq : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mc_widen_hc h m1 m2 = mc_widen m1 m2.
Proof.
  intros h m1 m2 Hh H1 H2. apply mc_merge_hc_eq; [exact Hh | exact gb_widen_none_idem | exact H1 | exact H2].
Qed.

Theorem mc_get_join : forall m1 m2 b,
  wf_ptree m1 -> wf_ptree m2 ->
  mc_get b (mc_join m1 m2) = gb_join (mc_get b m1) (mc_get b m2).
Proof.
  intros m1 m2 b H1 H2. apply mc_get_merge; [exact gb_join_idem | exact H1 | exact H2].
Qed.

Theorem mc_get_widen : forall m1 m2 b,
  wf_ptree m1 -> wf_ptree m2 ->
  mc_get b (mc_widen m1 m2) = gb_widen None (mc_get b m1) (mc_get b m2).
Proof.
  intros m1 m2 b H1 H2. apply mc_get_merge; [exact gb_widen_none_idem | exact H1 | exact H2].
Qed.

Theorem mc_join_wf : forall m1 m2,
  am_wf wf_gb m1 -> am_wf wf_gb m2 -> am_wf wf_gb (mc_join m1 m2).
Proof.
  intros m1 m2. apply mc_merge_wf; [exact gb_join_idem | exact gb_join_wf].
Qed.

Theorem mc_widen_wf : forall m1 m2,
  am_wf wf_gb m1 -> am_wf wf_gb m2 -> am_wf wf_gb (mc_widen m1 m2).
Proof.
  intros m1 m2. apply mc_merge_wf; [exact gb_widen_none_idem | exact (gb_widen_wf None)].
Qed.

(** [MC.is_included]: [decide_fst] wants a coefficient that is syntactically
    zero when the right map has none, [decide_snd] wants zero inside.
    Uses [pt_binary_predicate Pred_Universal] for O(1) subtree skip. *)
Definition mc_is_included_hc (h : gauges_hc_hooks) (m1 m2 : amap gbounds) : bool :=
  pt_binary_predicate Pred_Universal
    (fun a b => if gh_mc_fast_eq h a b then FD_True else FD_Unknown)
    (fun _ c1 c2 => if gh_gb_fast_eq h c1 c2 then true else gb_is_included c1 c2)
    (pt_forall (fun c1 => gb_equal gb_zero c1))
    (pt_forall (fun c2 => gb_is_included gb_zero c2))
    m1 m2.

Definition mc_is_included (m1 m2 : amap gbounds) : bool :=
  mc_is_included_hc gauges_hc_hooks_default m1 m2.

Lemma mc_is_included_hc_iff : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mc_is_included_hc h m1 m2 = true <->
  forall b,
    match am_find b m1, am_find b m2 with
    | Some c1, Some c2 => gb_is_included c1 c2 = true
    | Some c1, None => gb_equal gb_zero c1 = true
    | None, Some c2 => gb_is_included gb_zero c2 = true
    | None, None => True
    end.
Proof.
  intros h m1 m2 [_ [_ [_ [_ [Hfe Hvfe]]]]] H1 H2.
  unfold mc_is_included_hc, am_find.
  rewrite (pt_binary_predicate_spec Pred_Universal
             (fun a b => if gh_mc_fast_eq h a b then FD_True else FD_Unknown)
             (fun _ c1 c2 => if gh_gb_fast_eq h c1 c2 then true else gb_is_included c1 c2)
             (pt_forall (fun c1 => gb_equal gb_zero c1))
             (pt_forall (fun c2 => gb_is_included gb_zero c2))
             (fun _ c1 => gb_equal gb_zero c1)
             (fun _ c2 => gb_is_included gb_zero c2)); try assumption.
  - simpl. split; intros H b; specialize (H b);
      destruct (pt_find b m1) as [c1|]; destruct (pt_find b m2) as [c2|]; try assumption; try trivial.
    + destruct (gh_gb_fast_eq h c1 c2) eqn:Ef; [apply Hvfe in Ef; subst; apply gb_is_included_refl | exact H].
    + destruct (gh_gb_fast_eq h c1 c2); [reflexivity | exact H].
  - intros t Hwt. apply pt_forall_iff. exact Hwt.
  - intros t Hwt. apply pt_forall_iff. exact Hwt.
  - intros a b Hwa Hwb. split.
    + destruct (gh_mc_fast_eq h a b) eqn:E; [| discriminate].
      intros _ k. rewrite (Hfe a b E k).
      destruct (pt_find k b) as [c|]; [| trivial].
      destruct (gh_gb_fast_eq h c c); [reflexivity | apply gb_is_included_refl].
    + destruct (gh_mc_fast_eq h a b); discriminate.
Qed.

Lemma mc_is_included_hc_eq : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mc_is_included_hc h m1 m2 = mc_is_included m1 m2.
Proof.
  intros h m1 m2 Hh H1 H2. apply eq_true_iff_eq.
  rewrite (mc_is_included_hc_iff h m1 m2 Hh H1 H2).
  rewrite (mc_is_included_hc_iff gauges_hc_hooks_default m1 m2 wf_gauges_hc_hooks_default H1 H2).
  reflexivity.
Qed.

Theorem mc_is_included_spec : forall m1 m2 b,
  wf_ptree m1 -> wf_ptree m2 ->
  mc_is_included m1 m2 = true ->
  gb_is_included (mc_get b m1) (mc_get b m2) = true.
Proof.
  intros m1 m2 b H1 H2 H.
  pose proof (proj1 (mc_is_included_hc_iff gauges_hc_hooks_default m1 m2
                       wf_gauges_hc_hooks_default H1 H2) H b) as P.
  unfold mc_get.
  destruct (am_find b m1) as [c1|]; destruct (am_find b m2) as [c2|]; cbn [mc_default].
  - exact P.
  - apply gb_equal_eq in P. subst c1. reflexivity.
  - exact P.
  - reflexivity.
Qed.

(** [MC.equal]: O(1) subtree skip via [pt_equal]. *)
Definition mc_equal_hc (h : gauges_hc_hooks) (m1 m2 : amap gbounds) : bool :=
  pt_equal (gh_mc_fast_eq h) (gh_gb_fast_eq h) gb_equal m1 m2.

Definition mc_equal (m1 m2 : amap gbounds) : bool :=
  mc_equal_hc gauges_hc_hooks_default m1 m2.

Lemma mc_equal_hc_iff : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mc_equal_hc h m1 m2 = true <-> m1 = m2.
Proof.
  intros h m1 m2 [_ [_ [_ [_ [Hfe Hvfe]]]]] H1 H2.
  unfold mc_equal_hc. apply pt_equal_iff; try assumption; exact gb_equal_iff.
Qed.

Lemma mc_equal_hc_eq : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  mc_equal_hc h m1 m2 = mc_equal m1 m2.
Proof.
  intros h m1 m2 Hh H1 H2. apply eq_true_iff_eq.
  rewrite (mc_equal_hc_iff h m1 m2 Hh H1 H2).
  rewrite (mc_equal_hc_iff gauges_hc_hooks_default m1 m2 wf_gauges_hc_hooks_default H1 H2).
  reflexivity.
Qed.

(** [MC.inter_with_shape mv]: keep the coefficients of the bases of [mv]. *)
Definition mc_restrict_hc {A : Type} (h : gauges_hc_hooks) (mv : amap A)
    (mc : amap gbounds) : amap gbounds :=
  pt_inter_with_shape_hc (gh_mc_intern h) mv mc.

Definition mc_restrict {A : Type} (mv : amap A) (mc : amap gbounds) : amap gbounds :=
  mc_restrict_hc gauges_hc_hooks_default mv mc.

Lemma mc_restrict_hc_spec : forall (A : Type) h (mv : amap A) mc,
  wf_gauges_hc_hooks h -> wf_ptree mv -> wf_ptree mc ->
  wf_ptree (mc_restrict_hc h mv mc) /\
  forall b, am_find b (mc_restrict_hc h mv mc) = if am_mem b mv then am_find b mc else None.
Proof.
  intros A h mv mc [_ [_ [_ [Hi _]]]] Hmv Hmc.
  unfold mc_restrict_hc, am_find, am_mem, pt_mem.
  destruct (pt_inter_with_shape_hc_spec (gh_mc_intern h) mv mc Hi Hmv Hmc) as [Hpt Hfind].
  split; [exact Hpt |]. intro b. rewrite Hfind. destruct (pt_find b mv); reflexivity.
Qed.

Lemma mc_restrict_hc_eq : forall (A : Type) h (mv : amap A) mc,
  wf_gauges_hc_hooks h -> wf_ptree mv -> wf_ptree mc ->
  mc_restrict_hc h mv mc = mc_restrict mv mc.
Proof.
  intros A h mv mc Hh Hmv Hmc.
  destruct (mc_restrict_hc_spec A h mv mc Hh Hmv Hmc) as [Wa Fa].
  destruct (mc_restrict_hc_spec A gauges_hc_hooks_default mv mc wf_gauges_hc_hooks_default Hmv Hmc)
    as [Wb Fb].
  apply wf_ptree_canonical; [exact Wa | exact Wb | intro k; rewrite Fa, Fb; reflexivity].
Qed.

Lemma am_find_mc_restrict : forall (A : Type) (mv : amap A) mc b,
  wf_ptree mv -> wf_ptree mc ->
  am_find b (mc_restrict mv mc) = if am_mem b mv then am_find b mc else None.
Proof.
  intros A mv mc b Hmv Hmc.
  exact (proj2 (mc_restrict_hc_spec A gauges_hc_hooks_default mv mc
                  wf_gauges_hc_hooks_default Hmv Hmc) b).
Qed.

Theorem mc_get_restrict : forall (A : Type) (mv : amap A) mc b v,
  wf_ptree mv -> wf_ptree mc ->
  am_find b mv = Some v -> mc_get b (mc_restrict mv mc) = mc_get b mc.
Proof.
  intros A mv mc b v Hmv Hmc H. unfold mc_get.
  rewrite am_find_mc_restrict by assumption.
  unfold am_mem, pt_mem, am_find in *. rewrite H. reflexivity.
Qed.

Theorem mc_restrict_wf : forall (A : Type) (mv : amap A) mc,
  wf_ptree mv -> am_wf wf_gb mc -> am_wf wf_gb (mc_restrict mv mc).
Proof.
  intros A mv mc Hmv [Hmc W].
  destruct (mc_restrict_hc_spec A gauges_hc_hooks_default mv mc
              wf_gauges_hc_hooks_default Hmv Hmc) as [Hpt Hfind].
  split; [exact Hpt |].
  intros b c H. rewrite Hfind in H.
  destruct (am_mem b mv); [exact (W _ _ H) | discriminate].
Qed.

(** ------------------------------------------------------------------------- *)
(** 9. The three heterogeneous folds (Patricia-backed with subtree sharing)   *)
(** ------------------------------------------------------------------------- *)

(** [delta_mv]: how much each value has moved, for the bases bound on both
    sides to values of the same base. *)
Definition delta_mv_hc (h : gauges_hc_hooks) (m1 m2 : amap gval) : amap gbounds :=
  pt_generic_merge_hc (gh_mc_intern h)
    (fun _ _ => None)
    (fun _ => Empty)
    (fun _ => Empty)
    (fun _ v1 v2 =>
       if Z.eqb (gv_base v1) (gv_base v2)
       then Some (gb_delta (gb_from_itv (gv_itv v1)) (gb_from_itv (gv_itv v2)))
       else None)
    m1 m2.

Definition delta_mv (m1 m2 : amap gval) : amap gbounds :=
  delta_mv_hc gauges_hc_hooks_default m1 m2.

Lemma delta_mv_hc_spec : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (delta_mv_hc h m1 m2) /\
  forall b, am_find b (delta_mv_hc h m1 m2) =
            match am_find b m1, am_find b m2 with
            | Some v1, Some v2 =>
                if Z.eqb (gv_base v1) (gv_base v2)
                then Some (gb_delta (gb_from_itv (gv_itv v1)) (gb_from_itv (gv_itv v2)))
                else None
            | _, _ => None
            end.
Proof.
  intros h m1 m2 [_ [_ [_ [Hi _]]]] H1 H2. unfold delta_mv_hc, am_find.
  assert (Hres : wf_ptree (pt_generic_merge_hc (gh_mc_intern h)
                             (fun _ _ => None) (fun _ => Empty) (fun _ => Empty)
                             (fun _ v1 v2 =>
                                if Z.eqb (gv_base v1) (gv_base v2)
                                then Some (gb_delta (gb_from_itv (gv_itv v1)) (gb_from_itv (gv_itv v2)))
                                else None)
                             m1 m2) /\
                 forall k, pt_find k (pt_generic_merge_hc (gh_mc_intern h)
                             (fun _ _ => None) (fun _ => Empty) (fun _ => Empty)
                             (fun _ v1 v2 =>
                                if Z.eqb (gv_base v1) (gv_base v2)
                                then Some (gb_delta (gb_from_itv (gv_itv v1)) (gb_from_itv (gv_itv v2)))
                                else None)
                             m1 m2) =
                           merge_spec (fun _ _ => None) (fun _ _ => None)
                             (fun _ v1 v2 =>
                                if Z.eqb (gv_base v1) (gv_base v2)
                                then Some (gb_delta (gb_from_itv (gv_itv v1)) (gb_from_itv (gv_itv v2)))
                                else None)
                             k (pt_find k m1) (pt_find k m2)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hpt Hfind].
  split; [exact Hpt |]. intro b. rewrite Hfind. unfold merge_spec.
  destruct (pt_find b m1), (pt_find b m2); reflexivity.
Qed.

Lemma delta_mv_hc_eq : forall h m1 m2,
  wf_gauges_hc_hooks h -> wf_ptree m1 -> wf_ptree m2 ->
  delta_mv_hc h m1 m2 = delta_mv m1 m2.
Proof.
  intros h m1 m2 Hh H1 H2.
  destruct (delta_mv_hc_spec h m1 m2 Hh H1 H2) as [Wa Fa].
  destruct (delta_mv_hc_spec gauges_hc_hooks_default m1 m2 wf_gauges_hc_hooks_default H1 H2)
    as [Wb Fb].
  apply wf_ptree_canonical; [exact Wa | exact Wb | intro k; rewrite Fa, Fb; reflexivity].
Qed.

Lemma am_find_delta_mv : forall m1 m2 b,
  wf_ptree m1 -> wf_ptree m2 ->
  am_find b (delta_mv m1 m2) =
  match am_find b m1, am_find b m2 with
  | Some v1, Some v2 =>
      if Z.eqb (gv_base v1) (gv_base v2)
      then Some (gb_delta (gb_from_itv (gv_itv v1)) (gb_from_itv (gv_itv v2)))
      else None
  | _, _ => None
  end.
Proof.
  intros m1 m2 b H1 H2.
  exact (proj2 (delta_mv_hc_spec gauges_hc_hooks_default m1 m2
                  wf_gauges_hc_hooks_default H1 H2) b).
Qed.

Theorem delta_mv_wf : forall m1 m2,
  wf_ptree m1 -> wf_ptree m2 -> am_wf wf_gb (delta_mv m1 m2).
Proof.
  intros m1 m2 H1 H2.
  destruct (delta_mv_hc_spec gauges_hc_hooks_default m1 m2
              wf_gauges_hc_hooks_default H1 H2) as [Hpt Hfind].
  split; [exact Hpt |].
  intros b c H. rewrite Hfind in H.
  destruct (am_find b m1) as [v1|]; [| discriminate].
  destruct (am_find b m2) as [v2|]; [| discriminate].
  destruct (Z.eqb (gv_base v1) (gv_base v2)); [| discriminate].
  inversion H. apply gb_delta_wf.
Qed.

(** One value minus one coefficient ([both] of [mv_minus_mc]). *)
Definition gv_minus_bounds (v : gval) (c : gbounds) : gval :=
  mk_gv (gv_base v) (gb_to_itv (gb_delta c (gb_from_itv (gv_itv v)))).

Theorem gv_minus_bounds_wf : forall v c, wf_gv (gv_minus_bounds v c).
Proof.
  intros v c. unfold gv_minus_bounds. gvs. apply gb_to_itv_wf. apply gb_delta_wf.
Qed.

(** The key fact: a point of the value is a point of the result plus one
    step of the coefficient. *)
Theorem gv_minus_bounds_sound : forall v c bb x,
  wf_gb c -> gamma_gv v (bb, x) ->
  exists k, gamma_gb c k /\ gamma_gv (gv_minus_bounds v c) (bb, x - k).
Proof.
  intros v c bb x W [B G].
  destruct (gb_delta_sound c (gb_from_itv (gv_itv v)) x W) as [k [Gk Gd]].
  - apply gb_from_itv_sound. exact G.
  - exists k. split; [exact Gk |]. unfold gv_minus_bounds. gvs.
    split; [exact B | apply gb_to_itv_sound; exact Gd].
Qed.

Definition gv_minus1 (mc : amap gbounds) (b : base_id) (v : gval) : gval :=
  match am_find b mc with
  | Some c => gv_minus_bounds v c
  | None => v
  end.

Theorem gv_minus1_wf : forall mc b v, wf_gv v -> wf_gv (gv_minus1 mc b v).
Proof.
  intros mc b v W. unfold gv_minus1.
  destruct (am_find b mc); [apply gv_minus_bounds_wf | exact W].
Qed.

Theorem gv_minus1_sound : forall mc b v bb x,
  am_wf wf_gb mc -> gamma_gv v (bb, x) ->
  exists k, gamma_gb (mc_get b mc) k /\ gamma_gv (gv_minus1 mc b v) (bb, x - k).
Proof.
  intros mc b v bb x [_ W] G. unfold gv_minus1, mc_get.
  destruct (am_find b mc) as [c|] eqn:E; cbn [mc_default].
  - apply gv_minus_bounds_sound; [exact (W _ _ E) | exact G].
  - exists 0. split; [apply gb_zero_sound |]. rewrite Z.sub_0_r. exact G.
Qed.

(** Hence a constant part plus a displacement after [lam] iterations is the
    reduced constant part plus a displacement after [lam + 1] iterations. *)
Theorem gv_minus1_step : forall mc b v bb x lam d,
  am_wf wf_gb mc -> 0 <= lam ->
  gamma_gv v (bb, x) -> in_scaled lam (mc_get b mc) d ->
  exists x' d',
    gamma_gv (gv_minus1 mc b v) (bb, x') /\
    in_scaled (lam + 1) (mc_get b mc) d' /\
    x + d = x' + d'.
Proof.
  intros mc b v bb x lam d W Hlam G Hd.
  destruct (gv_minus1_sound mc b v bb x W G) as [k [Gk Gv]].
  exists (x - k), (d + k). split; [exact Gv | split; [| lia]].
  apply in_scaled_succ; assumption.
Qed.

(** [mv_minus_mc]: bases without a coefficient share subtrees in O(1). *)
Definition mv_minus_mc_hc (h : gauges_hc_hooks) (mv : amap gval) (mc : amap gbounds)
  : amap gval :=
  pt_generic_merge_hc (gh_mv_intern h)
    (fun _ _ => None)
    (fun t => t)
    (fun _ => Empty)
    (fun _ v c => Some (gv_minus_bounds v c))
    mv mc.

Definition mv_minus_mc (mv : amap gval) (mc : amap gbounds) : amap gval :=
  mv_minus_mc_hc gauges_hc_hooks_default mv mc.

Lemma mv_minus_mc_hc_spec : forall h mv mc,
  wf_gauges_hc_hooks h -> wf_ptree mv -> wf_ptree mc ->
  wf_ptree (mv_minus_mc_hc h mv mc) /\
  forall b, am_find b (mv_minus_mc_hc h mv mc) = option_map (gv_minus1 mc b) (am_find b mv).
Proof.
  intros h mv mc [Hi _] Hmv Hmc. unfold mv_minus_mc_hc, gv_minus1, am_find.
  assert (Hres : wf_ptree (pt_generic_merge_hc (gh_mv_intern h)
                             (fun _ _ => None) (fun t => t) (fun _ => Empty)
                             (fun _ v c => Some (gv_minus_bounds v c)) mv mc) /\
                 forall k, pt_find k (pt_generic_merge_hc (gh_mv_intern h)
                             (fun _ _ => None) (fun t => t) (fun _ => Empty)
                             (fun _ v c => Some (gv_minus_bounds v c)) mv mc) =
                           merge_spec (fun _ v => Some v) (fun _ _ => None)
                             (fun _ v c => Some (gv_minus_bounds v c))
                             k (pt_find k mv) (pt_find k mc)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x Hx. split; [exact Hx |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hpt Hfind].
  split; [exact Hpt |]. intro b. rewrite Hfind. unfold merge_spec.
  destruct (pt_find b mv), (pt_find b mc); reflexivity.
Qed.

Lemma mv_minus_mc_hc_eq : forall h mv mc,
  wf_gauges_hc_hooks h -> wf_ptree mv -> wf_ptree mc ->
  mv_minus_mc_hc h mv mc = mv_minus_mc mv mc.
Proof.
  intros h mv mc Hh Hmv Hmc.
  destruct (mv_minus_mc_hc_spec h mv mc Hh Hmv Hmc) as [Wa Fa].
  destruct (mv_minus_mc_hc_spec gauges_hc_hooks_default mv mc wf_gauges_hc_hooks_default Hmv Hmc)
    as [Wb Fb].
  apply wf_ptree_canonical; [exact Wa | exact Wb | intro k; rewrite Fa, Fb; reflexivity].
Qed.

Lemma am_find_mv_minus_mc : forall mv mc b,
  wf_ptree mv -> wf_ptree mc ->
  am_find b (mv_minus_mc mv mc) = option_map (gv_minus1 mc b) (am_find b mv).
Proof.
  intros mv mc b Hmv Hmc.
  exact (proj2 (mv_minus_mc_hc_spec gauges_hc_hooks_default mv mc
                  wf_gauges_hc_hooks_default Hmv Hmc) b).
Qed.

Theorem mv_minus_mc_wf : forall mv mc,
  am_wf wf_gv mv -> wf_ptree mc -> am_wf wf_gv (mv_minus_mc mv mc).
Proof.
  intros mv mc [Hmv W] Hmc.
  destruct (mv_minus_mc_hc_spec gauges_hc_hooks_default mv mc
              wf_gauges_hc_hooks_default Hmv Hmc) as [Hpt Hfind].
  split; [exact Hpt |].
  intros b v H. rewrite Hfind in H.
  destruct (am_find b mv) as [v0|] eqn:E; [| discriminate].
  inversion H. apply gv_minus1_wf. exact (W _ _ E).
Qed.

(** [forget]: add [nb * coefficient] to the value. *)
Definition gv_forget1 (nb : gbounds) (mc : amap gbounds) (b : base_id) (v : gval) : gval :=
  match am_find b mc with
  | Some c => gv_shift v (gb_mul nb c)
  | None => v
  end.

Theorem gv_forget1_wf : forall nb mc b v,
  wf_gb nb -> am_wf wf_gb mc -> wf_gv v -> wf_gv (gv_forget1 nb mc b v).
Proof.
  intros nb mc b v Wn [_ Wc] W. unfold gv_forget1.
  destruct (am_find b mc) as [c|] eqn:E; [| exact W].
  apply gv_shift_wf; [exact W | apply gb_mul_wf; [exact Wn | exact (Wc _ _ E)]].
Qed.

Theorem gv_forget1_sound : forall nb mc b v bb x lam d,
  wf_gb nb -> am_wf wf_gb mc -> wf_gv v ->
  0 <= lam -> gamma_gb nb lam ->
  gamma_gv v (bb, x) -> in_scaled lam (mc_get b mc) d ->
  gamma_gv (gv_forget1 nb mc b v) (bb, x + d).
Proof.
  intros nb mc b v bb x lam d Wn [_ Wc] W Hlam Hnb G Hd. unfold gv_forget1, mc_get in *.
  destruct (am_find b mc) as [c|] eqn:E; cbn [mc_default] in Hd.
  - apply gv_shift_sound;
      [exact W | apply gb_mul_wf; [exact Wn | exact (Wc _ _ E)] | exact G |].
    apply in_scaled_gb_mul_nb with (lam := lam);
      [exact (Wc _ _ E) | exact Hlam | exact Hnb | exact Hd].
  - apply in_scaled_zero_inv in Hd. subst d. rewrite Z.add_0_r. exact G.
Qed.

Definition mv_forget_hc (h : gauges_hc_hooks) (nb : gbounds)
    (mv : amap gval) (mc : amap gbounds) : amap gval :=
  pt_generic_merge_hc (gh_mv_intern h)
    (fun _ _ => None)
    (fun t => t)
    (fun _ => Empty)
    (fun _ v c => Some (gv_shift v (gb_mul nb c)))
    mv mc.

Definition mv_forget (nb : gbounds) (mv : amap gval) (mc : amap gbounds) : amap gval :=
  mv_forget_hc gauges_hc_hooks_default nb mv mc.

Lemma mv_forget_hc_spec : forall h nb mv mc,
  wf_gauges_hc_hooks h -> wf_ptree mv -> wf_ptree mc ->
  wf_ptree (mv_forget_hc h nb mv mc) /\
  forall b, am_find b (mv_forget_hc h nb mv mc) = option_map (gv_forget1 nb mc b) (am_find b mv).
Proof.
  intros h nb mv mc [Hi _] Hmv Hmc. unfold mv_forget_hc, gv_forget1, am_find.
  assert (Hres : wf_ptree (pt_generic_merge_hc (gh_mv_intern h)
                             (fun _ _ => None) (fun t => t) (fun _ => Empty)
                             (fun _ v c => Some (gv_shift v (gb_mul nb c))) mv mc) /\
                 forall k, pt_find k (pt_generic_merge_hc (gh_mv_intern h)
                             (fun _ _ => None) (fun t => t) (fun _ => Empty)
                             (fun _ v c => Some (gv_shift v (gb_mul nb c))) mv mc) =
                           merge_spec (fun _ v => Some v) (fun _ _ => None)
                             (fun _ v c => Some (gv_shift v (gb_mul nb c)))
                             k (pt_find k mv) (pt_find k mc)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x Hx. split; [exact Hx |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hpt Hfind].
  split; [exact Hpt |]. intro b. rewrite Hfind. unfold merge_spec.
  destruct (pt_find b mv), (pt_find b mc); reflexivity.
Qed.

Lemma mv_forget_hc_eq : forall h nb mv mc,
  wf_gauges_hc_hooks h -> wf_ptree mv -> wf_ptree mc ->
  mv_forget_hc h nb mv mc = mv_forget nb mv mc.
Proof.
  intros h nb mv mc Hh Hmv Hmc.
  destruct (mv_forget_hc_spec h nb mv mc Hh Hmv Hmc) as [Wa Fa].
  destruct (mv_forget_hc_spec gauges_hc_hooks_default nb mv mc wf_gauges_hc_hooks_default Hmv Hmc)
    as [Wb Fb].
  apply wf_ptree_canonical; [exact Wa | exact Wb | intro k; rewrite Fa, Fb; reflexivity].
Qed.

Lemma am_find_mv_forget : forall nb mv mc b,
  wf_ptree mv -> wf_ptree mc ->
  am_find b (mv_forget nb mv mc) = option_map (gv_forget1 nb mc b) (am_find b mv).
Proof.
  intros nb mv mc b Hmv Hmc.
  exact (proj2 (mv_forget_hc_spec gauges_hc_hooks_default nb mv mc
                  wf_gauges_hc_hooks_default Hmv Hmc) b).
Qed.

Theorem mv_forget_wf : forall nb mv mc,
  wf_gb nb -> am_wf wf_gb mc -> am_wf wf_gv mv -> am_wf wf_gv (mv_forget nb mv mc).
Proof.
  intros nb mv mc Wn [Hmc Wc] [Hmv W].
  destruct (mv_forget_hc_spec gauges_hc_hooks_default nb mv mc
              wf_gauges_hc_hooks_default Hmv Hmc) as [Hpt Hfind].
  split; [exact Hpt |].
  intros b v H. rewrite Hfind in H.
  destruct (am_find b mv) as [v0|] eqn:E; [| discriminate].
  inversion H. apply gv_forget1_wf; [exact Wn | split; assumption | exact (W _ _ E)].
Qed.
