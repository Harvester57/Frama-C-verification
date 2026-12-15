(** * LocationsSpec: verified model of Frama-C [Addresses.Bits] and [Locations].

    Bit addresses are the frozen [ModelTypes.addr_bits] ([ABTop bs org] or a
    sorted map from bases to non-bottom [ival_in] offsets); byte addresses use
    the same type read in bytes.  Locations pair an address with a size
    ([SValue n] or [STop]).

    Not modelled: [Bits.convert_absolute_addresses] and
    [Bits.remove_absolute_addresses].  Absolute bases are kept as ordinary
    bases (no rewriting between absolute ranges and integers bound to
    [NULL]); the conversions below only scale offsets.

    Not modelled either: [Base.final_empty_struct] (we have no C types).
    For a zero-size access, the possibly-valid offsets use [max + 1] (as if
    the base could end with an empty struct, which over-approximates both
    Frama-C cases), and the surely-valid offsets use [max]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: [ival_in] toolkit                                              *)
(** ========================================================================= *)

Definition ii_top : ival_in := IRange None None 0 1.

Lemma ii_top_wf : wf_ival_in ii_top.
Proof. simpl. repeat split; lia. Qed.

Lemma ii_top_gamma : forall z, gamma_ival_in ii_top z.
Proof. intros z. simpl. repeat split. apply Z.mod_1_r. Qed.

Definition ii_nonbot (iv : ival_in) : option ival_in :=
  match iv with
  | IBot => None
  | _ => Some iv
  end.

Definition opt_gamma_ii (o : option ival_in) (z : Z) : Prop :=
  match o with
  | Some iv => gamma_ival_in iv z
  | None => False
  end.

Lemma ii_nonbot_gamma : forall iv z, opt_gamma_ii (ii_nonbot iv) z <-> gamma_ival_in iv z.
Proof. intros [| lo hi r m] z; simpl; tauto. Qed.

Lemma ii_nonbot_some : forall iv iv', ii_nonbot iv = Some iv' -> iv' = iv /\ iv <> IBot.
Proof.
  intros [| lo hi r m] iv' H; simpl in H; [discriminate |].
  inversion H; subst. split; [reflexivity | discriminate].
Qed.

(** Option bounds. *)

Definition lo_meet (l1 l2 : option Z) : option Z :=
  match l1, l2 with
  | Some a, Some b => Some (Z.max a b)
  | Some a, None => Some a
  | None, l => l
  end.

Definition hi_meet (h1 h2 : option Z) : option Z :=
  match h1, h2 with
  | Some a, Some b => Some (Z.min a b)
  | Some a, None => Some a
  | None, h => h
  end.

Definition lo_join (l1 l2 : option Z) : option Z :=
  match l1, l2 with
  | Some a, Some b => Some (Z.min a b)
  | _, _ => None
  end.

Definition hi_join (h1 h2 : option Z) : option Z :=
  match h1, h2 with
  | Some a, Some b => Some (Z.max a b)
  | _, _ => None
  end.

Lemma lo_meet_iff : forall l1 l2 z,
  bound_le (lo_meet l1 l2) z <-> bound_le l1 z /\ bound_le l2 z.
Proof.
  intros [a |] [c |] z; simpl;
    (split; [intros H; split; lia | intros [H1 H2]; lia]).
Qed.

Lemma hi_meet_iff : forall h1 h2 z,
  bound_ge (hi_meet h1 h2) z <-> bound_ge h1 z /\ bound_ge h2 z.
Proof.
  intros [a |] [c |] z; simpl;
    (split; [intros H; split; lia | intros [H1 H2]; lia]).
Qed.

Lemma lo_join_l : forall l1 l2 z, bound_le l1 z -> bound_le (lo_join l1 l2) z.
Proof. intros [a |] [c |] z H; simpl in *; lia. Qed.

Lemma lo_join_r : forall l1 l2 z, bound_le l2 z -> bound_le (lo_join l1 l2) z.
Proof. intros [a |] [c |] z H; simpl in *; lia. Qed.

Lemma hi_join_l : forall h1 h2 z, bound_ge h1 z -> bound_ge (hi_join h1 h2) z.
Proof. intros [a |] [c |] z H; simpl in *; lia. Qed.

Lemma hi_join_r : forall h1 h2 z, bound_ge h2 z -> bound_ge (hi_join h1 h2) z.
Proof. intros [a |] [c |] z H; simpl in *; lia. Qed.

Definition bound_cong (b : option Z) (r m : Z) : Prop :=
  match b with
  | Some a => a mod m = r
  | None => True
  end.

Definition bounds_ordered (lo hi : option Z) : Prop :=
  match lo, hi with
  | Some a, Some b => a <= b
  | _, _ => True
  end.

Lemma wf_ival_in_range_iff : forall lo hi r m,
  wf_ival_in (IRange lo hi r m) <->
  0 < m /\ 0 <= r < m /\ bound_cong lo r m /\ bound_cong hi r m /\ bounds_ordered lo hi.
Proof. intros lo hi r m. simpl. tauto. Qed.

Lemma lo_join_cong : forall l1 l2 r m,
  bound_cong l1 r m -> bound_cong l2 r m -> bound_cong (lo_join l1 l2) r m.
Proof.
  intros [a |] [c |] r m H1 H2; simpl in *; try exact I.
  destruct (Z.min_spec a c) as [[_ E] | [_ E]]; rewrite E; assumption.
Qed.

Lemma hi_join_cong : forall h1 h2 r m,
  bound_cong h1 r m -> bound_cong h2 r m -> bound_cong (hi_join h1 h2) r m.
Proof.
  intros [a |] [c |] r m H1 H2; simpl in *; try exact I.
  destruct (Z.max_spec a c) as [[_ E] | [_ E]]; rewrite E; assumption.
Qed.

Lemma join_ordered : forall l1 h1 l2 h2,
  bounds_ordered l1 h1 -> bounds_ordered l2 h2 ->
  bounds_ordered (lo_join l1 l2) (hi_join h1 h2).
Proof.
  intros [a |] [b |] [c |] [d |] H1 H2; simpl in *; try exact I; lia.
Qed.

Lemma bound_cong_1 : forall b, bound_cong b 0 1.
Proof. intros [a |]; simpl; [apply Z.mod_1_r | exact I]. Qed.

(** Normalized congruence interval: bounds rounded to the congruence,
    bottom when empty (Frama-C [Ival.inject_interval] guarded by
    [min <= max] after rounding). *)
Definition mk_range (lo hi : option Z) (r m : Z) : ival_in :=
  let lo' := match lo with Some a => Some (round_up_mod a r m) | None => None end in
  let hi' := match hi with Some b => Some (round_down_mod b r m) | None => None end in
  match lo', hi' with
  | Some a, Some b => if a <=? b then IRange lo' hi' r m else IBot
  | _, _ => IRange lo' hi' r m
  end.

Lemma ru_le_iff : forall a r m z,
  0 < m -> 0 <= r < m -> z mod m = r -> (round_up_mod a r m <= z <-> a <= z).
Proof.
  intros a r m z Hm Hr Hz. pose proof (round_up_mod_ge a r m Hm). split; intros H'.
  - lia.
  - apply round_up_mod_least; assumption.
Qed.

Lemma rd_ge_iff : forall b r m z,
  0 < m -> 0 <= r < m -> z mod m = r -> (z <= round_down_mod b r m <-> z <= b).
Proof.
  intros b r m z Hm Hr Hz. pose proof (round_down_mod_le b r m Hm). split; intros H'.
  - lia.
  - apply round_down_mod_greatest; assumption.
Qed.

Lemma mk_range_wf : forall lo hi r m, 0 < m -> 0 <= r < m -> wf_ival_in (mk_range lo hi r m).
Proof.
  intros lo hi r m Hm Hr. unfold mk_range.
  pose proof (fun a => round_up_mod_mod a r m Hm Hr) as RU.
  pose proof (fun b => round_down_mod_mod b r m Hm Hr) as RD.
  destruct lo as [a |]; destruct hi as [b |].
  - destruct (Z.leb_spec (round_up_mod a r m) (round_down_mod b r m)) as [H | H]; [| exact I].
    apply wf_ival_in_range_iff. simpl. repeat split; try lia; [apply RU | apply RD].
  - apply wf_ival_in_range_iff. simpl. repeat split; try lia. apply RU.
  - apply wf_ival_in_range_iff. simpl. repeat split; try lia. apply RD.
  - apply wf_ival_in_range_iff. simpl. repeat split; lia.
Qed.

Lemma mk_range_iff : forall lo hi r m z, 0 < m -> 0 <= r < m ->
  (gamma_ival_in (mk_range lo hi r m) z <->
   bound_le lo z /\ bound_ge hi z /\ z mod m = r).
Proof.
  intros lo hi r m z Hm Hr. unfold mk_range.
  destruct lo as [a |]; destruct hi as [b |].
  - destruct (Z.leb_spec (round_up_mod a r m) (round_down_mod b r m)) as [Hab | Hab];
      simpl.
    + split; intros (H1 & H2 & H3).
      * rewrite (ru_le_iff a r m z Hm Hr H3) in H1.
        rewrite (rd_ge_iff b r m z Hm Hr H3) in H2. tauto.
      * rewrite <- (ru_le_iff a r m z Hm Hr H3) in H1.
        rewrite <- (rd_ge_iff b r m z Hm Hr H3) in H2. tauto.
    + split; [contradiction |]. intros (H1 & H2 & H3).
      rewrite <- (ru_le_iff a r m z Hm Hr H3) in H1.
      rewrite <- (rd_ge_iff b r m z Hm Hr H3) in H2. lia.
  - simpl. split; intros (H1 & H2 & H3).
    + rewrite (ru_le_iff a r m z Hm Hr H3) in H1. tauto.
    + rewrite <- (ru_le_iff a r m z Hm Hr H3) in H1. tauto.
  - simpl. split; intros (H1 & H2 & H3).
    + rewrite (rd_ge_iff b r m z Hm Hr H3) in H2. tauto.
    + rewrite <- (rd_ge_iff b r m z Hm Hr H3) in H2. tauto.
  - simpl. tauto.
Qed.

Definition ii_modu1 (iv : ival_in) : Prop :=
  match iv with
  | IBot => True
  | IRange _ _ r m => r = 0 /\ m = 1
  end.

Lemma mk_range_modu1 : forall lo hi, ii_modu1 (mk_range lo hi 0 1).
Proof.
  intros [a |] [b |]; unfold mk_range; simpl; try (split; reflexivity).
  destruct (round_up_mod a 0 1 <=? round_down_mod b 0 1); simpl; [split; reflexivity | exact I].
Qed.

Lemma ii_modu1_gamma : forall lo hi r m z,
  ii_modu1 (IRange lo hi r m) ->
  (gamma_ival_in (IRange lo hi r m) z <-> bound_le lo z /\ bound_ge hi z).
Proof.
  intros lo hi r m z [Er Em]. subst. simpl. rewrite Z.mod_1_r. tauto.
Qed.

(** Sound intersection: always a subset of the left operand and a superset
    of the intersection; exact when the right operand has modulus 1. *)
Definition ii_narrow (a b : ival_in) : ival_in :=
  match a, b with
  | IBot, _ | _, IBot => IBot
  | IRange l1 h1 r1 m1, IRange l2 h2 r2 m2 =>
      if m2 =? 1 then mk_range (lo_meet l1 l2) (hi_meet h1 h2) r1 m1
      else if m1 =? 1 then mk_range (lo_meet l1 l2) (hi_meet h1 h2) r2 m2
      else mk_range (lo_meet l1 l2) (hi_meet h1 h2) r1 m1
  end.

Lemma ii_narrow_wf : forall a b, wf_ival_in a -> wf_ival_in b -> wf_ival_in (ii_narrow a b).
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] H1 H2; cbn [ii_narrow]; try exact I.
  destruct H1 as (Hm1 & Hr1 & _). destruct H2 as (Hm2 & Hr2 & _).
  destruct (m2 =? 1); [| destruct (m1 =? 1)]; apply mk_range_wf; lia.
Qed.

Lemma ii_narrow_sound : forall a b z,
  wf_ival_in a -> wf_ival_in b -> gamma_ival_in a z -> gamma_ival_in b z ->
  gamma_ival_in (ii_narrow a b) z.
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] z H1 H2 G1 G2; cbn [ii_narrow];
    try exact (False_ind _ G1); try exact (False_ind _ G2).
  destruct H1 as (Hm1 & Hr1 & _). destruct H2 as (Hm2 & Hr2 & _).
  destruct G1 as (A1 & B1 & C1). destruct G2 as (A2 & B2 & C2).
  destruct (m2 =? 1); [| destruct (m1 =? 1)]; rewrite mk_range_iff by lia;
    (split; [apply lo_meet_iff; tauto | split; [apply hi_meet_iff; tauto | assumption]]).
Qed.

Lemma ii_narrow_reduce_l : forall a b z,
  wf_ival_in a -> wf_ival_in b -> gamma_ival_in (ii_narrow a b) z -> gamma_ival_in a z.
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] z H1 H2 G; cbn [ii_narrow] in G;
    try exact (False_ind _ G).
  destruct H1 as (Hm1 & Hr1 & _). destruct H2 as (Hm2 & Hr2 & _).
  destruct (Z.eqb_spec m2 1) as [E2 | E2]; [| destruct (Z.eqb_spec m1 1) as [E1 | E1]];
    rewrite mk_range_iff in G by lia; destruct G as (A & B & C);
    apply lo_meet_iff in A; apply hi_meet_iff in B; simpl.
  - tauto.
  - subst m1. split; [tauto | split; [tauto |]]. rewrite Z.mod_1_r. lia.
  - tauto.
Qed.

Lemma ii_narrow_reduce_r1 : forall a b z,
  wf_ival_in a -> wf_ival_in b -> ii_modu1 b ->
  gamma_ival_in (ii_narrow a b) z -> gamma_ival_in b z.
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] z H1 H2 M G; cbn [ii_narrow] in G;
    try exact (False_ind _ G).
  destruct H1 as (Hm1 & Hr1 & _). destruct M as [Er Em]. subst r2 m2.
  rewrite Z.eqb_refl in G. rewrite mk_range_iff in G by lia.
  destruct G as (A & B & _). apply lo_meet_iff in A. apply hi_meet_iff in B.
  apply ii_modu1_gamma; [split; reflexivity | tauto].
Qed.

(** Sound hull (join): the congruence is kept when both operands share it,
    otherwise modulus 1. *)
Definition ii_hull (a b : ival_in) : ival_in :=
  match a, b with
  | IBot, x | x, IBot => x
  | IRange l1 h1 r1 m1, IRange l2 h2 r2 m2 =>
      if (m1 =? m2) && (r1 =? r2) then IRange (lo_join l1 l2) (hi_join h1 h2) r1 m1
      else IRange (lo_join l1 l2) (hi_join h1 h2) 0 1
  end.

Lemma ii_hull_wf : forall a b, wf_ival_in a -> wf_ival_in b -> wf_ival_in (ii_hull a b).
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] H1 H2; cbn [ii_hull]; try assumption.
  apply wf_ival_in_range_iff in H1. apply wf_ival_in_range_iff in H2.
  destruct H1 as (Hm1 & Hr1 & L1 & U1 & O1). destruct H2 as (Hm2 & Hr2 & L2 & U2 & O2).
  destruct ((m1 =? m2) && (r1 =? r2)) eqn:E; apply wf_ival_in_range_iff.
  - apply andb_true_iff in E. destruct E as [E1 E2].
    apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst m2 r2.
    split; [lia | split; [lia |]].
    split; [apply lo_join_cong; assumption |].
    split; [apply hi_join_cong; assumption | apply join_ordered; assumption].
  - split; [lia | split; [lia |]].
    split; [apply bound_cong_1 | split; [apply bound_cong_1 | apply join_ordered; assumption]].
Qed.

Lemma ii_hull_sound : forall a b z,
  gamma_ival_in a z \/ gamma_ival_in b z -> gamma_ival_in (ii_hull a b) z.
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] z G; cbn [ii_hull];
    try (destruct G as [G | G]; [exact (False_ind _ G) | exact G]);
    try (destruct G as [G | G]; [exact G | exact (False_ind _ G)]).
  destruct ((m1 =? m2) && (r1 =? r2)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2].
    apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst m2 r2.
    destruct G as [(A & B & C) | (A & B & C)]; simpl.
    + split; [apply lo_join_l; exact A | split; [apply hi_join_l; exact B | exact C]].
    + split; [apply lo_join_r; exact A | split; [apply hi_join_r; exact B | exact C]].
  - simpl. rewrite Z.mod_1_r.
    destruct G as [(A & B & _) | (A & B & _)].
    + split; [apply lo_join_l; exact A | split; [apply hi_join_l; exact B | reflexivity]].
    + split; [apply lo_join_r; exact A | split; [apply hi_join_r; exact B | reflexivity]].
Qed.

Lemma ii_hull_nonbot : forall a b, a <> IBot -> ii_hull a b <> IBot.
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] H; cbn [ii_hull]; try congruence.
  destruct ((m1 =? m2) && (r1 =? r2)); discriminate.
Qed.

Lemma ii_hull_modu1 : forall a b, ii_modu1 a -> ii_modu1 b -> ii_modu1 (ii_hull a b).
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] H1 H2; cbn [ii_hull]; try assumption.
  destruct H1 as [E1 F1]. destruct H2 as [E2 F2]. subst.
  simpl. split; reflexivity.
Qed.

(** Cardinal at most one (Frama-C [Ival.cardinal_zero_or_one]). *)
Definition ii_card01 (iv : ival_in) : bool :=
  match iv with
  | IBot => true
  | IRange (Some a) (Some b) _ _ => Z.eqb a b
  | _ => false
  end.

Lemma ii_card01_spec : forall iv x y,
  ii_card01 iv = true -> gamma_ival_in iv x -> gamma_ival_in iv y -> x = y.
Proof.
  intros [| [a |] [c |] r m] x y H Hx Hy; simpl in *; try discriminate; try contradiction.
  apply Z.eqb_eq in H. destruct Hx as (A & B & _). destruct Hy as (C & D & _). lia.
Qed.

(** Scaling by 8 (bytes to bits): exact. *)
Definition ii_scale8 (iv : ival_in) : ival_in :=
  match iv with
  | IBot => IBot
  | IRange lo hi r m =>
      IRange (option_map (Z.mul 8) lo) (option_map (Z.mul 8) hi) (8 * r) (8 * m)
  end.

Lemma ii_scale8_wf : forall iv, wf_ival_in iv -> wf_ival_in (ii_scale8 iv).
Proof.
  intros [| lo hi r m] H; [exact I |].
  apply wf_ival_in_range_iff in H. destruct H as (Hm & Hr & L & U & O).
  apply wf_ival_in_range_iff. split; [lia | split; [lia |]].
  split; [| split].
  - destruct lo as [a |]; cbn [bound_cong option_map] in *; [| exact I].
    rewrite Z.mul_mod_distr_l by lia. rewrite L. reflexivity.
  - destruct hi as [b |]; cbn [bound_cong option_map] in *; [| exact I].
    rewrite Z.mul_mod_distr_l by lia. rewrite U. reflexivity.
  - destruct lo as [a |]; destruct hi as [b |]; cbn [bounds_ordered option_map] in *;
      try exact I. lia.
Qed.

Lemma ii_scale8_iff : forall iv z,
  (gamma_ival_in iv z <-> gamma_ival_in (ii_scale8 iv) (8 * z)).
Proof.
  intros [| lo hi r m] z; cbn [ii_scale8 gamma_ival_in]; [tauto |].
  destruct (Z.eq_dec m 0) as [Em | Em].
  - subst m. rewrite Z.mul_0_r, !Z.mod_0_r.
    destruct lo as [a |]; destruct hi as [b |]; cbn [bound_le bound_ge option_map]; lia.
  - rewrite Z.mul_mod_distr_l by lia.
    destruct lo as [a |]; destruct hi as [b |]; cbn [bound_le bound_ge option_map]; lia.
Qed.

Lemma ii_scale8_inv : forall iv z',
  wf_ival_in iv -> gamma_ival_in (ii_scale8 iv) z' ->
  exists z, z' = 8 * z /\ gamma_ival_in iv z.
Proof.
  intros [| lo hi r m] z' Hwf G; [contradiction |].
  destruct Hwf as (Hm & _).
  destruct G as (A & B & C).
  pose proof (Z.div_mod z' (8 * m) ltac:(lia)) as Hd. rewrite C in Hd.
  exists (m * (z' / (8 * m)) + r). split; [rewrite Hd at 1; ring |].
  apply (ii_scale8_iff (IRange lo hi r m) _).
  replace (8 * (m * (z' / (8 * m)) + r)) with z' by (rewrite Hd at 1; ring).
  split; [exact A | split; [exact B | exact C]].
Qed.

(** Division by 8 (bits to bytes), over-approximation of [{z / 8}]. *)

Lemma div8_cong : forall z r k,
  0 < k -> 0 <= r < 8 * k -> z mod (8 * k) = r -> (z / 8) mod k = r / 8.
Proof.
  intros z r k Hk Hr Hz.
  pose proof (Z.div_mod z (8 * k) ltac:(lia)) as Hd. rewrite Hz in Hd.
  set (q := z / (8 * k)) in *.
  assert (E : z / 8 = r / 8 + q * k).
  { rewrite Hd. replace (8 * k * q + r) with (k * q * 8 + r) by ring.
    rewrite Z.div_add_l by lia. ring. }
  rewrite E. rewrite Z.mod_add by lia. apply Z.mod_small.
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Definition ii_div8 (iv : ival_in) : ival_in :=
  match iv with
  | IBot => IBot
  | IRange lo hi r m =>
      if m mod 8 =? 0
      then mk_range (option_map (fun a => a / 8) lo) (option_map (fun b => b / 8) hi)
             (r / 8) (m / 8)
      else mk_range (option_map (fun a => a / 8) lo) (option_map (fun b => b / 8) hi) 0 1
  end.

Lemma div8_params : forall r m,
  0 < m -> 0 <= r < m -> m mod 8 = 0 ->
  m = 8 * (m / 8) /\ 0 < m / 8 /\ 0 <= r / 8 < m / 8.
Proof.
  intros r m Hm Hr H8.
  pose proof (Z.div_mod m 8 ltac:(lia)) as Hd. rewrite H8 in Hd.
  split; [lia |]. split; [lia |].
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma ii_div8_wf : forall iv, wf_ival_in iv -> wf_ival_in (ii_div8 iv).
Proof.
  intros [| lo hi r m] H; [exact I |]. destruct H as (Hm & Hr & _). cbn [ii_div8].
  destruct (Z.eqb_spec (m mod 8) 0) as [E | E].
  - destruct (div8_params r m Hm Hr E) as (_ & Hk & Hrk). apply mk_range_wf; lia.
  - apply mk_range_wf; lia.
Qed.

Lemma ii_div8_sound : forall iv z,
  wf_ival_in iv -> gamma_ival_in iv z -> gamma_ival_in (ii_div8 iv) (z / 8).
Proof.
  intros [| lo hi r m] z H G; [contradiction |]. destruct H as (Hm & Hr & _).
  destruct G as (A & B & C). cbn [ii_div8].
  assert (Hb : bound_le (option_map (fun a => a / 8) lo) (z / 8) /\
               bound_ge (option_map (fun b => b / 8) hi) (z / 8)).
  { split.
    - destruct lo as [a |]; cbn [bound_le bound_ge option_map] in *; [apply Z.div_le_mono; lia | exact I].
    - destruct hi as [b |]; cbn [bound_le bound_ge option_map] in *; [apply Z.div_le_mono; lia | exact I]. }
  destruct (Z.eqb_spec (m mod 8) 0) as [E | E].
  - destruct (div8_params r m Hm Hr E) as (Hm8 & Hk & Hrk).
    rewrite mk_range_iff by lia. split; [tauto | split; [tauto |]].
    apply div8_cong; [lia | lia |]. rewrite <- Hm8. exact C.
  - rewrite mk_range_iff by lia. split; [tauto | split; [tauto | apply Z.mod_1_r]].
Qed.

(** Division by 8, under-approximation: only byte offsets [ob] such that
    the bit offset [8 * ob] is in the set. *)
Definition ii_div8_under (iv : ival_in) : ival_in :=
  match iv with
  | IBot => IBot
  | IRange lo hi r m =>
      if (m mod 8 =? 0) && (r mod 8 =? 0)
      then mk_range (option_map (fun a => (a + 7) / 8) lo) (option_map (fun b => b / 8) hi)
             (r / 8) (m / 8)
      else if (8 mod m =? 0) && (r =? 0)
      then mk_range (option_map (fun a => (a + 7) / 8) lo) (option_map (fun b => b / 8) hi) 0 1
      else IBot
  end.

Lemma ii_div8_under_wf : forall iv, wf_ival_in iv -> wf_ival_in (ii_div8_under iv).
Proof.
  intros [| lo hi r m] H; [exact I |]. destruct H as (Hm & Hr & _). cbn [ii_div8_under].
  destruct ((m mod 8 =? 0) && (r mod 8 =? 0)) eqn:E1.
  - apply andb_true_iff in E1. destruct E1 as [E1 _]. apply Z.eqb_eq in E1.
    destruct (div8_params r m Hm Hr E1) as (_ & Hk & Hrk). apply mk_range_wf; lia.
  - destruct ((8 mod m =? 0) && (r =? 0)); [apply mk_range_wf; lia | exact I].
Qed.

Lemma ii_div8_under_sound : forall iv ob,
  wf_ival_in iv -> gamma_ival_in (ii_div8_under iv) ob -> gamma_ival_in iv (8 * ob).
Proof.
  intros [| lo hi r m] ob H G; [contradiction |]. destruct H as (Hm & Hr & _).
  cbn [ii_div8_under] in G.
  assert (Hb : forall r' m', 0 < m' -> 0 <= r' < m' ->
    gamma_ival_in (mk_range (option_map (fun a => (a + 7) / 8) lo)
                     (option_map (fun b => b / 8) hi) r' m') ob ->
    bound_le lo (8 * ob) /\ bound_ge hi (8 * ob) /\ ob mod m' = r').
  { intros r' m' Hm' Hr' G'. rewrite mk_range_iff in G' by lia. destruct G' as (A & B & C).
    split; [| split; [| exact C]].
    - destruct lo as [a |]; cbn [bound_le bound_ge option_map] in *; [| exact I].
      pose proof (Z.div_mod (a + 7) 8 ltac:(lia)) as Hd.
      pose proof (Z.mod_pos_bound (a + 7) 8 ltac:(lia)). lia.
    - destruct hi as [b |]; cbn [bound_le bound_ge option_map] in *; [| exact I].
      pose proof (Z.div_mod b 8 ltac:(lia)) as Hd.
      pose proof (Z.mod_pos_bound b 8 ltac:(lia)). lia. }
  destruct ((m mod 8 =? 0) && (r mod 8 =? 0)) eqn:E1.
  - apply andb_true_iff in E1. destruct E1 as [E1 E2].
    apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
    destruct (div8_params r m Hm Hr E1) as (Hm8 & Hk & Hrk).
    destruct (Hb (r / 8) (m / 8) Hk Hrk G) as (A & B & C).
    cbn [gamma_ival_in]. split; [exact A | split; [exact B |]].
    rewrite Hm8. rewrite Z.mul_mod_distr_l by lia. rewrite C.
    pose proof (Z.div_mod r 8 ltac:(lia)) as Hd. rewrite E2 in Hd. lia.
  - destruct ((8 mod m =? 0) && (r =? 0)) eqn:E3; [| contradiction].
    apply andb_true_iff in E3. destruct E3 as [E3 E4].
    apply Z.eqb_eq in E3. apply Z.eqb_eq in E4. subst r.
    destruct (Hb 0 1 ltac:(lia) ltac:(lia) G) as (A & B & _).
    cbn [gamma_ival_in]. split; [exact A | split; [exact B |]].
    pose proof (Z.div_mod 8 m ltac:(lia)) as Hd. rewrite E3 in Hd.
    set (t := 8 / m) in *. assert (H8 : 8 = m * t) by lia.
    replace (8 * ob) with ((t * ob) * m) by (rewrite H8; ring).
    apply Z.mod_mul. lia.
Qed.

Definition ii_mult8 : ival_in := IRange None None 0 8.

Lemma ii_mult8_wf : wf_ival_in ii_mult8.
Proof. apply wf_ival_in_range_iff. cbn [bound_cong bounds_ordered]. repeat split; lia. Qed.

Lemma ii_mult8_gamma : forall z, z mod 8 = 0 -> gamma_ival_in ii_mult8 z.
Proof. intros z H. cbn [gamma_ival_in ii_mult8 bound_le bound_ge]. tauto. Qed.

(** ========================================================================= *)
(** Section 2: Bit addresses ([Addresses.Bits])                               *)
(** ========================================================================= *)

Definition ab_ok (k : Z) (iv : ival_in) : Prop := 0 <= k /\ wf_ival_in iv /\ iv <> IBot.

Lemma wf_abmap_iff : forall m,
  wf_addr (ABMap m) <-> sorted_keys m /\ forall k iv, am_find k m = Some iv -> ab_ok k iv.
Proof.
  intros m. simpl. split.
  - intros [Hs Hf]. split; [exact Hs |]. exact (proj1 (am_forall_find _ ab_ok m Hs) Hf).
  - intros [Hs Hf]. split; [exact Hs |]. exact (proj2 (am_forall_find _ ab_ok m Hs) Hf).
Qed.

Lemma wf_abmap_find : forall m k iv,
  wf_addr (ABMap m) -> am_find k m = Some iv -> ab_ok k iv.
Proof. intros m k iv H E. apply wf_abmap_iff in H. exact (proj2 H k iv E). Qed.

Lemma gamma_abmap_iff : forall m b o,
  gamma_addr (ABMap m) b o <-> opt_gamma_ii (am_find b m) o.
Proof.
  intros m b o. simpl. destruct (am_find b m) as [iv |]; simpl.
  - split; [intros [iv' [E H]]; inversion E; subst; exact H | intros H; exists iv; auto].
  - split; [intros [iv' [E _]]; discriminate | contradiction].
Qed.

Lemma gamma_addr_nonneg : forall a b o, wf_addr a -> gamma_addr a b o -> 0 <= b.
Proof.
  intros [bs org | m] b o Ha G; [exact (bs_mem_nonneg b bs Ha G) |].
  destruct G as [iv [E _]]. exact (proj1 (wf_abmap_find m b iv Ha E)).
Qed.

Lemma gamma_abmap_in : forall m b o,
  wf_addr (ABMap m) -> gamma_addr (ABMap m) b o ->
  exists iv, am_find b m = Some iv /\ In (b, iv) m /\ gamma_ival_in iv o /\ ab_ok b iv.
Proof.
  intros m b o Ha [iv [E G]]. exists iv. split; [exact E |].
  split; [apply (am_find_In _ b iv m (proj1 Ha)); exact E |].
  split; [exact G | exact (wf_abmap_find m b iv Ha E)].
Qed.

(** Filter-map building address maps and zone maps, dropping bottoms. *)
Definition afm {A : Type} (g : Z -> A -> ival_in) (m : list (Z * A)) : list (Z * ival_in) :=
  am_filter_map (fun k v => ii_nonbot (g k v)) m.

Definition zfm {A : Type} (g : Z -> A -> int_intervals) (m : list (Z * A))
  : list (Z * int_intervals) :=
  am_filter_map (fun k v => itv_nonbot (g k v)) m.

Lemma afm_wf : forall A (g : Z -> A -> ival_in) (m : list (Z * A)),
  sorted_keys m ->
  (forall k v, am_find k m = Some v -> 0 <= k /\ wf_ival_in (g k v)) ->
  wf_addr (ABMap (afm g m)).
Proof.
  intros A g m S H. apply wf_abmap_iff. split; [apply am_filter_map_sorted; exact S |].
  intros k iv Hf. unfold afm in Hf. rewrite am_find_filter_map in Hf by exact S.
  destruct (am_find k m) as [v |] eqn:E; [| discriminate].
  apply ii_nonbot_some in Hf. destruct Hf as [Hiv Hn]. subst iv.
  destruct (H k v E) as [Hk Hw]. split; [exact Hk | split; [exact Hw | exact Hn]].
Qed.

Lemma afm_gamma : forall A (g : Z -> A -> ival_in) (m : list (Z * A)) b o,
  sorted_keys m ->
  (gamma_addr (ABMap (afm g m)) b o <->
   exists v, am_find b m = Some v /\ gamma_ival_in (g b v) o).
Proof.
  intros A g m b o S. rewrite gamma_abmap_iff. unfold afm.
  rewrite am_find_filter_map by exact S.
  destruct (am_find b m) as [v |].
  - rewrite ii_nonbot_gamma. split.
    + intros H. exists v. split; [reflexivity | exact H].
    + intros [v' [E H]]. inversion E; subst. exact H.
  - split; [intros H; exact (False_ind _ H) | intros [v' [E _]]; discriminate].
Qed.

Lemma zfm_wf : forall A (g : Z -> A -> int_intervals) (m : list (Z * A)),
  sorted_keys m ->
  (forall k v, am_find k m = Some v -> 0 <= k /\ wf_itvs (g k v)) ->
  wf_zone (ZMap (zfm g m)).
Proof.
  intros A g m S H. apply wf_zmap_iff. split; [apply am_filter_map_sorted; exact S |].
  intros k s Hf. unfold zfm in Hf. rewrite am_find_filter_map in Hf by exact S.
  destruct (am_find k m) as [v |] eqn:E; [| discriminate].
  apply itv_nonbot_some in Hf. destruct Hf as [Hs Hn]. subst s.
  destruct (H k v E) as [Hk Hw]. split; [exact Hk | split; [exact Hw | exact Hn]].
Qed.

Lemma zfm_gamma : forall A (g : Z -> A -> int_intervals) (m : list (Z * A)) b p,
  sorted_keys m ->
  (gamma_zone (ZMap (zfm g m)) b p <->
   exists v, am_find b m = Some v /\ gamma_itvs (g b v) p).
Proof.
  intros A g m b p S. rewrite gamma_zmap_iff. unfold zfm.
  rewrite am_find_filter_map by exact S.
  destruct (am_find b m) as [v |].
  - rewrite itv_nonbot_gamma. split.
    + intros H. exists v. split; [reflexivity | exact H].
    + intros [v' [E H]]. inversion E; subst. exact H.
  - split; [intros H; exact (False_ind _ H) | intros [v' [E _]]; discriminate].
Qed.

(** Bases of a [BSFin] set as a sorted map to [unit]. *)
Lemma tag_ok : forall s k v,
  wf_bs (CvalTypes.BSFin s) -> am_find k (tag s) = Some v -> 0 <= k.
Proof.
  intros s k [] Hs E. apply wf_bs_fin_iff in Hs. destruct Hs as [S P].
  apply P. apply (tag_find s k S). exact E.
Qed.

Lemma tag_mem : forall s k,
  wf_bs (CvalTypes.BSFin s) -> (In k s <-> exists v, am_find k (tag s) = Some v).
Proof.
  intros s k Hs. apply wf_bs_fin_iff in Hs. destruct Hs as [S _].
  rewrite (tag_find s k S). split; [intros E; exists tt; exact E | intros [[] E]; exact E].
Qed.

Lemma tag_sorted_wf : forall s, wf_bs (CvalTypes.BSFin s) -> sorted_keys (tag s).
Proof. intros s Hs. apply tag_sorted. apply wf_bs_fin_iff in Hs. exact (proj1 Hs). Qed.

(** Bottom, top, inject, add. *)

Definition ab_bottom : addr_bits := ABMap [].
Definition ab_top : addr_bits := ABTop CvalTypes.BSTop 0.

Theorem ab_bottom_wf : wf_addr ab_bottom.
Proof. split; [exact I | constructor]. Qed.

Theorem ab_top_wf : wf_addr ab_top.
Proof. exact I. Qed.

Theorem ab_bottom_empty : forall b o, ~ gamma_addr ab_bottom b o.
Proof. intros b o [iv [E _]]. discriminate. Qed.

Theorem ab_top_full : forall b o, 0 <= b -> gamma_addr ab_top b o.
Proof. intros b o H. exact H. Qed.

Definition ab_inject (b : base_id) (iv : ival_in) : addr_bits :=
  match iv with
  | IBot => ABMap []
  | _ => ABMap [(b, iv)]
  end.

Theorem ab_inject_wf : forall b iv, 0 <= b -> wf_ival_in iv -> wf_addr (ab_inject b iv).
Proof.
  intros b [| lo hi r m] Hb Hw; [exact ab_bottom_wf |].
  split; [exact I | constructor; [| constructor]].
  simpl. split; [exact Hb | split; [exact Hw | discriminate]].
Qed.

Theorem ab_inject_iff : forall b iv b' o,
  gamma_addr (ab_inject b iv) b' o <-> b' = b /\ gamma_ival_in iv o.
Proof.
  intros b [| lo hi r m] b' o.
  - simpl. split; [intros [x [E _]]; discriminate | intros [_ []]].
  - unfold ab_inject. rewrite gamma_abmap_iff. cbn [am_find].
    destruct (Z.eqb_spec b b') as [E | E].
    + subst. simpl. tauto.
    + destruct (b' <? b); simpl; (split; [contradiction | intros [H _]; congruence]).
Qed.

(** [add b iv a]: joins [iv] into the binding of [b] (sound hull). *)
Definition ab_add (b : base_id) (iv : ival_in) (a : addr_bits) : addr_bits :=
  match iv with
  | IBot => a
  | _ =>
      match a with
      | ABTop CvalTypes.BSTop _ => a
      | ABTop (CvalTypes.BSFin l) o => ABTop (CvalTypes.BSFin (ls_add b l)) o
      | ABMap m =>
          ABMap (am_add b (match am_find b m with
                           | Some old => ii_hull old iv
                           | None => iv
                           end) m)
      end
  end.

Theorem ab_add_wf : forall b iv a,
  0 <= b -> wf_ival_in iv -> wf_addr a -> wf_addr (ab_add b iv a).
Proof.
  intros b [| lo hi r m] a Hb Hw Ha; [exact Ha |].
  destruct a as [[| l] org | mm]; cbn [ab_add]; [exact Ha | |].
  - apply wf_bs_fin_iff in Ha. destruct Ha as [S P]. apply wf_bs_fin_iff.
    split; [apply ls_add_sorted; exact S |].
    intros k Hk. apply ls_add_in in Hk; [| exact S].
    destruct Hk as [Hk | Hk]; [lia | apply P; exact Hk].
  - pose proof (proj1 Ha) as S. apply wf_abmap_iff.
    split; [apply am_add_sorted; exact S |].
    intros k v Hf. rewrite am_find_add in Hf by exact S.
    destruct (Z.eqb_spec b k) as [E | E].
    + subst k. inversion Hf; subst v.
      destruct (am_find b mm) as [old |] eqn:Eo.
      * destruct (wf_abmap_find mm b old Ha Eo) as (_ & Wo & No).
        split; [exact Hb | split; [apply ii_hull_wf; assumption | apply ii_hull_nonbot; exact No]].
      * split; [exact Hb | split; [exact Hw | discriminate]].
    + exact (wf_abmap_find mm k v Ha Hf).
Qed.

Theorem ab_add_keep : forall b iv a b' o,
  wf_addr a -> gamma_addr a b' o -> gamma_addr (ab_add b iv a) b' o.
Proof.
  intros b [| lo hi r m] a b' o Ha G; [exact G |].
  destruct a as [[| l] org | mm]; cbn [ab_add]; [exact G | |].
  - apply wf_bs_fin_iff in Ha. simpl. apply ls_add_in; [exact (proj1 Ha) | right; exact G].
  - pose proof (proj1 Ha) as S. destruct G as [v [Ev Gv]].
    apply gamma_abmap_iff. rewrite am_find_add by exact S.
    destruct (Z.eqb_spec b b') as [E | E].
    + subst b'. rewrite Ev. simpl. apply ii_hull_sound. left. exact Gv.
    + rewrite Ev. exact Gv.
Qed.

Theorem ab_add_new : forall b iv a o,
  0 <= b -> wf_addr a -> gamma_ival_in iv o -> gamma_addr (ab_add b iv a) b o.
Proof.
  intros b [| lo hi r m] a o Hb Ha G; [contradiction |].
  destruct a as [[| l] org | mm]; cbn [ab_add]; [exact Hb | |].
  - apply wf_bs_fin_iff in Ha. simpl. apply ls_add_in; [exact (proj1 Ha) | left; reflexivity].
  - pose proof (proj1 Ha) as S. apply gamma_abmap_iff.
    rewrite am_find_add by exact S. rewrite Z.eqb_refl. simpl.
    destruct (am_find b mm) as [old |]; [apply ii_hull_sound; right |]; exact G.
Qed.

(** [filter_base]. *)
Definition ab_filter_base (f : base_id -> bool) (a : addr_bits) : addr_bits :=
  match a with
  | ABTop CvalTypes.BSTop _ => a
  | ABTop (CvalTypes.BSFin l) o => ABTop (CvalTypes.BSFin (ls_filter f l)) o
  | ABMap m => ABMap (am_filter (fun k _ => f k) m)
  end.

Lemma abmap_filter_key_iff : forall (g : Z -> bool) m b o,
  sorted_keys m ->
  (gamma_addr (ABMap (am_filter (fun k _ => g k) m)) b o <->
   g b = true /\ gamma_addr (ABMap m) b o).
Proof.
  intros g m b o S. rewrite !gamma_abmap_iff. rewrite am_find_filter by exact S.
  destruct (am_find b m) as [iv |]; simpl.
  - destruct (g b); simpl.
    + split; [intros H; split; [reflexivity | exact H] | intros [_ H]; exact H].
    + split; [contradiction | intros [H _]; discriminate].
  - split; [contradiction | intros [_ H]; exact H].
Qed.

Theorem ab_filter_base_wf : forall f a, wf_addr a -> wf_addr (ab_filter_base f a).
Proof.
  intros f [[| l] org | m] Ha; cbn [ab_filter_base]; [exact Ha | |].
  - apply wf_bs_fin_iff in Ha. destruct Ha as [S P]. apply wf_bs_fin_iff.
    split; [apply ls_filter_sorted; exact S |].
    intros b Hb. apply ls_filter_in in Hb; [apply P; exact (proj2 Hb) | exact S].
  - pose proof (proj1 Ha) as S. apply wf_abmap_iff.
    split; [apply am_filter_sorted; exact S |].
    intros k iv Hf. rewrite am_find_filter in Hf by exact S.
    destruct (am_find k m) as [v |] eqn:E; [| discriminate].
    destruct (f k); [| discriminate]. inversion Hf; subst.
    exact (wf_abmap_find m k iv Ha E).
Qed.

Theorem ab_filter_base_exact : forall f a b o,
  wf_addr a ->
  (match a with ABTop CvalTypes.BSTop _ => False | _ => True end) ->
  (gamma_addr (ab_filter_base f a) b o <-> f b = true /\ gamma_addr a b o).
Proof.
  intros f [[| l] org | m] b o Ha Hn; [contradiction | |].
  - apply wf_bs_fin_iff in Ha. simpl. apply ls_filter_in. exact (proj1 Ha).
  - apply abmap_filter_key_iff. exact (proj1 Ha).
Qed.

Theorem ab_filter_base_sound : forall f a b o,
  wf_addr a -> f b = true -> gamma_addr a b o -> gamma_addr (ab_filter_base f a) b o.
Proof.
  intros f [[| l] org | m] b o Ha Hf G; [exact G | |];
    (apply ab_filter_base_exact; [exact Ha | exact I | split; assumption]).
Qed.

Theorem ab_filter_base_reduce : forall f a b o,
  wf_addr a -> gamma_addr (ab_filter_base f a) b o -> gamma_addr a b o.
Proof.
  intros f [[| l] org | m] b o Ha G; [exact G | |];
    (apply ab_filter_base_exact in G; [exact (proj2 G) | exact Ha | exact I]).
Qed.

(** [cardinal_zero_or_one]: weak bases are excluded. *)
Definition ab_cardinal_zero_or_one (env : model_env) (a : addr_bits) : bool :=
  match a with
  | ABTop _ _ => false
  | ABMap [] => true
  | ABMap [(b, iv)] => negb (bi_is_weak (env b)) && ii_card01 iv
  | ABMap _ => false
  end.

Theorem ab_cardinal_zero_or_one_sound : forall env a b1 o1 b2 o2,
  ab_cardinal_zero_or_one env a = true ->
  gamma_addr a b1 o1 -> gamma_addr a b2 o2 ->
  b1 = b2 /\ o1 = o2 /\ bi_is_weak (env b1) = false.
Proof.
  intros env [bs org | [| [b iv] [| kv r]]] b1 o1 b2 o2 H G1 G2;
    simpl in H; try discriminate.
  - destruct G1 as [x [E _]]. discriminate.
  - apply andb_true_iff in H. destruct H as [Hw Hc]. apply negb_true_iff in Hw.
    apply gamma_abmap_iff in G1. apply gamma_abmap_iff in G2. cbn [am_find] in G1, G2.
    destruct (Z.eqb_spec b b1) as [E1 | E1];
      [| destruct (b1 <? b); exact (False_ind _ G1)].
    destruct (Z.eqb_spec b b2) as [E2 | E2];
      [| destruct (b2 <? b); exact (False_ind _ G2)].
    subst b1 b2. simpl in G1, G2.
    split; [reflexivity | split; [exact (ii_card01_spec iv o1 o2 Hc G1 G2) | exact Hw]].
Qed.

(** Byte/bit conversions (offsets only, see the header). *)
Definition ab_map_ival (f : ival_in -> ival_in) (a : addr_bits) : addr_bits :=
  match a with
  | ABTop _ _ => a
  | ABMap m => ABMap (afm (fun _ iv => f iv) m)
  end.

Lemma ab_map_ival_wf : forall f a,
  (forall iv, wf_ival_in iv -> wf_ival_in (f iv)) -> wf_addr a -> wf_addr (ab_map_ival f a).
Proof.
  intros f [bs org | m] Hf Ha; [exact Ha |]. cbn [ab_map_ival].
  apply afm_wf; [exact (proj1 Ha) |].
  intros k v E. destruct (wf_abmap_find m k v Ha E) as (Hk & Hw & _).
  split; [exact Hk | apply Hf; exact Hw].
Qed.

Definition ab_of_bytes (a : addr_bytes) : addr_bits := ab_map_ival ii_scale8 a.
Definition ab_to_bytes (a : addr_bits) : addr_bytes := ab_map_ival ii_div8 a.
Definition ab_to_bytes_under (a : addr_bits) : addr_bytes := ab_map_ival ii_div8_under a.

Theorem ab_of_bytes_wf : forall a, wf_addr a -> wf_addr (ab_of_bytes a).
Proof. intros a Ha. apply ab_map_ival_wf; [exact ii_scale8_wf | exact Ha]. Qed.

Theorem ab_of_bytes_iff : forall a b o,
  wf_addr a -> (gamma_addr a b o <-> gamma_addr (ab_of_bytes a) b (8 * o)).
Proof.
  intros [bs org | m] b o Ha; [simpl; tauto |].
  unfold ab_of_bytes. cbn [ab_map_ival]. rewrite afm_gamma by exact (proj1 Ha). simpl.
  split.
  - intros [iv [E G]]. exists iv. split; [exact E |].
    apply (ii_scale8_iff iv o). exact G.
  - intros [iv [E G]]. exists iv. split; [exact E |].
    apply (ii_scale8_iff iv o). exact G.
Qed.

Theorem ab_of_bytes_map_exact : forall m b o',
  wf_addr (ABMap m) -> gamma_addr (ab_of_bytes (ABMap m)) b o' ->
  exists o, o' = 8 * o /\ gamma_addr (ABMap m) b o.
Proof.
  intros m b o' Ha G. unfold ab_of_bytes in G. cbn [ab_map_ival] in G.
  rewrite afm_gamma in G by exact (proj1 Ha). destruct G as [iv [E G]].
  destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
  destruct (ii_scale8_inv iv o' Hw G) as [o [Eo Go]].
  exists o. split; [exact Eo | exists iv; split; assumption].
Qed.

Theorem ab_to_bytes_wf : forall a, wf_addr a -> wf_addr (ab_to_bytes a).
Proof. intros a Ha. apply ab_map_ival_wf; [exact ii_div8_wf | exact Ha]. Qed.

Theorem ab_to_bytes_sound : forall a b o,
  wf_addr a -> gamma_addr a b o -> gamma_addr (ab_to_bytes a) b (o / 8).
Proof.
  intros [bs org | m] b o Ha G; [exact G |].
  unfold ab_to_bytes. cbn [ab_map_ival]. rewrite afm_gamma by exact (proj1 Ha).
  destruct G as [iv [E G]]. exists iv. split; [exact E |].
  destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
  exact (ii_div8_sound iv o Hw G).
Qed.

Theorem ab_to_bytes_under_wf : forall a, wf_addr a -> wf_addr (ab_to_bytes_under a).
Proof. intros a Ha. apply ab_map_ival_wf; [exact ii_div8_under_wf | exact Ha]. Qed.

Theorem ab_to_bytes_under_sound : forall a b ob,
  wf_addr a -> gamma_addr (ab_to_bytes_under a) b ob -> gamma_addr a b (8 * ob).
Proof.
  intros [bs org | m] b ob Ha G; [exact G |].
  unfold ab_to_bytes_under in G. cbn [ab_map_ival] in G.
  rewrite afm_gamma in G by exact (proj1 Ha). destruct G as [iv [E G]].
  exists iv. split; [exact E |].
  destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
  exact (ii_div8_under_sound iv ob Hw G).
Qed.

(** [intersects] on addresses (bases only, as Frama-C's [Top] cases). *)
Definition ab_intersects (a1 a2 : addr_bits) : bool :=
  match a1, a2 with
  | ABTop s1 _, ABTop s2 _ => bs_intersects s1 s2
  | ABTop CvalTypes.BSTop _, ABMap m
  | ABMap m, ABTop CvalTypes.BSTop _ => match m with [] => false | _ :: _ => true end
  | ABTop (CvalTypes.BSFin l) _, ABMap m
  | ABMap m, ABTop (CvalTypes.BSFin l) _ => existsb (fun kv => existsb (Z.eqb (fst kv)) l) m
  | ABMap m1, ABMap m2 =>
      existsb (fun kv => match am_find (fst kv) m2 with Some _ => true | None => false end) m1
  end.

Lemma abmap_nonempty : forall m b o, gamma_addr (ABMap m) b o ->
  match m with [] => false | _ :: _ => true end = true.
Proof. intros [| kv r] b o [iv [E _]]; [discriminate | reflexivity]. Qed.

Lemma abmap_in_set : forall m l b o,
  wf_addr (ABMap m) -> gamma_addr (ABMap m) b o -> In b l ->
  existsb (fun kv => existsb (Z.eqb (fst kv)) l) m = true.
Proof.
  intros m l b o Ha G Hin. destruct (gamma_abmap_in m b o Ha G) as (iv & _ & Hi & _).
  apply existsb_exists. exists (b, iv). split; [exact Hi |].
  simpl. apply existsb_eqb_iff. exact Hin.
Qed.

Theorem ab_intersects_sound : forall a1 a2 b o1 o2,
  wf_addr a1 -> wf_addr a2 -> gamma_addr a1 b o1 -> gamma_addr a2 b o2 ->
  ab_intersects a1 a2 = true.
Proof.
  intros [[| l1] org1 | m1] [[| l2] org2 | m2] b o1 o2 H1 H2 G1 G2; cbn [ab_intersects].
  - reflexivity.
  - reflexivity.
  - exact (abmap_nonempty m2 b o2 G2).
  - reflexivity.
  - exact (bs_intersects_sound _ _ b G1 G2).
  - exact (abmap_in_set m2 l1 b o2 H2 G2 G1).
  - exact (abmap_nonempty m1 b o1 G1).
  - exact (abmap_in_set m1 l2 b o1 H1 G1 G2).
  - destruct (gamma_abmap_in m1 b o1 H1 G1) as (iv1 & _ & Hi & _).
    destruct G2 as [iv2 [E2 _]].
    apply existsb_exists. exists (b, iv1). split; [exact Hi |]. simpl. rewrite E2. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Validity of accesses ([Base.valid_offset])                     *)
(** ========================================================================= *)

Definition is_write (ak : access_kind) : bool :=
  match ak with AKWrite => true | _ => false end.

Definition is_anyptr (ak : access_kind) : bool :=
  match ak with AKAnyPointer => true | _ => false end.

(** [Base.is_empty_access]: Read/Write use the access size [n]. *)
Definition is_empty_access (ak : access_kind) (n : Z) : bool :=
  match ak with
  | AKRead | AKWrite => Z.eqb n 0
  | AKObjectPointer | AKAnyPointer => true
  end.

(** [Base.last_valid_offset], over-approximated for zero-size accesses
    ([max + 1], as for a base ending with an empty struct). *)
Definition last_valid_offset (ak : access_kind) (n mx : Z) : Z :=
  match ak with
  | AKRead | AKWrite => if Z.eqb n 0 then mx + 1 else mx - (n - 1)
  | AKObjectPointer | AKAnyPointer => mx + 1
  end.

(** [Base.last_valid_offset], under-approximated ([max] for zero-size
    accesses, as for a base that does not end with an empty struct). *)
Definition last_valid_offset_under (ak : access_kind) (n mx : Z) : Z :=
  match ak with
  | AKRead | AKWrite => if Z.eqb n 0 then mx else mx - (n - 1)
  | AKObjectPointer | AKAnyPointer => mx + 1
  end.

Lemma last_under_le : forall ak n mx,
  last_valid_offset_under ak n mx <= last_valid_offset ak n mx.
Proof. intros [] n mx; cbn; try destruct (n =? 0); lia. Qed.

Lemma last_mono : forall ak n mx1 mx2, mx1 <= mx2 ->
  last_valid_offset ak n mx1 <= last_valid_offset ak n mx2.
Proof. intros [] n mx1 mx2 H; cbn; try destruct (n =? 0); lia. Qed.

Lemma last_under_mono : forall ak n mx1 mx2, mx1 <= mx2 ->
  last_valid_offset_under ak n mx1 <= last_valid_offset_under ak n mx2.
Proof. intros [] n mx1 mx2 H; cbn; try destruct (n =? 0); lia. Qed.

(** [Base.offset_for_validity ~bitfield]. *)
Definition offset_for_validity (bitfield : bool) (ak : access_kind) (n : Z)
  (val : base_validity) : ival_in :=
  match val with
  | VEmpty => if is_empty_access ak n then ival_in_singleton 0 else IBot
  | VInvalid => if is_anyptr ak then ival_in_singleton 0 else IBot
  | VKnown lo hi | VUnknown lo _ hi =>
      if bitfield then mk_range (Some lo) (Some (last_valid_offset ak n hi)) 0 1
      else mk_range (Some lo) (Some (last_valid_offset ak n hi)) 0 8
  | VVariable _ _ mx => mk_range (Some 0) (Some (last_valid_offset ak n mx)) 0 1
  end.

Lemma offset_for_validity_wf : forall bf ak n val,
  wf_ival_in (offset_for_validity bf ak n val).
Proof.
  intros bf ak n [| | lo hi | lo kh hi | w mn mx]; cbn [offset_for_validity].
  - destruct (is_anyptr ak); [apply wf_ival_in_singleton | exact I].
  - destruct (is_empty_access ak n); [apply wf_ival_in_singleton | exact I].
  - destruct bf; apply mk_range_wf; lia.
  - destruct bf; apply mk_range_wf; lia.
  - apply mk_range_wf; lia.
Qed.

Lemma singleton0_modu1 : ii_modu1 (ival_in_singleton 0).
Proof. split; reflexivity. Qed.

Lemma offset_for_validity_modu1 : forall ak n val,
  ii_modu1 (offset_for_validity true ak n val).
Proof.
  intros ak n [| | lo hi | lo kh hi | w mn mx]; cbn [offset_for_validity].
  - destruct (is_anyptr ak); [apply singleton0_modu1 | exact I].
  - destruct (is_empty_access ak n); [apply singleton0_modu1 | exact I].
  - apply mk_range_modu1.
  - apply mk_range_modu1.
  - apply mk_range_modu1.
Qed.

Lemma offset_for_validity_bitfield : forall ak n val o,
  gamma_ival_in (offset_for_validity true ak n val) o -> o mod 8 = 0 ->
  gamma_ival_in (offset_for_validity false ak n val) o.
Proof.
  intros ak n [| | lo hi | lo kh hi | w mn mx] o G H8; cbn [offset_for_validity] in *;
    try exact G.
  - rewrite mk_range_iff in G by lia. rewrite mk_range_iff by lia. tauto.
  - rewrite mk_range_iff in G by lia. rewrite mk_range_iff by lia. tauto.
Qed.

(** [Base.valid_offset ?bitfield access base].  For the [NULL] base and a
    pointer access, [0] is added by hull; with [bitfield = false] that hull
    is then restricted to multiples of 8 (Frama-C joins [0] with the
    rounded interval instead; ours is a superset, sound w.r.t.
    [possibly_valid]). *)
Definition valid_offset (env : model_env) (bitfield : bool) (ak : access_kind) (n : Z)
  (b : base_id) : ival_in :=
  let bi := env b in
  if is_write ak && bi_read_only bi then IBot
  else if is_anyptr ak && bi_is_null bi then
    let h := ii_hull (ival_in_singleton 0) (offset_for_validity true ak n (bi_validity bi)) in
    if bitfield then h else ii_narrow h ii_mult8
  else offset_for_validity bitfield ak n (bi_validity bi).

Definition possibly_valid (env : model_env) (ak : access_kind) (n : Z) (b : base_id) (o : Z)
  : Prop :=
  gamma_ival_in (valid_offset env true ak n b) o.

Theorem valid_offset_wf : forall env bf ak n b, wf_ival_in (valid_offset env bf ak n b).
Proof.
  intros env bf ak n b. unfold valid_offset.
  destruct (is_write ak && bi_read_only (env b)); [exact I |].
  pose proof (ii_hull_wf _ _ (wf_ival_in_singleton 0)
                (offset_for_validity_wf true ak n (bi_validity (env b)))) as Hh.
  destruct (is_anyptr ak && bi_is_null (env b)).
  - destruct bf; [exact Hh | apply ii_narrow_wf; [exact Hh | exact ii_mult8_wf]].
  - apply offset_for_validity_wf.
Qed.

Lemma valid_offset_modu1 : forall env ak n b, ii_modu1 (valid_offset env true ak n b).
Proof.
  intros env ak n b. unfold valid_offset.
  destruct (is_write ak && bi_read_only (env b)); [exact I |].
  destruct (is_anyptr ak && bi_is_null (env b)).
  - apply ii_hull_modu1; [apply singleton0_modu1 | apply offset_for_validity_modu1].
  - apply offset_for_validity_modu1.
Qed.

Theorem possibly_valid_bitfield : forall env bf ak n b o,
  possibly_valid env ak n b o -> (bf = false -> o mod 8 = 0) ->
  gamma_ival_in (valid_offset env bf ak n b) o.
Proof.
  intros env [|] ak n b o G H8; [exact G |]. specialize (H8 eq_refl).
  unfold possibly_valid, valid_offset in *.
  destruct (is_write ak && bi_read_only (env b)); [exact G |].
  destruct (is_anyptr ak && bi_is_null (env b)).
  - apply ii_narrow_sound; [| exact ii_mult8_wf | exact G | apply ii_mult8_gamma; exact H8].
    apply ii_hull_wf; [apply wf_ival_in_singleton | apply offset_for_validity_wf].
  - apply offset_for_validity_bitfield; assumption.
Qed.

(** Anchor to the frozen validity: every in-bounds read (and every
    in-bounds write on a writable base) of size [n > 0] is possibly valid. *)
Theorem valid_access_possibly_valid : forall env ak n b o,
  valid_access (bi_validity (env b)) o n ->
  (ak = AKRead \/ (ak = AKWrite /\ bi_read_only (env b) = false)) ->
  possibly_valid env ak n b o.
Proof.
  intros env ak n b o Hva Hak. unfold possibly_valid, valid_offset.
  assert (E1 : is_write ak && bi_read_only (env b) = false)
    by (destruct Hak as [-> | [-> Hr]]; [reflexivity | cbn [is_write andb]; exact Hr]).
  assert (E2 : is_anyptr ak && bi_is_null (env b) = false)
    by (destruct Hak as [-> | [-> _]]; reflexivity).
  rewrite E1, E2. destruct Hva as [Hn Hbd].
  assert (Hlast : forall mx, last_valid_offset ak n mx = mx - (n - 1)).
  { intros mx. destruct Hak as [-> | [-> _]]; cbn [last_valid_offset];
      destruct (Z.eqb_spec n 0); lia. }
  destruct (bi_validity (env b)) as [| | lo hi | lo kh mh | w mn mx];
    cbn [validity_bounds offset_for_validity] in *; try contradiction.
  - destruct (lo <=? hi); [| contradiction].
    rewrite mk_range_iff by lia. rewrite Hlast. cbn [bound_le bound_ge].
    rewrite Z.mod_1_r. lia.
  - destruct (lo <=? mh); [| contradiction].
    rewrite mk_range_iff by lia. rewrite Hlast. cbn [bound_le bound_ge].
    rewrite Z.mod_1_r. lia.
  - destruct (0 <=? mx); [| contradiction].
    rewrite mk_range_iff by lia. rewrite Hlast. cbn [bound_le bound_ge].
    rewrite Z.mod_1_r. lia.
Qed.

(** Surely valid accesses ([Base.offset_is_in_validity] /
    [Base.is_valid_offset]).  For [VUnknown lo kh _], [kh < lo] encodes
    Frama-C's [Unknown (_, None, _)]. *)
Definition in_validity_surely (ak : access_kind) (n : Z) (val : base_validity) (o : Z) : Prop :=
  match val with
  | VEmpty => is_empty_access ak n = true /\ o = 0
  | VInvalid => ak = AKAnyPointer /\ o = 0
  | VKnown lo hi => lo <= o <= last_valid_offset_under ak n hi
  | VUnknown lo kh _ => lo <= kh /\ lo <= o <= last_valid_offset_under ak n kh
  | VVariable _ mn _ => 0 <= o <= last_valid_offset_under ak n mn
  end.

Definition surely_valid (env : model_env) (ak : access_kind) (n : Z) (b : base_id) (o : Z)
  : Prop :=
  ~ (ak = AKWrite /\ bi_read_only (env b) = true) /\
  (in_validity_surely ak n (bi_validity (env b)) o \/
   (ak = AKAnyPointer /\ bi_kind (env b) = BKNull /\ o = 0)).

Lemma in_validity_surely_ofv : forall ak n val o,
  wf_validity val -> in_validity_surely ak n val o ->
  gamma_ival_in (offset_for_validity true ak n val) o.
Proof.
  intros ak n [| | lo hi | lo kh hi | w mn mx] o Hw H;
    cbn [offset_for_validity in_validity_surely wf_validity] in *.
  - destruct H as [Hak Ho]. subst ak o. apply gamma_ival_in_singleton. reflexivity.
  - destruct H as [He Ho]. rewrite He. apply gamma_ival_in_singleton. exact Ho.
  - pose proof (last_under_le ak n hi). rewrite mk_range_iff by lia.
    cbn [bound_le bound_ge]. rewrite Z.mod_1_r. lia.
  - pose proof (last_under_le ak n hi). pose proof (last_under_mono ak n kh hi ltac:(lia)).
    rewrite mk_range_iff by lia. cbn [bound_le bound_ge]. rewrite Z.mod_1_r. lia.
  - pose proof (last_under_le ak n mx). pose proof (last_under_mono ak n mn mx ltac:(lia)).
    rewrite mk_range_iff by lia. cbn [bound_le bound_ge]. rewrite Z.mod_1_r. lia.
Qed.

Theorem surely_valid_possibly : forall env ak n b o,
  wf_env env -> 0 <= b -> surely_valid env ak n b o -> possibly_valid env ak n b o.
Proof.
  intros env ak n b o Henv Hb [Hro Hin]. unfold possibly_valid, valid_offset.
  destruct (Henv b Hb) as [Hwv _].
  pose proof (in_validity_surely_ofv ak n (bi_validity (env b)) o Hwv) as Hofv.
  destruct (is_write ak && bi_read_only (env b)) eqn:E1.
  - exfalso. apply Hro. apply andb_true_iff in E1. destruct E1 as [Ew Er].
    destruct ak; cbn [is_write] in Ew; try discriminate. split; [reflexivity | exact Er].
  - destruct (is_anyptr ak && bi_is_null (env b)) eqn:E2.
    + apply ii_hull_sound. destruct Hin as [Hin | (_ & _ & Ho)].
      * right. exact (Hofv Hin).
      * left. apply gamma_ival_in_singleton. exact Ho.
    + destruct Hin as [Hin | (Hak & Hk & Ho)]; [exact (Hofv Hin) |].
      exfalso. subst ak. unfold bi_is_null in E2. rewrite Hk in E2. discriminate.
Qed.

(** ========================================================================= *)
(** Section 4: Locations ([Locations])                                        *)
(** ========================================================================= *)

(** [Locations.project_size]. *)
Definition proj_size (s : size_or_top) : Z :=
  match s with
  | SValue n => n
  | STop => 0
  end.

Theorem proj_size_top_zero : proj_size STop = 0.
Proof. reflexivity. Qed.

Definition loc_bottom : location := mk_loc ab_bottom STop.
Definition loc_top : location := mk_loc ab_top STop.
Definition loc_make (a : addr_bits) (s : size_or_top) : location := mk_loc a s.
Definition loc_addr_bytes (l : location) : addr_bytes := ab_to_bytes (loc_addr l).

Theorem loc_bottom_wf : wf_loc loc_bottom.
Proof. split; [exact ab_bottom_wf | exact I]. Qed.

Theorem loc_top_wf : wf_loc loc_top.
Proof. split; [exact ab_top_wf | exact I]. Qed.

Theorem loc_make_wf : forall a s,
  wf_addr a -> (match s with SValue n => 0 <= n | STop => True end) -> wf_loc (loc_make a s).
Proof. intros a s Ha Hs. split; assumption. Qed.

Theorem loc_bottom_empty : forall b o, ~ gamma_loc loc_bottom b o.
Proof. intros b o. exact (ab_bottom_empty b o). Qed.

Theorem loc_top_full : forall b o, 0 <= b -> gamma_loc loc_top b o.
Proof. intros b o H. exact H. Qed.

Theorem loc_addr_bytes_wf : forall l, wf_loc l -> wf_addr (loc_addr_bytes l).
Proof. intros l [Ha _]. apply ab_to_bytes_wf. exact Ha. Qed.

Theorem loc_addr_bytes_sound : forall l b o,
  wf_loc l -> gamma_loc l b o -> gamma_addr (loc_addr_bytes l) b (o / 8).
Proof. intros l b o [Ha _] G. apply ab_to_bytes_sound; assumption. Qed.

(** [Locations.is_valid]. *)
Definition ii_is_zero (iv : ival_in) : bool :=
  match iv with
  | IRange (Some a) (Some c) _ _ => (a =? 0) && (c =? 0)
  | _ => false
  end.

Lemma ii_is_zero_spec : forall iv o, ii_is_zero iv = true -> gamma_ival_in iv o -> o = 0.
Proof.
  intros [| [a |] [c |] r m] o H G; cbn [ii_is_zero] in H; try discriminate.
  apply andb_true_iff in H. destruct H as [Ha Hc].
  apply Z.eqb_eq in Ha. apply Z.eqb_eq in Hc. destruct G as (A & B & _).
  cbn [bound_le bound_ge] in A, B. lia.
Qed.

Definition bounds_ok (ak : access_kind) (n : Z) (iv : ival_in) (mn mx : Z) : bool :=
  match iv with
  | IRange (Some a) (Some c) _ _ => (mn <=? a) && (c <=? last_valid_offset_under ak n mx)
  | _ => false
  end.

Lemma bounds_ok_spec : forall ak n iv mn mx o,
  bounds_ok ak n iv mn mx = true -> gamma_ival_in iv o ->
  mn <= o <= last_valid_offset_under ak n mx.
Proof.
  intros ak n [| [a |] [c |] r m] mn mx o H G; cbn [bounds_ok] in H; try discriminate.
  apply andb_true_iff in H. destruct H as [Ha Hc].
  apply Z.leb_le in Ha. apply Z.leb_le in Hc. destruct G as (A & B & _).
  cbn [bound_le bound_ge] in A, B. lia.
Qed.

Definition offset_is_in_validity (ak : access_kind) (n : Z) (val : base_validity)
  (iv : ival_in) : bool :=
  match val with
  | VEmpty => is_empty_access ak n && ii_is_zero iv
  | VInvalid => is_anyptr ak && ii_is_zero iv
  | VKnown lo hi => bounds_ok ak n iv lo hi
  | VUnknown lo kh _ => (lo <=? kh) && bounds_ok ak n iv lo kh
  | VVariable _ mn _ => bounds_ok ak n iv 0 mn
  end.

Lemma offset_is_in_validity_spec : forall ak n val iv o,
  offset_is_in_validity ak n val iv = true -> gamma_ival_in iv o ->
  in_validity_surely ak n val o.
Proof.
  intros ak n [| | lo hi | lo kh hi | w mn mx] iv o H G;
    cbn [offset_is_in_validity in_validity_surely] in *.
  - apply andb_true_iff in H. destruct H as [Ha Hz].
    destruct ak; cbn [is_anyptr] in Ha; try discriminate.
    split; [reflexivity | exact (ii_is_zero_spec iv o Hz G)].
  - apply andb_true_iff in H. destruct H as [He Hz].
    split; [exact He | exact (ii_is_zero_spec iv o Hz G)].
  - exact (bounds_ok_spec ak n iv lo hi o H G).
  - apply andb_true_iff in H. destruct H as [Hk Hb]. apply Z.leb_le in Hk.
    split; [exact Hk | exact (bounds_ok_spec ak n iv lo kh o Hb G)].
  - exact (bounds_ok_spec ak n iv 0 mn o H G).
Qed.

(** [Base.is_valid_offset]. *)
Definition is_valid_offset (env : model_env) (ak : access_kind) (n : Z) (b : base_id)
  (iv : ival_in) : bool :=
  ival_in_is_bottom iv ||
  (negb (is_write ak && bi_read_only (env b)) &&
   (offset_is_in_validity ak n (bi_validity (env b)) iv ||
    (is_anyptr ak && bi_is_null (env b) && ii_is_zero iv))).

Lemma is_valid_offset_spec : forall env ak n b iv o,
  is_valid_offset env ak n b iv = true -> gamma_ival_in iv o -> surely_valid env ak n b o.
Proof.
  intros env ak n b iv o H G. unfold is_valid_offset in H.
  apply orb_true_iff in H. destruct H as [H | H].
  - destruct iv; [exact (False_ind _ G) | discriminate].
  - apply andb_true_iff in H. destruct H as [Hro H]. split.
    + intros [Hak Hr]. subst ak. rewrite Hr in Hro. discriminate.
    + apply orb_true_iff in H. destruct H as [H | H].
      * left. exact (offset_is_in_validity_spec ak n _ iv o H G).
      * right. apply andb_true_iff in H. destruct H as [H Hz].
        apply andb_true_iff in H. destruct H as [Ha Hn].
        destruct ak; cbn [is_anyptr] in Ha; try discriminate.
        split; [reflexivity | split; [| exact (ii_is_zero_spec iv o Hz G)]].
        unfold bi_is_null in Hn. destruct (bi_kind (env b)); try discriminate. reflexivity.
Qed.

Definition loc_is_valid (env : model_env) (ak : access_kind) (l : location) : bool :=
  match loc_size l with
  | STop => false
  | SValue n =>
      match loc_addr l with
      | ABTop _ _ => false
      | ABMap m => forallb (fun kv => is_valid_offset env ak n (fst kv) (snd kv)) m
      end
  end.

Theorem loc_is_valid_sound : forall env ak l n b o,
  wf_loc l -> loc_is_valid env ak l = true -> loc_size l = SValue n ->
  gamma_loc l b o -> surely_valid env ak n b o.
Proof.
  intros env ak [a sz] n b o [Ha _] H Hs G. cbn [loc_size loc_addr] in *. subst sz.
  unfold gamma_loc in G. cbn [loc_addr] in G. unfold loc_is_valid in H.
  cbn [loc_size loc_addr] in H.
  destruct a as [bs org | m]; [discriminate |].
  destruct (gamma_abmap_in m b o Ha G) as (iv & _ & Hi & Gi & _).
  rewrite forallb_forall in H. exact (is_valid_offset_spec env ak n b iv o (H _ Hi) Gi).
Qed.

(** [Locations.valid_part ~bitfield]. *)
Definition vp_ival (env : model_env) (ak : access_kind) (bitfield : bool) (n : Z)
  (b : base_id) (iv : ival_in) : ival_in :=
  ii_narrow iv (valid_offset env bitfield ak n b).

Definition loc_valid_part (env : model_env) (ak : access_kind) (bitfield : bool)
  (l : location) : location :=
  let n := proj_size (loc_size l) in
  let a :=
    match loc_addr l with
    | ABTop CvalTypes.BSTop _ => loc_addr l
    | ABTop (CvalTypes.BSFin s) _ =>
        ABMap (afm (fun b (_ : unit) => vp_ival env ak bitfield n b ii_top) (tag s))
    | ABMap m => ABMap (afm (fun b iv => vp_ival env ak bitfield n b iv) m)
    end in
  mk_loc a (loc_size l).

Lemma vp_ival_wf : forall env ak bf n b iv, wf_ival_in iv -> wf_ival_in (vp_ival env ak bf n b iv).
Proof. intros. apply ii_narrow_wf; [assumption | apply valid_offset_wf]. Qed.

Theorem loc_valid_part_wf : forall env ak bf l, wf_loc l -> wf_loc (loc_valid_part env ak bf l).
Proof.
  intros env ak bf [a sz] [Ha Hs]. unfold loc_valid_part. cbn [loc_addr loc_size] in *.
  split; [| exact Hs]. cbn [loc_addr].
  destruct a as [[| s] org | m]; [exact Ha | |].
  - apply afm_wf; [apply tag_sorted_wf; exact Ha |].
    intros k v E. split; [exact (tag_ok s k v Ha E) | apply vp_ival_wf; exact ii_top_wf].
  - apply afm_wf; [exact (proj1 Ha) |].
    intros k v E. destruct (wf_abmap_find m k v Ha E) as (Hk & Hw & _).
    split; [exact Hk | apply vp_ival_wf; exact Hw].
Qed.

Theorem loc_valid_part_reduce : forall env ak bf l b o,
  wf_loc l -> gamma_loc (loc_valid_part env ak bf l) b o -> gamma_loc l b o.
Proof.
  intros env ak bf [a sz] b o [Ha _] G. unfold loc_valid_part, gamma_loc in *.
  cbn [loc_addr loc_size] in *.
  destruct a as [[| s] org | m]; [exact G | |].
  - apply afm_gamma in G; [| apply tag_sorted_wf; exact Ha].
    destruct G as [v [E _]]. simpl. apply (tag_mem s b Ha). exists v. exact E.
  - apply afm_gamma in G; [| exact (proj1 Ha)].
    destruct G as [iv [E G]]. exists iv. split; [exact E |].
    destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
    exact (ii_narrow_reduce_l iv _ o Hw (valid_offset_wf _ _ _ _ _) G).
Qed.

Theorem loc_valid_part_sound : forall env ak bf l b o,
  wf_loc l -> gamma_loc l b o ->
  possibly_valid env ak (proj_size (loc_size l)) b o ->
  (bf = false -> o mod 8 = 0) ->
  gamma_loc (loc_valid_part env ak bf l) b o.
Proof.
  intros env ak bf [a sz] b o [Ha _] G Hp H8. unfold loc_valid_part, gamma_loc in *.
  cbn [loc_addr loc_size] in *.
  pose proof (possibly_valid_bitfield env bf ak (proj_size sz) b o Hp H8) as Gv.
  destruct a as [[| s] org | m]; [exact G | |].
  - apply afm_gamma; [apply tag_sorted_wf; exact Ha |].
    apply (tag_mem s b Ha) in G. destruct G as [v E]. exists v. split; [exact E |].
    apply ii_narrow_sound; [exact ii_top_wf | apply valid_offset_wf | apply ii_top_gamma | exact Gv].
  - apply afm_gamma; [exact (proj1 Ha) |].
    destruct G as [iv [E G]]. exists iv. split; [exact E |].
    destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
    apply ii_narrow_sound; [exact Hw | apply valid_offset_wf | exact G | exact Gv].
Qed.

(** [Locations.cardinal_zero_or_one]. *)
Definition loc_cardinal_zero_or_one (env : model_env) (l : location) : bool :=
  match loc_size l with
  | STop => false
  | SValue _ => ab_cardinal_zero_or_one env (loc_addr l)
  end.

Theorem loc_cardinal_zero_or_one_sound : forall env l b1 o1 b2 o2,
  loc_cardinal_zero_or_one env l = true ->
  gamma_loc l b1 o1 -> gamma_loc l b2 o2 ->
  b1 = b2 /\ o1 = o2 /\ bi_is_weak (env b1) = false.
Proof.
  intros env [a [n |]] b1 o1 b2 o2 H G1 G2; cbn in H; [| discriminate].
  exact (ab_cardinal_zero_or_one_sound env a b1 o1 b2 o2 H G1 G2).
Qed.

(** [Locations.valid_cardinal_zero_or_one ~for_writing]. *)
Definition loc_valid_cardinal_zero_or_one (env : model_env) (for_writing : bool)
  (l : location) : bool :=
  match loc_addr l with
  | ABMap [] => true
  | ABTop _ _ => false
  | ABMap m =>
      match loc_size l with
      | STop => false
      | SValue n =>
          let ak := if for_writing then AKWrite else AKRead in
          forallb (fun kv =>
                     negb (bi_is_weak (env (fst kv))) &&
                     (ival_in_is_bottom (vp_ival env ak true n (fst kv) (snd kv)) ||
                      ii_card01 (vp_ival env ak true n (fst kv) (snd kv)))) m &&
          Nat.leb (length (filter (fun kv =>
                     negb (ival_in_is_bottom (vp_ival env ak true n (fst kv) (snd kv)))) m)) 1
      end
  end.

Lemma in_len_le1 : forall A (x y : A) l,
  In x l -> In y l -> (length l <= 1)%nat -> x = y.
Proof.
  intros A x y [| a [| c r]] Hx Hy Hl; simpl in *.
  - contradiction.
  - destruct Hx as [Hx | []]; destruct Hy as [Hy | []]; subst; reflexivity.
  - lia.
Qed.

Theorem loc_valid_cardinal_zero_or_one_sound : forall env for_writing l n b1 o1 b2 o2,
  wf_loc l -> loc_valid_cardinal_zero_or_one env for_writing l = true ->
  loc_size l = SValue n ->
  gamma_loc l b1 o1 -> possibly_valid env (if for_writing then AKWrite else AKRead) n b1 o1 ->
  gamma_loc l b2 o2 -> possibly_valid env (if for_writing then AKWrite else AKRead) n b2 o2 ->
  b1 = b2 /\ o1 = o2 /\ bi_is_weak (env b1) = false.
Proof.
  intros env fw [a sz] n b1 o1 b2 o2 [Ha _] H Hs G1 P1 G2 P2.
  unfold loc_valid_cardinal_zero_or_one, gamma_loc in *. cbn [loc_addr loc_size] in *.
  subst sz. set (ak := if fw then AKWrite else AKRead) in *.
  destruct a as [bs org | [| kv r]]; [discriminate | destruct G1 as [x [E _]]; discriminate |].
  set (m := kv :: r) in *.
  apply andb_true_iff in H. destruct H as [Hall Hlen]. apply Nat.leb_le in Hlen.
  destruct (gamma_abmap_in m b1 o1 Ha G1) as (iv1 & _ & I1 & Gi1 & _ & W1 & _).
  destruct (gamma_abmap_in m b2 o2 Ha G2) as (iv2 & _ & I2 & Gi2 & _ & W2 & _).
  assert (V1 : gamma_ival_in (vp_ival env ak true n b1 iv1) o1)
    by (apply ii_narrow_sound; [exact W1 | apply valid_offset_wf | exact Gi1 | exact P1]).
  assert (V2 : gamma_ival_in (vp_ival env ak true n b2 iv2) o2)
    by (apply ii_narrow_sound; [exact W2 | apply valid_offset_wf | exact Gi2 | exact P2]).
  assert (F1 : In (b1, iv1) (filter (fun kv =>
            negb (ival_in_is_bottom (vp_ival env ak true n (fst kv) (snd kv)))) m)).
  { apply filter_In. split; [exact I1 |]. simpl.
    destruct (vp_ival env ak true n b1 iv1); [exact (False_ind _ V1) | reflexivity]. }
  assert (F2 : In (b2, iv2) (filter (fun kv =>
            negb (ival_in_is_bottom (vp_ival env ak true n (fst kv) (snd kv)))) m)).
  { apply filter_In. split; [exact I2 |]. simpl.
    destruct (vp_ival env ak true n b2 iv2); [exact (False_ind _ V2) | reflexivity]. }
  pose proof (in_len_le1 _ _ _ _ F1 F2 Hlen) as Eq. inversion Eq; subst b2 iv2.
  rewrite forallb_forall in Hall. specialize (Hall _ I1). simpl in Hall.
  apply andb_true_iff in Hall. destruct Hall as [Hw Hc]. apply negb_true_iff in Hw.
  split; [reflexivity | split; [| exact Hw]].
  apply orb_true_iff in Hc. destruct Hc as [Hc | Hc].
  - destruct (vp_ival env ak true n b1 iv1); [exact (False_ind _ V1) | discriminate].
  - exact (ii_card01_spec _ o1 o2 Hc V1 V2).
Qed.

(** [Locations.filter_base]. *)
Definition loc_filter_base (f : base_id -> bool) (l : location) : location :=
  mk_loc (ab_filter_base f (loc_addr l)) (loc_size l).

Theorem loc_filter_base_wf : forall f l, wf_loc l -> wf_loc (loc_filter_base f l).
Proof.
  intros f l [Ha Hs]. split; [apply ab_filter_base_wf; exact Ha | exact Hs].
Qed.

Theorem loc_filter_base_sound : forall f l b o,
  wf_loc l -> f b = true -> gamma_loc l b o -> gamma_loc (loc_filter_base f l) b o.
Proof. intros f l b o [Ha _] Hf G. apply ab_filter_base_sound; assumption. Qed.

Theorem loc_filter_base_reduce : forall f l b o,
  wf_loc l -> gamma_loc (loc_filter_base f l) b o -> gamma_loc l b o.
Proof. intros f l b o [Ha _] G. exact (ab_filter_base_reduce f _ b o Ha G). Qed.

(** [Locations.overlaps ~partial].  Frama-C uses [size = max n1 n2] and
    requires [|o1 - o2| >= 1] when [partial]; we only require [o1 <> o2]
    when both sizes are equal (see the report: a prefix overlap
    [o1 = o2, n1 <> n2] is missed by Frama-C).  The offset test is a
    sound bounds-only check. *)
Definition gap_ok (lo hi : option Z) (size : Z) : bool :=
  match lo, hi with
  | Some a, Some d => a - d <=? size - 1
  | _, _ => true
  end.

Definition same_single (l1 h1 l2 h2 : option Z) : bool :=
  match l1, h1, l2, h2 with
  | Some a, Some b, Some c, Some d => (a =? b) && (c =? d) && (a =? c)
  | _, _, _, _ => false
  end.

Definition diff_may_be_small (iv1 iv2 : ival_in) (size : Z) (strict : bool) : bool :=
  match iv1, iv2 with
  | IRange l1 h1 _ _, IRange l2 h2 _ _ =>
      (1 <=? size) && gap_ok l1 h2 size && gap_ok l2 h1 size &&
      (negb strict || negb (same_single l1 h1 l2 h2))
  | _, _ => false
  end.

Lemma gap_ok_sound : forall lo hi size x y,
  bound_le lo x -> bound_ge hi y -> x - y <= size - 1 -> gap_ok lo hi size = true.
Proof.
  intros [a |] [d |] size x y H1 H2 H; cbn [gap_ok bound_le bound_ge] in *; try reflexivity.
  apply Z.leb_le. lia.
Qed.

Lemma same_single_sound : forall l1 h1 l2 h2 x y,
  same_single l1 h1 l2 h2 = true ->
  bound_le l1 x -> bound_ge h1 x -> bound_le l2 y -> bound_ge h2 y -> x = y.
Proof.
  intros [a |] [b |] [c |] [d |] x y H A B C D; cbn [same_single] in H; try discriminate.
  cbn [bound_le bound_ge] in *.
  apply andb_true_iff in H. destruct H as [H Hac]. apply andb_true_iff in H.
  destruct H as [Hab Hcd]. apply Z.eqb_eq in Hab, Hcd, Hac. lia.
Qed.

Lemma diff_may_be_small_sound : forall iv1 iv2 size strict o1 o2,
  gamma_ival_in iv1 o1 -> gamma_ival_in iv2 o2 -> 1 <= size ->
  o1 - o2 <= size - 1 -> o2 - o1 <= size - 1 -> (strict = true -> o1 <> o2) ->
  diff_may_be_small iv1 iv2 size strict = true.
Proof.
  intros [| l1 h1 r1 m1] [| l2 h2 r2 m2] size strict o1 o2 G1 G2 Hs D1 D2 Hst;
    try exact (False_ind _ G1); try exact (False_ind _ G2).
  destruct G1 as (A1 & B1 & _). destruct G2 as (A2 & B2 & _). cbn [diff_may_be_small].
  rewrite !andb_true_iff. split; [split; [split |] |].
  - apply Z.leb_le. exact Hs.
  - exact (gap_ok_sound l1 h2 size o1 o2 A1 B2 D1).
  - exact (gap_ok_sound l2 h1 size o2 o1 A2 B1 D2).
  - destruct strict; [| reflexivity]. cbn [negb orb].
    destruct (same_single l1 h1 l2 h2) eqn:E; [| reflexivity].
    exfalso. apply (Hst eq_refl). exact (same_single_sound l1 h1 l2 h2 o1 o2 E A1 B1 A2 B2).
Qed.

Definition loc_overlaps (partial : bool) (l1 l2 : location) : bool :=
  match loc_size l1, loc_size l2 with
  | SValue n1, SValue n2 =>
      let size := Z.max n1 n2 in
      let strict := partial && Z.eqb n1 n2 in
      match loc_addr l1, loc_addr l2 with
      | ABMap m1, ABMap m2 =>
          existsb (fun kv => match am_find (fst kv) m2 with
                             | Some iv2 => diff_may_be_small (snd kv) iv2 size strict
                             | None => false
                             end) m1
      | a1, a2 => ab_intersects a1 a2
      end
  | _, _ => true
  end.

Theorem loc_overlaps_sound : forall partial l1 l2 b o1 o2,
  wf_loc l1 -> wf_loc l2 -> gamma_loc l1 b o1 -> gamma_loc l2 b o2 ->
  (forall n1 n2, loc_size l1 = SValue n1 -> loc_size l2 = SValue n2 ->
     (exists k, o1 <= k < o1 + n1 /\ o2 <= k < o2 + n2) /\
     (partial = true -> o1 <> o2 \/ n1 <> n2)) ->
  loc_overlaps partial l1 l2 = true.
Proof.
  intros partial [a1 sz1] [a2 sz2] b o1 o2 [H1 _] [H2 _] G1 G2 H.
  unfold loc_overlaps, gamma_loc in *. cbn [loc_addr loc_size] in *.
  destruct sz1 as [n1 |]; destruct sz2 as [n2 |]; try reflexivity.
  destruct (H n1 n2 eq_refl eq_refl) as [[k [K1 K2]] P].
  destruct a1 as [s1 org1 | m1]; destruct a2 as [s2 org2 | m2];
    try exact (ab_intersects_sound _ _ b o1 o2 H1 H2 G1 G2).
  destruct (gamma_abmap_in m1 b o1 H1 G1) as (iv1 & _ & I1 & Gi1 & _).
  destruct G2 as [iv2 [E2 Gi2]].
  apply existsb_exists. exists (b, iv1). split; [exact I1 |]. cbn [fst snd]. rewrite E2.
  apply diff_may_be_small_sound with (o1 := o1) (o2 := o2); try assumption; try lia.
  intros Hst. apply andb_true_iff in Hst. destruct Hst as [Hp Hn]. apply Z.eqb_eq in Hn.
  destruct (P Hp) as [Hne | Hne]; [exact Hne | contradiction].
Qed.

(** Enumerations of the bits covered by a location. *)

(** Bits covered by accesses of size [sz] at offsets [iv]
    ([Int_Intervals.from_ival_size]). *)
Definition bits_of (sz : size_or_top) (iv : ival_in) : int_intervals :=
  match sz with
  | STop => if ival_in_is_bottom iv then IItvBot else IItvTop
  | SValue n => itv_from_ival_size iv n
  end.

Lemma bits_of_wf : forall sz iv, wf_ival_in iv -> wf_itvs (bits_of sz iv).
Proof.
  intros [n |] iv Hw; cbn [bits_of].
  - apply itv_from_ival_size_wf. exact Hw.
  - destruct (ival_in_is_bottom iv); exact I.
Qed.

Lemma bits_of_sound : forall sz iv o k,
  wf_ival_in iv -> gamma_ival_in iv o ->
  (match sz with SValue n => 0 <= k < n | STop => True end) ->
  gamma_itvs (bits_of sz iv) (o + k).
Proof.
  intros [n |] iv o k Hw G Hk; cbn [bits_of].
  - apply (itv_from_ival_size_sound iv n o (o + k) Hw G). lia.
  - destruct iv; [exact (False_ind _ G) | exact I].
Qed.

(** [Locations.enumerate_bits] (over-approximation). *)
Definition loc_enumerate_bits (l : location) : zone :=
  match loc_addr l with
  | ABTop CvalTypes.BSTop _ => z_top
  | ABTop (CvalTypes.BSFin s) _ =>
      ZMap (zfm (fun _ (_ : unit) => bits_of (loc_size l) ii_top) (tag s))
  | ABMap m => ZMap (zfm (fun _ iv => bits_of (loc_size l) iv) m)
  end.

Theorem loc_enumerate_bits_wf : forall l, wf_loc l -> wf_zone (loc_enumerate_bits l).
Proof.
  intros [a sz] [Ha _]. unfold loc_enumerate_bits. cbn [loc_addr loc_size] in *.
  destruct a as [[| s] org | m]; [exact z_top_wf | |].
  - apply zfm_wf; [apply tag_sorted_wf; exact Ha |].
    intros k v E. split; [exact (tag_ok s k v Ha E) | apply bits_of_wf; exact ii_top_wf].
  - apply zfm_wf; [exact (proj1 Ha) |].
    intros k v E. destruct (wf_abmap_find m k v Ha E) as (Hk & Hw & _).
    split; [exact Hk | apply bits_of_wf; exact Hw].
Qed.

Theorem loc_enumerate_bits_sound : forall l b o k,
  wf_loc l -> gamma_loc l b o ->
  (match loc_size l with SValue n => 0 <= k < n | STop => True end) ->
  gamma_zone (loc_enumerate_bits l) b (o + k).
Proof.
  intros [a sz] b o k [Ha _] G Hk. unfold loc_enumerate_bits, gamma_loc in *.
  cbn [loc_addr loc_size] in *.
  destruct a as [[| s] org | m]; [exact G | |].
  - apply zfm_gamma; [apply tag_sorted_wf; exact Ha |].
    apply (tag_mem s b Ha) in G. destruct G as [v E]. exists v. split; [exact E |].
    exact (bits_of_sound sz ii_top o k ii_top_wf (ii_top_gamma o) Hk).
  - apply zfm_gamma; [exact (proj1 Ha) |].
    destruct G as [iv [E G]]. exists iv. split; [exact E |].
    destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
    exact (bits_of_sound sz iv o k Hw G Hk).
Qed.

(** [Locations.enumerate_bits_under] (under-approximation; weak bases,
    Top addresses and Top sizes give nothing). *)
Definition loc_enumerate_bits_under (env : model_env) (l : location) : zone :=
  match loc_size l, loc_addr l with
  | SValue n, ABMap m =>
      ZMap (zfm (fun b iv => if bi_is_weak (env b) then IItvBot
                             else itv_from_ival_size_under iv n) m)
  | _, _ => z_bottom
  end.

Theorem loc_enumerate_bits_under_wf : forall env l,
  wf_loc l -> wf_zone (loc_enumerate_bits_under env l).
Proof.
  intros env [a [n |]] [Ha _]; unfold loc_enumerate_bits_under; cbn [loc_addr loc_size] in *;
    [| exact z_bottom_wf].
  destruct a as [bs org | m]; [exact z_bottom_wf |].
  apply zfm_wf; [exact (proj1 Ha) |].
  intros k v E. destruct (wf_abmap_find m k v Ha E) as (Hk & Hw & _).
  split; [exact Hk |]. destruct (bi_is_weak (env k)); [exact I |].
  apply itv_from_ival_size_under_wf. exact Hw.
Qed.

Theorem loc_enumerate_bits_under_sound : forall env l b p,
  wf_loc l -> gamma_zone (loc_enumerate_bits_under env l) b p ->
  exists n, loc_size l = SValue n /\ bi_is_weak (env b) = false /\
            exists o, gamma_loc l b o /\ o <= p < o + n.
Proof.
  intros env [a [n |]] b p [Ha _] G; unfold loc_enumerate_bits_under, gamma_loc in *;
    cbn [loc_addr loc_size] in *; [| exact (False_ind _ (z_bottom_empty b p G))].
  destruct a as [bs org | m]; [exact (False_ind _ (z_bottom_empty b p G)) |].
  apply zfm_gamma in G; [| exact (proj1 Ha)]. destruct G as [iv [E G]].
  exists n. split; [reflexivity |].
  destruct (bi_is_weak (env b)) eqn:Ew; [exact (False_ind _ G) |].
  split; [reflexivity |].
  destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
  destruct (itv_from_ival_size_under_sound iv n p Hw G) as [o [Go Hp]].
  exists o. split; [exists iv; split; assumption | exact Hp].
Qed.

(** [Locations.enumerate_valid_bits] (over-approximation, restricted to
    possibly valid accesses). *)
Definition loc_enumerate_valid_bits (env : model_env) (ak : access_kind) (l : location)
  : zone :=
  let n := proj_size (loc_size l) in
  match loc_addr l with
  | ABTop CvalTypes.BSTop _ => z_top
  | ABTop (CvalTypes.BSFin s) _ =>
      ZMap (zfm (fun b (_ : unit) => bits_of (loc_size l) (vp_ival env ak true n b ii_top)) (tag s))
  | ABMap m => ZMap (zfm (fun b iv => bits_of (loc_size l) (vp_ival env ak true n b iv)) m)
  end.

Theorem loc_enumerate_valid_bits_wf : forall env ak l,
  wf_loc l -> wf_zone (loc_enumerate_valid_bits env ak l).
Proof.
  intros env ak [a sz] [Ha _]. unfold loc_enumerate_valid_bits. cbn [loc_addr loc_size] in *.
  destruct a as [[| s] org | m]; [exact z_top_wf | |].
  - apply zfm_wf; [apply tag_sorted_wf; exact Ha |].
    intros k v E. split; [exact (tag_ok s k v Ha E) |].
    apply bits_of_wf. apply vp_ival_wf. exact ii_top_wf.
  - apply zfm_wf; [exact (proj1 Ha) |].
    intros k v E. destruct (wf_abmap_find m k v Ha E) as (Hk & Hw & _).
    split; [exact Hk | apply bits_of_wf; apply vp_ival_wf; exact Hw].
Qed.

Theorem loc_enumerate_valid_bits_sound : forall env ak l b o k,
  wf_loc l -> gamma_loc l b o ->
  possibly_valid env ak (proj_size (loc_size l)) b o ->
  (match loc_size l with SValue n => 0 <= k < n | STop => True end) ->
  gamma_zone (loc_enumerate_valid_bits env ak l) b (o + k).
Proof.
  intros env ak [a sz] b o k [Ha _] G Hp Hk. unfold loc_enumerate_valid_bits, gamma_loc in *.
  cbn [loc_addr loc_size] in *.
  destruct a as [[| s] org | m]; [exact G | |].
  - apply zfm_gamma; [apply tag_sorted_wf; exact Ha |].
    apply (tag_mem s b Ha) in G. destruct G as [v E]. exists v. split; [exact E |].
    apply bits_of_sound; [apply vp_ival_wf; exact ii_top_wf | | exact Hk].
    apply ii_narrow_sound; [exact ii_top_wf | apply valid_offset_wf | apply ii_top_gamma | exact Hp].
  - apply zfm_gamma; [exact (proj1 Ha) |].
    destruct G as [iv [E G]]. exists iv. split; [exact E |].
    destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
    apply bits_of_sound; [apply vp_ival_wf; exact Hw | | exact Hk].
    apply ii_narrow_sound; [exact Hw | apply valid_offset_wf | exact G | exact Hp].
Qed.

(** [Locations.enumerate_valid_bits_under] (under-approximation). *)
Definition loc_enumerate_valid_bits_under (env : model_env) (ak : access_kind)
  (l : location) : zone :=
  match loc_size l, loc_addr l with
  | SValue n, ABMap m =>
      ZMap (zfm (fun b iv => if bi_is_weak (env b) then IItvBot
                             else itv_from_ival_size_under (vp_ival env ak true n b iv) n) m)
  | _, _ => z_bottom
  end.

Theorem loc_enumerate_valid_bits_under_wf : forall env ak l,
  wf_loc l -> wf_zone (loc_enumerate_valid_bits_under env ak l).
Proof.
  intros env ak [a [n |]] [Ha _]; unfold loc_enumerate_valid_bits_under;
    cbn [loc_addr loc_size] in *; [| exact z_bottom_wf].
  destruct a as [bs org | m]; [exact z_bottom_wf |].
  apply zfm_wf; [exact (proj1 Ha) |].
  intros k v E. destruct (wf_abmap_find m k v Ha E) as (Hk & Hw & _).
  split; [exact Hk |]. destruct (bi_is_weak (env k)); [exact I |].
  apply itv_from_ival_size_under_wf. apply vp_ival_wf. exact Hw.
Qed.

Theorem loc_enumerate_valid_bits_under_sound : forall env ak l b p,
  wf_loc l -> gamma_zone (loc_enumerate_valid_bits_under env ak l) b p ->
  exists n, loc_size l = SValue n /\ bi_is_weak (env b) = false /\
            exists o, gamma_loc l b o /\ possibly_valid env ak n b o /\ o <= p < o + n.
Proof.
  intros env ak [a [n |]] b p [Ha _] G; unfold loc_enumerate_valid_bits_under, gamma_loc in *;
    cbn [loc_addr loc_size] in *; [| exact (False_ind _ (z_bottom_empty b p G))].
  destruct a as [bs org | m]; [exact (False_ind _ (z_bottom_empty b p G)) |].
  apply zfm_gamma in G; [| exact (proj1 Ha)]. destruct G as [iv [E G]].
  exists n. split; [reflexivity |].
  destruct (bi_is_weak (env b)) eqn:Ew; [exact (False_ind _ G) |].
  split; [reflexivity |].
  destruct (wf_abmap_find m b iv Ha E) as (_ & Hw & _).
  pose proof (vp_ival_wf env ak true n b iv Hw) as Wv.
  destruct (itv_from_ival_size_under_sound _ n p Wv G) as [o [Go Hp]].
  exists o. split; [exists iv; split; [exact E | exact (ii_narrow_reduce_l iv _ o Hw
                                                          (valid_offset_wf _ _ _ _ _) Go)] |].
  split; [| exact Hp].
  exact (ii_narrow_reduce_r1 iv _ o Hw (valid_offset_wf _ _ _ _ _) (valid_offset_modu1 _ _ _ _) Go).
Qed.
