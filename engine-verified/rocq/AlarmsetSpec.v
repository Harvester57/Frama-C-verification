(** * AlarmsetSpec: verified mirror of Frama-C 34.0~beta [Alarmset].

    Mirror of [frama-c-eva/core/alarmset.ml]: statuses ([Status.join],
    [Status.inter]), alarm sets ([none], [all], [is_empty], [singleton],
    [set], [find], [union], [inter], [combine]) over the canonical sorted
    association maps of [ModelTypes], with well-formedness preservation, an
    [as_find] characterization of every operation, the lattice laws and
    soundness against [EngineTypes.as_holds].

    Deviations from the OCaml code (all documented at the definitions):
    - every operation returns a canonical set ([wf_alarmset]); Frama-C's
      [merge ~combine:true] keeps one-sided bindings without normalizing
      them against the default of the result;
    - [as_combine] is total: where Frama-C calls [Self.fatal] (the two
      maps bind one alarm to [True] and [False]) it returns [STUnknown]
      for that alarm, which is sound for every interpretation;
    - [as_is_included] has no OCaml counterpart ([Alarmset] exposes no
      inclusion test); it is the pointwise order with [STUnknown] on top. *)

From Stdlib Require Import ZArith List Bool Lia.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Statuses                                                       *)
(** ========================================================================= *)

Definition status_eqb (s t : alarm_status) : bool :=
  match s, t with
  | STTrue, STTrue => true
  | STFalse, STFalse => true
  | STUnknown, STUnknown => true
  | _, _ => false
  end.

Lemma status_eqb_spec : forall s t, status_eqb s t = true <-> s = t.
Proof. intros [] []; simpl; split; intro H; try reflexivity; discriminate H. Qed.

(** [Status.join]. *)
Definition as_status_join (s t : alarm_status) : alarm_status :=
  match s, t with
  | STTrue, STTrue => STTrue
  | STFalse, STFalse => STFalse
  | _, _ => STUnknown
  end.

(** [Status.inter]; [None] is [`Inconsistent]. *)
Definition as_status_narrow (s t : alarm_status) : option alarm_status :=
  match s, t with
  | STUnknown, y => Some y
  | x, STUnknown => Some x
  | STTrue, STTrue => Some STTrue
  | STFalse, STFalse => Some STFalse
  | _, _ => None
  end.

(** Total variant: an inconsistent pair is mapped to [STUnknown]. *)
Definition as_status_narrow_total (s t : alarm_status) : alarm_status :=
  match as_status_narrow s t with
  | Some r => r
  | None => STUnknown
  end.

Definition status_consistent (s t : alarm_status) : bool :=
  match as_status_narrow s t with
  | Some _ => true
  | None => false
  end.

(** Status order: [STUnknown] is the top; [STTrue] and [STFalse] are
    incomparable. *)
Definition as_status_is_included (s t : alarm_status) : bool :=
  match t with
  | STUnknown => true
  | _ => status_eqb s t
  end.

Theorem as_status_join_comm : forall s t, as_status_join s t = as_status_join t s.
Proof. intros [] []; reflexivity. Qed.

Theorem as_status_join_assoc : forall s t u,
  as_status_join s (as_status_join t u) = as_status_join (as_status_join s t) u.
Proof. intros [] [] []; reflexivity. Qed.

Theorem as_status_join_idem : forall s, as_status_join s s = s.
Proof. intros []; reflexivity. Qed.

Theorem as_status_is_included_refl : forall s, as_status_is_included s s = true.
Proof. intros []; reflexivity. Qed.

Theorem as_status_is_included_trans : forall s t u,
  as_status_is_included s t = true -> as_status_is_included t u = true ->
  as_status_is_included s u = true.
Proof. intros [] [] []; simpl; intros H1 H2; try reflexivity; discriminate. Qed.

Theorem as_status_is_included_antisym : forall s t,
  as_status_is_included s t = true -> as_status_is_included t s = true -> s = t.
Proof. intros [] []; simpl; intros H1 H2; try reflexivity; discriminate. Qed.

Theorem as_status_join_upper_l : forall s t,
  as_status_is_included s (as_status_join s t) = true.
Proof. intros [] []; reflexivity. Qed.

Theorem as_status_join_upper_r : forall s t,
  as_status_is_included t (as_status_join s t) = true.
Proof. intros [] []; reflexivity. Qed.

Theorem as_status_join_least : forall s t u,
  as_status_is_included s u = true -> as_status_is_included t u = true ->
  as_status_is_included (as_status_join s t) u = true.
Proof. intros [] [] []; simpl; intros H1 H2; try reflexivity; discriminate. Qed.

Theorem as_status_narrow_comm : forall s t, as_status_narrow s t = as_status_narrow t s.
Proof. intros [] []; reflexivity. Qed.

Theorem as_status_narrow_lower : forall s t r,
  as_status_narrow s t = Some r ->
  as_status_is_included r s = true /\ as_status_is_included r t = true.
Proof.
  intros [] [] r H; simpl in H; inversion H; subst; split; reflexivity.
Qed.

Theorem as_status_narrow_greatest : forall s t r c,
  as_status_narrow s t = Some r ->
  as_status_is_included c s = true -> as_status_is_included c t = true ->
  as_status_is_included c r = true.
Proof.
  intros [] [] r [] H; simpl in H; inversion H; subst; simpl; intros H1 H2;
    try reflexivity; discriminate.
Qed.

Lemma status_consistent_narrow_total : forall s t,
  status_consistent s t = true ->
  as_status_narrow s t = Some (as_status_narrow_total s t).
Proof.
  intros s t H. unfold status_consistent, as_status_narrow_total in *.
  destruct (as_status_narrow s t); [reflexivity | discriminate H].
Qed.

Theorem status_holds_included : forall s t (P : Prop),
  as_status_is_included s t = true -> status_holds s P -> status_holds t P.
Proof. intros [] [] P H Hs; simpl in *; try exact Hs; try exact I; discriminate H. Qed.

Theorem status_holds_join : forall s t (P : Prop),
  status_holds s P \/ status_holds t P -> status_holds (as_status_join s t) P.
Proof. intros [] [] P [H | H]; simpl in *; try exact H; exact I. Qed.

Theorem status_holds_narrow : forall s t (P : Prop),
  status_holds s P -> status_holds t P ->
  exists r, as_status_narrow s t = Some r /\ status_holds r P.
Proof.
  intros [] [] P H1 H2; simpl in *;
    try (eexists; split; [reflexivity | simpl; first [exact H1 | exact H2 | exact I]]);
    exfalso; tauto.
Qed.

Lemma status_holds_narrow_total : forall s t (P : Prop),
  status_holds s P -> status_holds t P -> status_holds (as_status_narrow_total s t) P.
Proof.
  intros s t P H1 H2. destruct (status_holds_narrow s t P H1 H2) as [r [E Hr]].
  unfold as_status_narrow_total. rewrite E. exact Hr.
Qed.

(** ========================================================================= *)
(** Section 2: Operations                                                     *)
(** ========================================================================= *)

(** [Alarmset.none]: no alarm (every status is [STTrue]). *)
Definition as_none : alarmset := ASJust [].

(** [Alarmset.all]: every alarm may arise. *)
Definition as_all : alarmset := ASAllBut [].

(** [Alarmset.is_empty]. *)
Definition as_is_empty (a : alarmset) : bool :=
  match a with
  | ASJust [] => true
  | _ => false
  end.

(** True iff every alarm has status [STTrue] (on canonical sets: iff the
    set is [as_none]). *)
Definition as_only_true (a : alarmset) : bool :=
  match a with
  | ASJust [] => true
  | _ => false
  end.

(** [Alarmset.singleton ~status alarm]. *)
Definition as_singleton (s : alarm_status) (key : Z) : alarmset :=
  match s with
  | STTrue => ASJust []
  | _ => ASJust [(key, s)]
  end.

(** [Alarmset.set alarm status set]. *)
Definition as_set (key : Z) (s : alarm_status) (a : alarmset) : alarmset :=
  match a with
  | ASJust m =>
      match s with
      | STTrue => ASJust (am_remove key m)
      | _ => ASJust (am_add key s m)
      end
  | ASAllBut m =>
      match s with
      | STUnknown => ASAllBut (am_remove key m)
      | _ => ASAllBut (am_add key s m)
      end
  end.

(** The alarm set with default [d] ([d] is never [STFalse] below). *)
Definition as_of_default (d : alarm_status) (m : list (Z * alarm_status)) : alarmset :=
  match d with
  | STTrue => ASJust m
  | _ => ASAllBut m
  end.

(** [return] of [Alarmset.merge]: drop a binding equal to the default. *)
Definition as_norm (d s : alarm_status) : option alarm_status :=
  if status_eqb s d then None else Some s.

(** [Alarmset.merge ~combine merge_status s1 s2].  Unlike the OCaml code,
    one-sided bindings are normalized against the default of the result
    also when [combine] is true, so the result is always canonical. *)
Definition as_merge (combine : bool) (f : alarm_status -> alarm_status -> alarm_status)
  (a b : alarmset) : alarmset :=
  let d1 := as_default a in
  let d2 := as_default b in
  let d := f d1 d2 in
  as_of_default d
    (am_merge (fun _ p q => as_norm d (f p q))
       (fun _ p => as_norm d (if combine then p else f p d2))
       (fun _ q => as_norm d (if combine then q else f d1 q))
       (as_get a) (as_get b)).

(** [Alarmset.union]: pointwise join (same expression, different states). *)
Definition as_union (a b : alarmset) : alarmset := as_merge false as_status_join a b.

Definition as_consistent (a b : alarmset) : bool :=
  am_forall2 (fun _ p q => status_consistent p q)
    (fun _ p => status_consistent p (as_default b))
    (fun _ q => status_consistent (as_default a) q)
    (as_get a) (as_get b).

(** [Alarmset.inter]: pointwise [Status.inter]; [None] is [`Inconsistent]. *)
Definition as_inter (a b : alarmset) : option alarmset :=
  if as_consistent a b then Some (as_merge false as_status_narrow_total a b) else None.

(** [Alarmset.combine] (same state, different expressions): a binding
    explicit on one side only is kept, bindings explicit on both sides
    are intersected, the defaults are intersected.  Total: where Frama-C
    calls [Self.fatal] the alarm gets [STUnknown]. *)
Definition as_combine (a b : alarmset) : alarmset := as_merge true as_status_narrow_total a b.

(** Pointwise inclusion: [a] is included in [b] when [b] is the weaker
    claim. *)
Definition as_is_included (a b : alarmset) : bool :=
  as_status_is_included (as_default a) (as_default b) &&
  am_forall2 (fun _ p q => as_status_is_included p q)
    (fun _ p => as_status_is_included p (as_default b))
    (fun _ q => as_status_is_included (as_default a) q)
    (as_get a) (as_get b).

(** ========================================================================= *)
(** Section 3: Helper lemmas                                                  *)
(** ========================================================================= *)

Lemma wf_alarmset_find : forall a,
  wf_alarmset a -> forall k s, am_find k (as_get a) = Some s -> s <> as_default a.
Proof.
  intros a [Hs Hf] k s H. apply am_find_In in H; [| exact Hs].
  rewrite Forall_forall in Hf. exact (Hf (k, s) H).
Qed.

Lemma wf_alarmset_intro : forall a,
  sorted_keys (as_get a) ->
  (forall k s, am_find k (as_get a) = Some s -> s <> as_default a) ->
  wf_alarmset a.
Proof.
  intros a Hs H. split; [exact Hs |]. apply Forall_forall. intros [k s] Hin. simpl.
  apply (H k). apply am_find_In; [exact Hs | exact Hin].
Qed.

Lemma as_default_not_false : forall a, as_default a <> STFalse.
Proof. intros []; simpl; discriminate. Qed.

Lemma as_of_default_get : forall d m, as_get (as_of_default d m) = m.
Proof. intros [] m; reflexivity. Qed.

Lemma as_of_default_default : forall d m,
  d <> STFalse -> as_default (as_of_default d m) = d.
Proof. intros [] m H; simpl; try reflexivity. exfalso. apply H. reflexivity. Qed.

Lemma as_norm_get : forall d s,
  match as_norm d s with Some r => r | None => d end = s.
Proof.
  intros d s. unfold as_norm. destruct (status_eqb s d) eqn:E; [| reflexivity].
  apply status_eqb_spec in E. symmetry. exact E.
Qed.

Lemma as_norm_some : forall d s r, as_norm d s = Some r -> r <> d.
Proof.
  intros d s r H. unfold as_norm in H. destruct (status_eqb s d) eqn:E; [discriminate H |].
  inversion H; subst r. intro Heq. apply status_eqb_spec in Heq. rewrite Heq in E. discriminate E.
Qed.

Lemma join_default_not_false : forall a b,
  as_status_join (as_default a) (as_default b) <> STFalse.
Proof. intros [] []; simpl; discriminate. Qed.

Lemma narrow_default_not_false : forall a b,
  as_status_narrow_total (as_default a) (as_default b) <> STFalse.
Proof. intros [] []; simpl; discriminate. Qed.

Lemma am_find_above : forall A (m : list (Z * A)) k,
  (forall x, In x (map fst m) -> x < k) -> am_find k m = None.
Proof.
  intros A m. induction m as [| [k' v] r IH]; intros k H; simpl; [reflexivity |].
  assert (Hk : k' < k) by (apply H; left; reflexivity).
  destruct (Z.eqb_spec k' k) as [E | E]; [lia |].
  destruct (Z.ltb_spec k k') as [L | L]; [lia |].
  apply IH. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma list_bound : forall l : list Z, exists k, forall x, In x l -> x < k.
Proof.
  induction l as [| a l [k Hk]].
  - exists 0. intros x [].
  - exists (Z.max k (a + 1)). intros x [E | Hin].
    + subst x. lia.
    + specialize (Hk x Hin). lia.
Qed.

(** A key bound in neither map. *)
Lemma as_find_fresh : forall a b,
  exists k, as_find k a = as_default a /\ as_find k b = as_default b.
Proof.
  intros a b.
  destruct (list_bound (map fst (as_get a) ++ map fst (as_get b))) as [k Hk].
  exists k. unfold as_find.
  rewrite (am_find_above _ (as_get a) k), (am_find_above _ (as_get b) k).
  - split; reflexivity.
  - intros x Hx. apply Hk. apply in_or_app. right. exact Hx.
  - intros x Hx. apply Hk. apply in_or_app. left. exact Hx.
Qed.

Lemma am_find_lin_ext : forall A (m1 m2 : list (Z * A)),
  sorted_keys m1 -> sorted_keys m2 ->
  (forall k, am_find_lin k m1 = am_find_lin k m2) -> m1 = m2.
Proof.
  intros A m1. induction m1 as [| [k1 v1] r1 IH]; intros [| [k2 v2] r2] H1 H2 H.
  - reflexivity.
  - specialize (H k2). simpl in H. rewrite Z.eqb_refl in H. discriminate H.
  - specialize (H k1). simpl in H. rewrite Z.eqb_refl in H. discriminate H.
  - apply sorted_keys_cons_iff in H1. destruct H1 as [L1 S1].
    apply sorted_keys_cons_iff in H2. destruct H2 as [L2 S2].
    assert (Hk : k1 = k2).
    { pose proof (H k1) as Ha. pose proof (H k2) as Hb. simpl in Ha, Hb.
      rewrite Z.eqb_refl in Ha. rewrite Z.eqb_refl in Hb.
      revert Ha Hb.
      destruct (Z.eqb k2 k1) eqn:E21; destruct (Z.eqb k1 k2) eqn:E12; intros Ha Hb.
      - apply Z.eqb_eq in E12. exact E12.
      - apply Z.eqb_eq in E21. symmetry. exact E21.
      - apply Z.eqb_eq in E12. exact E12.
      - symmetry in Ha. apply am_find_lin_some_in in Ha. apply am_find_lin_some_in in Hb.
        assert (k2 < k1)
          by (apply L2; apply in_map_iff; exists (k1, v1); split; [reflexivity | exact Ha]).
        assert (k1 < k2)
          by (apply L1; apply in_map_iff; exists (k2, v2); split; [reflexivity | exact Hb]).
        lia. }
    subst k2.
    assert (Hv : v1 = v2).
    { specialize (H k1). simpl in H. rewrite Z.eqb_refl in H. congruence. }
    subst v2. f_equal. apply IH; try assumption.
    intros k. specialize (H k). simpl in H. revert H.
    destruct (Z.eqb k1 k) eqn:E; intros H; [| exact H].
    apply Z.eqb_eq in E. subst k.
    rewrite (am_find_lin_none _ k1 r1 L1), (am_find_lin_none _ k1 r2 L2). reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: Extensionality of canonical sets                               *)
(** ========================================================================= *)

Theorem as_ext : forall a b,
  wf_alarmset a -> wf_alarmset b ->
  (forall k, as_find k a = as_find k b) -> a = b.
Proof.
  intros a b Wa Wb H.
  assert (Hd : as_default a = as_default b).
  { destruct (as_find_fresh a b) as [k [E1 E2]]. rewrite <- E1, <- E2. apply H. }
  assert (Hm : as_get a = as_get b).
  { apply am_find_lin_ext; [exact (proj1 Wa) | exact (proj1 Wb) |]. intros k.
    rewrite <- (am_find_lin_eq _ k _ (proj1 Wa)), <- (am_find_lin_eq _ k _ (proj1 Wb)).
    pose proof (H k) as Hk. unfold as_find in Hk.
    pose proof (wf_alarmset_find a Wa k) as Fa. pose proof (wf_alarmset_find b Wb k) as Fb.
    revert Hk Fa Fb.
    destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
      intros Hk Fa Fb.
    - congruence.
    - exfalso. apply (Fa p eq_refl). congruence.
    - exfalso. apply (Fb q eq_refl). congruence.
    - reflexivity. }
  destruct a, b; simpl in *; try discriminate Hd; congruence.
Qed.

(** ========================================================================= *)
(** Section 5: [as_find] characterizations and well-formedness                *)
(** ========================================================================= *)

Theorem as_none_wf : wf_alarmset as_none.
Proof. exact wf_alarmset_none. Qed.

Theorem as_all_wf : wf_alarmset as_all.
Proof. exact wf_alarmset_all. Qed.

Theorem as_none_find : forall k, as_find k as_none = STTrue.
Proof. intros k. reflexivity. Qed.

Theorem as_all_find : forall k, as_find k as_all = STUnknown.
Proof. intros k. reflexivity. Qed.

Theorem as_singleton_wf : forall s key, wf_alarmset (as_singleton s key).
Proof.
  intros [] key; simpl; try exact wf_alarmset_none;
    (split; [exact I | constructor; [simpl; discriminate | constructor]]).
Qed.

Theorem as_singleton_find : forall s key k,
  as_find k (as_singleton s key) = if Z.eqb key k then s else STTrue.
Proof.
  intros [] key k; unfold as_singleton, as_find; simpl;
    destruct (Z.eqb key k); try reflexivity; destruct (Z.ltb k key); reflexivity.
Qed.

Theorem as_set_find : forall key s a k,
  sorted_keys (as_get a) ->
  as_find k (as_set key s a) = if Z.eqb key k then s else as_find k a.
Proof.
  intros key s [m | m] k Hs; simpl in Hs; destruct s; unfold as_set, as_find; simpl;
    rewrite ?am_find_remove, ?am_find_add by exact Hs;
    destruct (Z.eqb key k); reflexivity.
Qed.

Theorem as_set_wf : forall key s a, wf_alarmset a -> wf_alarmset (as_set key s a).
Proof.
  intros key s a Hwf. pose proof (wf_alarmset_find a Hwf) as Hf. destruct Hwf as [Hs _].
  destruct a as [m | m]; simpl in *; destruct s; apply wf_alarmset_intro; simpl;
    try (apply am_remove_sorted; exact Hs); try (apply am_add_sorted; exact Hs);
    intros k s'; rewrite ?am_find_remove, ?am_find_add by exact Hs;
    destruct (Z.eqb key k);
    try (intros E; discriminate E);
    try (intros E; inversion E; discriminate);
    apply Hf.
Qed.

Lemma as_merge_wf : forall c f a b,
  sorted_keys (as_get a) -> sorted_keys (as_get b) ->
  f (as_default a) (as_default b) <> STFalse ->
  wf_alarmset (as_merge c f a b).
Proof.
  intros c f a b Ha Hb Hd. apply wf_alarmset_intro.
  - unfold as_merge. rewrite as_of_default_get. apply am_merge_sorted; assumption.
  - intros k s. unfold as_merge.
    rewrite as_of_default_get, as_of_default_default by exact Hd.
    rewrite am_find_merge by assumption.
    destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
      simpl; try (intros E; discriminate E); intros E; apply as_norm_some in E; exact E.
Qed.

Lemma as_merge_find : forall f a b k,
  sorted_keys (as_get a) -> sorted_keys (as_get b) ->
  f (as_default a) (as_default b) <> STFalse ->
  as_find k (as_merge false f a b) = f (as_find k a) (as_find k b).
Proof.
  intros f a b k Ha Hb Hd. unfold as_merge, as_find.
  rewrite as_of_default_get, as_of_default_default by exact Hd.
  rewrite am_find_merge by assumption.
  destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
    simpl; try reflexivity; apply as_norm_get.
Qed.

Lemma as_merge_combine_find : forall f a b k,
  sorted_keys (as_get a) -> sorted_keys (as_get b) ->
  f (as_default a) (as_default b) <> STFalse ->
  as_find k (as_merge true f a b) =
  match am_find k (as_get a), am_find k (as_get b) with
  | Some p, Some q => f p q
  | Some p, None => p
  | None, Some q => q
  | None, None => f (as_default a) (as_default b)
  end.
Proof.
  intros f a b k Ha Hb Hd. unfold as_merge, as_find.
  rewrite as_of_default_get, as_of_default_default by exact Hd.
  rewrite am_find_merge by assumption.
  destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
    simpl; try reflexivity; apply as_norm_get.
Qed.

Theorem as_union_wf : forall a b,
  wf_alarmset a -> wf_alarmset b -> wf_alarmset (as_union a b).
Proof.
  intros a b [Ha _] [Hb _]. apply as_merge_wf; try assumption. apply join_default_not_false.
Qed.

Theorem as_union_find : forall a b k,
  wf_alarmset a -> wf_alarmset b ->
  as_find k (as_union a b) = as_status_join (as_find k a) (as_find k b).
Proof.
  intros a b k [Ha _] [Hb _]. apply as_merge_find; try assumption. apply join_default_not_false.
Qed.

Theorem as_combine_wf : forall a b,
  wf_alarmset a -> wf_alarmset b -> wf_alarmset (as_combine a b).
Proof.
  intros a b [Ha _] [Hb _]. apply as_merge_wf; try assumption. apply narrow_default_not_false.
Qed.

(** The [merge ~combine:true] rule: bindings explicit on one side only are
    kept, bindings explicit on both sides and the defaults are merged. *)
Theorem as_combine_find : forall a b k,
  wf_alarmset a -> wf_alarmset b ->
  as_find k (as_combine a b) =
  match am_find k (as_get a), am_find k (as_get b) with
  | Some p, Some q => as_status_narrow_total p q
  | Some p, None => p
  | None, Some q => q
  | None, None => as_status_narrow_total (as_default a) (as_default b)
  end.
Proof.
  intros a b k [Ha _] [Hb _]. apply as_merge_combine_find; try assumption.
  apply narrow_default_not_false.
Qed.

Lemma default_consistent : forall a b,
  status_consistent (as_default a) (as_default b) = true.
Proof. intros [] []; reflexivity. Qed.

Lemma as_consistent_spec : forall a b,
  sorted_keys (as_get a) -> sorted_keys (as_get b) ->
  (as_consistent a b = true <->
   forall k, status_consistent (as_find k a) (as_find k b) = true).
Proof.
  intros a b Ha Hb. unfold as_consistent. split.
  - intros H k. pose proof (proj1 (am_forall2_spec _ _ _ _ _ _ _ Ha Hb) H k) as Hk.
    unfold as_find, forall2_prop in *. revert Hk.
    destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
      intros Hk; try exact Hk. apply default_consistent.
  - intros H. apply (proj2 (am_forall2_spec _ _ _ _ _ _ _ Ha Hb)). intros k.
    specialize (H k). unfold as_find in H. unfold forall2_prop. revert H.
    destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
      intros H; first [exact H | exact I].
Qed.

Theorem as_inter_wf : forall a b r,
  wf_alarmset a -> wf_alarmset b -> as_inter a b = Some r -> wf_alarmset r.
Proof.
  intros a b r [Ha _] [Hb _] H. unfold as_inter in H.
  destruct (as_consistent a b); [| discriminate H]. inversion H; subst r.
  apply as_merge_wf; try assumption. apply narrow_default_not_false.
Qed.

Theorem as_inter_find : forall a b r k,
  wf_alarmset a -> wf_alarmset b -> as_inter a b = Some r ->
  as_status_narrow (as_find k a) (as_find k b) = Some (as_find k r).
Proof.
  intros a b r k [Ha _] [Hb _] H. unfold as_inter in H.
  destruct (as_consistent a b) eqn:Hc; [| discriminate H]. inversion H; subst r.
  rewrite as_merge_find by (try assumption; apply narrow_default_not_false).
  apply status_consistent_narrow_total.
  exact (proj1 (as_consistent_spec a b Ha Hb) Hc k).
Qed.

(** [as_inter] is defined as soon as no alarm is inconsistent. *)
Theorem as_inter_defined : forall a b,
  wf_alarmset a -> wf_alarmset b ->
  (forall k, as_status_narrow (as_find k a) (as_find k b) <> None) ->
  as_inter a b <> None.
Proof.
  intros a b [Ha _] [Hb _] H. unfold as_inter.
  assert (Hc : as_consistent a b = true).
  { apply (proj2 (as_consistent_spec a b Ha Hb)). intros k. specialize (H k).
    unfold status_consistent. destruct (as_status_narrow (as_find k a) (as_find k b));
      [reflexivity | exfalso; apply H; reflexivity]. }
  rewrite Hc. discriminate.
Qed.

Theorem as_is_included_spec : forall a b,
  wf_alarmset a -> wf_alarmset b ->
  (as_is_included a b = true <->
   forall k, as_status_is_included (as_find k a) (as_find k b) = true).
Proof.
  intros a b [Ha _] [Hb _]. unfold as_is_included. split.
  - intros H k. apply andb_true_iff in H. destruct H as [Hd Hf].
    pose proof (proj1 (am_forall2_spec _ _ _ _ _ _ _ Ha Hb) Hf k) as Hk.
    unfold as_find, forall2_prop in *. revert Hk.
    destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
      intros Hk; first [exact Hk | exact Hd].
  - intros H. apply andb_true_iff. split.
    + destruct (as_find_fresh a b) as [k [E1 E2]]. specialize (H k).
      rewrite E1, E2 in H. exact H.
    + apply (proj2 (am_forall2_spec _ _ _ _ _ _ _ Ha Hb)). intros k.
      specialize (H k). unfold as_find in H. unfold forall2_prop. revert H.
      destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
        intros H; first [exact H | exact I].
Qed.

Theorem as_is_empty_spec : forall a,
  wf_alarmset a -> (as_is_empty a = true <-> a = as_none).
Proof.
  intros a _. split.
  - destruct a as [[| x l] | m]; simpl; intro H; try discriminate H. reflexivity.
  - intros ->. reflexivity.
Qed.

Theorem as_only_true_find : forall a k, as_only_true a = true -> as_find k a = STTrue.
Proof.
  intros [[| x l] | m] k H; simpl in H; try discriminate H. reflexivity.
Qed.

Theorem as_only_true_complete : forall a,
  wf_alarmset a -> (forall k, as_find k a = STTrue) -> as_only_true a = true.
Proof.
  intros a Wa H. assert (E : a = as_none).
  { apply as_ext; [exact Wa | exact as_none_wf |]. intros k. rewrite H. reflexivity. }
  rewrite E. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 6: Lattice laws                                                   *)
(** ========================================================================= *)

Theorem as_union_comm : forall a b,
  wf_alarmset a -> wf_alarmset b -> as_union a b = as_union b a.
Proof.
  intros a b Wa Wb. apply as_ext; try (apply as_union_wf; assumption).
  intros k. rewrite !as_union_find by assumption. apply as_status_join_comm.
Qed.

Theorem as_union_assoc : forall a b c,
  wf_alarmset a -> wf_alarmset b -> wf_alarmset c ->
  as_union a (as_union b c) = as_union (as_union a b) c.
Proof.
  intros a b c Wa Wb Wc.
  apply as_ext; try (repeat apply as_union_wf; assumption).
  intros k. rewrite !as_union_find by (repeat apply as_union_wf; assumption).
  apply as_status_join_assoc.
Qed.

Theorem as_union_idem : forall a, wf_alarmset a -> as_union a a = a.
Proof.
  intros a Wa. apply as_ext; [apply as_union_wf; assumption | exact Wa |].
  intros k. rewrite as_union_find by assumption. apply as_status_join_idem.
Qed.

Theorem as_union_true_iff : forall a b k,
  wf_alarmset a -> wf_alarmset b ->
  as_find k (as_union a b) = STTrue <-> as_find k a = STTrue /\ as_find k b = STTrue.
Proof.
  intros a b k Wa Wb. rewrite as_union_find by assumption.
  destruct (as_find k a), (as_find k b); simpl; split; intro H;
    first [ discriminate H
          | destruct H as [H1 H2]; first [discriminate H1 | discriminate H2]
          | split; reflexivity
          | reflexivity ].
Qed.

Theorem as_is_included_refl : forall a, wf_alarmset a -> as_is_included a a = true.
Proof.
  intros a Wa. apply (proj2 (as_is_included_spec a a Wa Wa)). intros k.
  apply as_status_is_included_refl.
Qed.

Theorem as_is_included_trans : forall a b c,
  wf_alarmset a -> wf_alarmset b -> wf_alarmset c ->
  as_is_included a b = true -> as_is_included b c = true -> as_is_included a c = true.
Proof.
  intros a b c Wa Wb Wc H1 H2. apply (proj2 (as_is_included_spec a c Wa Wc)). intros k.
  eapply as_status_is_included_trans.
  - exact (proj1 (as_is_included_spec a b Wa Wb) H1 k).
  - exact (proj1 (as_is_included_spec b c Wb Wc) H2 k).
Qed.

Theorem as_is_included_antisym : forall a b,
  wf_alarmset a -> wf_alarmset b ->
  as_is_included a b = true -> as_is_included b a = true -> a = b.
Proof.
  intros a b Wa Wb H1 H2. apply as_ext; try assumption. intros k.
  apply as_status_is_included_antisym.
  - exact (proj1 (as_is_included_spec a b Wa Wb) H1 k).
  - exact (proj1 (as_is_included_spec b a Wb Wa) H2 k).
Qed.

Theorem as_union_upper_l : forall a b,
  wf_alarmset a -> wf_alarmset b -> as_is_included a (as_union a b) = true.
Proof.
  intros a b Wa Wb.
  apply (proj2 (as_is_included_spec a _ Wa (as_union_wf a b Wa Wb))). intros k.
  rewrite as_union_find by assumption. apply as_status_join_upper_l.
Qed.

Theorem as_union_upper_r : forall a b,
  wf_alarmset a -> wf_alarmset b -> as_is_included b (as_union a b) = true.
Proof.
  intros a b Wa Wb.
  apply (proj2 (as_is_included_spec b _ Wb (as_union_wf a b Wa Wb))). intros k.
  rewrite as_union_find by assumption. apply as_status_join_upper_r.
Qed.

(** [as_union] is the least upper bound. *)
Theorem as_union_least : forall a b c,
  wf_alarmset a -> wf_alarmset b -> wf_alarmset c ->
  as_is_included a c = true -> as_is_included b c = true ->
  as_is_included (as_union a b) c = true.
Proof.
  intros a b c Wa Wb Wc H1 H2.
  apply (proj2 (as_is_included_spec _ c (as_union_wf a b Wa Wb) Wc)). intros k.
  rewrite as_union_find by assumption. apply as_status_join_least.
  - exact (proj1 (as_is_included_spec a c Wa Wc) H1 k).
  - exact (proj1 (as_is_included_spec b c Wb Wc) H2 k).
Qed.

(** [as_inter], when defined, is the greatest lower bound. *)
Theorem as_inter_lower : forall a b r,
  wf_alarmset a -> wf_alarmset b -> as_inter a b = Some r ->
  as_is_included r a = true /\ as_is_included r b = true.
Proof.
  intros a b r Wa Wb H. pose proof (as_inter_wf a b r Wa Wb H) as Wr.
  split.
  - apply (proj2 (as_is_included_spec r a Wr Wa)). intros k.
    exact (proj1 (as_status_narrow_lower _ _ _ (as_inter_find a b r k Wa Wb H))).
  - apply (proj2 (as_is_included_spec r b Wr Wb)). intros k.
    exact (proj2 (as_status_narrow_lower _ _ _ (as_inter_find a b r k Wa Wb H))).
Qed.

Theorem as_inter_greatest : forall a b r c,
  wf_alarmset a -> wf_alarmset b -> wf_alarmset c -> as_inter a b = Some r ->
  as_is_included c a = true -> as_is_included c b = true ->
  as_is_included c r = true.
Proof.
  intros a b r c Wa Wb Wc H H1 H2. pose proof (as_inter_wf a b r Wa Wb H) as Wr.
  apply (proj2 (as_is_included_spec c r Wc Wr)). intros k.
  eapply as_status_narrow_greatest.
  - exact (as_inter_find a b r k Wa Wb H).
  - exact (proj1 (as_is_included_spec c a Wc Wa) H1 k).
  - exact (proj1 (as_is_included_spec c b Wc Wb) H2 k).
Qed.

Theorem as_inter_comm : forall a b,
  wf_alarmset a -> wf_alarmset b ->
  forall r, as_inter a b = Some r -> as_inter b a = Some r.
Proof.
  intros a b Wa Wb r H.
  assert (Hc : as_consistent b a = true).
  { apply (proj2 (as_consistent_spec b a (proj1 Wb) (proj1 Wa))). intros k.
    pose proof (as_inter_find a b r k Wa Wb H) as E.
    unfold status_consistent. rewrite as_status_narrow_comm, E. reflexivity. }
  destruct (as_inter b a) as [r' |] eqn:E'.
  - f_equal. apply as_ext.
    + exact (as_inter_wf b a r' Wb Wa E').
    + exact (as_inter_wf a b r Wa Wb H).
    + intros k. pose proof (as_inter_find a b r k Wa Wb H) as E1.
      pose proof (as_inter_find b a r' k Wb Wa E') as E2.
      rewrite as_status_narrow_comm in E2. congruence.
  - unfold as_inter in E'. rewrite Hc in E'. discriminate E'.
Qed.

(** [as_all] is the greatest element. *)
Theorem as_all_greatest : forall a, wf_alarmset a -> as_is_included a as_all = true.
Proof.
  intros a Wa. apply (proj2 (as_is_included_spec a as_all Wa as_all_wf)). intros k.
  reflexivity.
Qed.

(** [as_none] is below exactly the sets without a [STFalse] status
    ([STTrue] and [STFalse] are incomparable), and nothing but [as_none]
    is below [as_none]. *)
Theorem as_none_least : forall a,
  wf_alarmset a ->
  (as_is_included as_none a = true <-> forall k, as_find k a <> STFalse).
Proof.
  intros a Wa. split.
  - intros H k. pose proof (proj1 (as_is_included_spec as_none a as_none_wf Wa) H k) as Hk.
    rewrite as_none_find in Hk. destruct (as_find k a); simpl in Hk; discriminate.
  - intros H. apply (proj2 (as_is_included_spec as_none a as_none_wf Wa)). intros k.
    rewrite as_none_find. specialize (H k). destruct (as_find k a); simpl; try reflexivity.
    exfalso. apply H. reflexivity.
Qed.

Theorem as_none_minimal : forall a,
  wf_alarmset a -> as_is_included a as_none = true -> a = as_none.
Proof.
  intros a Wa H. apply as_ext; [exact Wa | exact as_none_wf |]. intros k.
  pose proof (proj1 (as_is_included_spec a as_none Wa as_none_wf) H k) as Hk.
  rewrite as_none_find in *. destruct (as_find k a); simpl in Hk; try discriminate Hk.
  reflexivity.
Qed.

(** ========================================================================= *)
(** Section 7: Soundness against [as_holds]                                   *)
(** ========================================================================= *)

Theorem as_all_holds : forall I, as_holds I as_all.
Proof. intros I k. exact Logic.I. Qed.

Theorem as_none_holds : forall I, as_holds I as_none <-> forall key, I key.
Proof. intros I. split; intros H k; exact (H k). Qed.

Theorem as_singleton_holds : forall I s key,
  as_holds I (as_singleton s key) <->
  status_holds s (I key) /\ forall k, k <> key -> I k.
Proof.
  intros I s key. split.
  - intros H. split.
    + specialize (H key). rewrite as_singleton_find, Z.eqb_refl in H. exact H.
    + intros k Hk. specialize (H k). rewrite as_singleton_find in H.
      destruct (Z.eqb_spec key k) as [E | E]; [exfalso; apply Hk; symmetry; exact E | exact H].
  - intros [H1 H2] k. rewrite as_singleton_find.
    destruct (Z.eqb_spec key k) as [E | E]; [subst k; exact H1 |].
    simpl. apply H2. intro Hk. apply E. symmetry. exact Hk.
Qed.

Theorem as_set_holds : forall I key s a,
  wf_alarmset a -> as_holds I a -> status_holds s (I key) -> as_holds I (as_set key s a).
Proof.
  intros I key s a Wa H Hs k. rewrite as_set_find by exact (proj1 Wa).
  destruct (Z.eqb_spec key k) as [E | E]; [subst k; exact Hs | exact (H k)].
Qed.

Theorem as_is_included_sound : forall I a b,
  wf_alarmset a -> wf_alarmset b ->
  as_is_included a b = true -> as_holds I a -> as_holds I b.
Proof.
  intros I a b Wa Wb H Ha k.
  eapply status_holds_included; [| exact (Ha k)].
  exact (proj1 (as_is_included_spec a b Wa Wb) H k).
Qed.

Theorem as_union_sound : forall I a b,
  wf_alarmset a -> wf_alarmset b ->
  as_holds I a \/ as_holds I b -> as_holds I (as_union a b).
Proof.
  intros I a b Wa Wb H k. rewrite as_union_find by assumption.
  apply status_holds_join. destruct H as [H | H]; [left | right]; exact (H k).
Qed.

Theorem as_inter_sound : forall I a b,
  wf_alarmset a -> wf_alarmset b ->
  as_holds I a -> as_holds I b ->
  exists r, as_inter a b = Some r /\ as_holds I r.
Proof.
  intros I a b Wa Wb Ha Hb.
  assert (Hc : as_consistent a b = true).
  { apply (proj2 (as_consistent_spec a b (proj1 Wa) (proj1 Wb))). intros k.
    destruct (status_holds_narrow _ _ _ (Ha k) (Hb k)) as [r [E _]].
    unfold status_consistent. rewrite E. reflexivity. }
  unfold as_inter. rewrite Hc. eexists. split; [reflexivity |].
  intros k.
  rewrite as_merge_find by (first [exact (proj1 Wa) | exact (proj1 Wb)
                                  | apply narrow_default_not_false]).
  apply status_holds_narrow_total; [exact (Ha k) | exact (Hb k)].
Qed.

(** Combine soundness: two alarm maps produced in the same state (both
    hold for the same interpretation) combine into a map that holds. *)
Theorem as_combine_sound : forall I a b,
  wf_alarmset a -> wf_alarmset b ->
  as_holds I a -> as_holds I b -> as_holds I (as_combine a b).
Proof.
  intros I a b Wa Wb Ha Hb k. rewrite as_combine_find by assumption.
  pose proof (Ha k) as Hak. pose proof (Hb k) as Hbk. unfold as_find in Hak, Hbk.
  revert Hak Hbk.
  destruct (am_find k (as_get a)) as [p |]; destruct (am_find k (as_get b)) as [q |];
    intros Hak Hbk.
  - apply status_holds_narrow_total; assumption.
  - exact Hak.
  - exact Hbk.
  - apply status_holds_narrow_total; assumption.
Qed.

Theorem as_only_true_sound : forall I a,
  as_only_true a = true -> as_holds I a -> forall key, I key.
Proof.
  intros I a H Ha key. specialize (Ha key).
  rewrite (as_only_true_find a key H) in Ha. exact Ha.
Qed.

(** A status [STTrue] in a set that holds gives the guarded assertion. *)
Theorem as_holds_true : forall I a key,
  as_holds I a -> as_find key a = STTrue -> I key.
Proof. intros I a key H E. specialize (H key). rewrite E in H. exact H. Qed.
