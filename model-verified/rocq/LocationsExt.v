(** * LocationsExt: extended [Addresses.Bits] and [Locations] with [IExtSet]
    and dynamic [plevel] bit-enumeration.

    Composes directly on [OffsetmapVerified.IntIntervalsExt] ([ival_in_ext],
    [itv_from_ival_size_ext], [itv_from_ival_size_under_ext]) and
    [ModelVerified.LocationsSpec], preserving exact small-set precision on
    non-periodic offset sets such as [{0; 32; 96}]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset IntIntervalsExt.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone LocationsSpec.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Extended [ival_in_ext] operations and soundness                *)
(** ========================================================================= *)

Definition ii_ext_is_bottom (iv : ival_in_ext) : bool :=
  match iv with
  | IExtBot => true
  | IExtSet [] => true
  | IExtSet (_ :: _) => false
  | IExtItv _ _ _ _ => false
  end.

Definition ii_ext_nonbot (iv : ival_in_ext) : option ival_in_ext :=
  if ii_ext_is_bottom iv then None else Some iv.

Definition ii_ext_top : ival_in_ext := IExtItv None None 0 1.

Definition opt_gamma_ii_ext (o : option ival_in_ext) (z : Z) : Prop :=
  match o with
  | Some iv => gamma_ival_in_ext iv z
  | None => False
  end.

Lemma ii_ext_top_wf : wf_ival_in_ext ii_ext_top.
Proof. exact ii_top_wf. Qed.

Lemma ii_ext_top_gamma : forall z, gamma_ival_in_ext ii_ext_top z.
Proof. exact ii_top_gamma. Qed.

Lemma ii_ext_is_bottom_spec : forall iv,
  ii_ext_is_bottom iv = true -> forall z, ~ gamma_ival_in_ext iv z.
Proof.
  intros [| [| x xs] | lo hi r m] H z G; simpl in *; try discriminate; contradiction.
Qed.

Lemma ii_ext_nonbot_gamma : forall iv z,
  opt_gamma_ii_ext (ii_ext_nonbot iv) z <-> gamma_ival_in_ext iv z.
Proof.
  intros [| [| x xs] | lo hi r m] z; simpl; tauto.
Qed.

Lemma ii_ext_nonbot_some : forall iv iv',
  ii_ext_nonbot iv = Some iv' -> iv' = iv /\ ii_ext_is_bottom iv = false.
Proof.
  intros iv iv' H. unfold ii_ext_nonbot in H.
  destruct (ii_ext_is_bottom iv) eqn:Eb; [discriminate |].
  inversion H; subst. split; reflexivity.
Qed.

(** Computable membership test in [ival_in]. *)
Definition ii_memb_ival_in (iv : ival_in) (z : Z) : bool :=
  match iv with
  | IBot => false
  | IRange lo hi r m =>
      (match lo with Some a => a <=? z | None => true end) &&
      (match hi with Some b => z <=? b | None => true end) &&
      (0 <? m) && (z mod m =? r)
  end.

Lemma ii_memb_ival_in_iff : forall iv z,
  wf_ival_in iv -> (ii_memb_ival_in iv z = true <-> gamma_ival_in iv z).
Proof.
  intros [| lo hi r m] z Hwf; simpl.
  - split; [discriminate | contradiction].
  - destruct Hwf as (Hm & Hr & _).
    rewrite !andb_true_iff, Z.ltb_lt, Z.eqb_eq.
    destruct lo as [a |], hi as [b |]; simpl; rewrite ?Z.leb_le; intuition lia.
Qed.

(** Exact zero test on [ival_in_ext]. *)
Definition ii_ext_is_zero (iv : ival_in_ext) : bool :=
  match iv with
  | IExtBot => false
  | IExtSet [] => false
  | IExtSet l => forallb (Z.eqb 0) l
  | IExtItv (Some a) (Some c) _ _ => (a =? 0) && (c =? 0)
  | IExtItv _ _ _ _ => false
  end.

Lemma ii_ext_is_zero_spec : forall iv o,
  ii_ext_is_zero iv = true -> gamma_ival_in_ext iv o -> o = 0.
Proof.
  intros [| [| x xs] | [a |] [c |] r m] o H G;
    cbn [ii_ext_is_zero gamma_ival_in_ext gamma_ival_in In forallb] in *;
    try discriminate; try contradiction.
  - apply andb_true_iff in H. destruct H as [Hx Hxs].
    destruct G as [-> | Hin].
    + apply Z.eqb_eq in Hx. lia.
    + rewrite forallb_forall in Hxs. specialize (Hxs o Hin). apply Z.eqb_eq in Hxs. lia.
  - apply andb_true_iff in H. destruct H as [Ha Hc].
    apply Z.eqb_eq in Ha, Hc. destruct G as (A & B & _). simpl in A, B. lia.
Qed.

(** Exact cardinal-zero-or-one test on [ival_in_ext]. *)
Definition ii_ext_card01 (iv : ival_in_ext) : bool :=
  match iv with
  | IExtBot => true
  | IExtSet [] => true
  | IExtSet (x :: r) => forallb (Z.eqb x) r
  | IExtItv (Some a) (Some b) _ _ => Z.eqb a b
  | IExtItv _ _ _ _ => false
  end.

Lemma ii_ext_card01_spec : forall iv x y,
  ii_ext_card01 iv = true -> gamma_ival_in_ext iv x -> gamma_ival_in_ext iv y -> x = y.
Proof.
  intros [| [| a r] | [a |] [b |] rem modu] x y H Hx Hy; simpl in *;
    try discriminate; try contradiction.
  - rewrite forallb_forall in H.
    destruct Hx as [<- | Hx]; destruct Hy as [<- | Hy].
    + reflexivity.
    + specialize (H y Hy). apply Z.eqb_eq in H. exact H.
    + specialize (H x Hx). apply Z.eqb_eq in H. symmetry. exact H.
    + pose proof (H x Hx) as Ex. pose proof (H y Hy) as Ey.
      apply Z.eqb_eq in Ex, Ey. congruence.
  - apply Z.eqb_eq in H. destruct Hx as (A & B & _). destruct Hy as (C & D & _).
    simpl in A, B, C, D. lia.
Qed.

(** Narrowing [ival_in_ext] by a well-formed [ival_in] (exact on [IExtSet]). *)
Definition ii_ext_narrow_ival (a : ival_in_ext) (b : ival_in) : ival_in_ext :=
  match a with
  | IExtBot => IExtBot
  | IExtSet l =>
      match filter (ii_memb_ival_in b) l with
      | [] => IExtBot
      | l' => IExtSet l'
      end
  | IExtItv lo hi r m => ival_in_to_ext (ii_narrow (IRange lo hi r m) b)
  end.

Lemma ii_ext_narrow_ival_wf : forall a b,
  wf_ival_in_ext a -> wf_ival_in b -> wf_ival_in_ext (ii_ext_narrow_ival a b).
Proof.
  intros [| l | lo hi r m] b Ha Hb; cbn [ii_ext_narrow_ival].
  - exact I.
  - destruct (filter (ii_memb_ival_in b) l); exact I.
  - apply ival_in_to_ext_wf. apply ii_narrow_wf; assumption.
Qed.

Lemma ii_ext_narrow_ival_sound : forall a b z,
  wf_ival_in_ext a -> wf_ival_in b ->
  gamma_ival_in_ext a z -> gamma_ival_in b z ->
  gamma_ival_in_ext (ii_ext_narrow_ival a b) z.
Proof.
  intros [| l | lo hi r m] b z Ha Hb Ga Gb; cbn [ii_ext_narrow_ival].
  - contradiction.
  - assert (Hin : In z (filter (ii_memb_ival_in b) l)).
    { apply filter_In. split; [exact Ga |]. apply ii_memb_ival_in_iff; assumption. }
    destruct (filter (ii_memb_ival_in b) l); [contradiction | exact Hin].
  - rewrite ival_in_to_ext_gamma. apply ii_narrow_sound; assumption.
Qed.

Lemma ii_ext_narrow_ival_reduce_l : forall a b z,
  wf_ival_in_ext a -> wf_ival_in b ->
  gamma_ival_in_ext (ii_ext_narrow_ival a b) z ->
  gamma_ival_in_ext a z.
Proof.
  intros [| l | lo hi r m] b z Ha Hb G; cbn [ii_ext_narrow_ival] in G.
  - contradiction.
  - destruct (filter (ii_memb_ival_in b) l) as [| x xs] eqn:Ef; [contradiction |].
    assert (Hin : In z (filter (ii_memb_ival_in b) l)) by (rewrite Ef; exact G).
    apply filter_In in Hin. exact (proj1 Hin).
  - rewrite ival_in_to_ext_gamma in G. exact (ii_narrow_reduce_l _ _ _ Ha Hb G).
Qed.

Lemma ii_ext_narrow_ival_reduce_r1 : forall a b z,
  wf_ival_in_ext a -> wf_ival_in b -> ii_modu1 b ->
  gamma_ival_in_ext (ii_ext_narrow_ival a b) z ->
  gamma_ival_in b z.
Proof.
  intros [| l | lo hi r m] b z Ha Hb Hm G; cbn [ii_ext_narrow_ival] in G.
  - contradiction.
  - destruct (filter (ii_memb_ival_in b) l) as [| x xs] eqn:Ef; [contradiction |].
    assert (Hin : In z (filter (ii_memb_ival_in b) l)) by (rewrite Ef; exact G).
    apply filter_In in Hin. apply ii_memb_ival_in_iff; [exact Hb | exact (proj2 Hin)].
  - rewrite ival_in_to_ext_gamma in G. exact (ii_narrow_reduce_r1 _ _ _ Ha Hb Hm G).
Qed.

(** Bounds check on [ival_in_ext] for surely-valid accesses. *)
Definition ii_ext_bounds_ok (ak : access_kind) (n : Z) (iv : ival_in_ext) (mn mx : Z) : bool :=
  match iv with
  | IExtBot => false
  | IExtSet [] => false
  | IExtSet l => forallb (fun o => (mn <=? o) && (o <=? last_valid_offset_under ak n mx)) l
  | IExtItv lo hi r m => bounds_ok ak n (IRange lo hi r m) mn mx
  end.

Lemma ii_ext_bounds_ok_spec : forall ak n iv mn mx o,
  ii_ext_bounds_ok ak n iv mn mx = true -> gamma_ival_in_ext iv o ->
  mn <= o <= last_valid_offset_under ak n mx.
Proof.
  intros ak n [| [| x xs] | lo hi r m] mn mx o H G; simpl in *;
    try discriminate; try contradiction.
  - apply andb_true_iff in H. destruct H as [Hx Hxs].
    destruct G as [-> | Hin].
    + apply andb_true_iff in Hx. destruct Hx as [H1 H2].
      apply Z.leb_le in H1, H2. lia.
    + rewrite forallb_forall in Hxs. specialize (Hxs o Hin).
      apply andb_true_iff in Hxs. destruct Hxs as [H1 H2].
      apply Z.leb_le in H1, H2. lia.
  - exact (bounds_ok_spec ak n (IRange lo hi r m) mn mx o H G).
Qed.

Definition offset_is_in_validity_ext (ak : access_kind) (n : Z) (val : base_validity)
  (iv : ival_in_ext) : bool :=
  match val with
  | VEmpty => is_empty_access ak n && ii_ext_is_zero iv
  | VInvalid => is_anyptr ak && ii_ext_is_zero iv
  | VKnown lo hi => ii_ext_bounds_ok ak n iv lo hi
  | VUnknown lo kh _ => (lo <=? kh) && ii_ext_bounds_ok ak n iv lo kh
  | VVariable _ mn _ => ii_ext_bounds_ok ak n iv 0 mn
  end.

Lemma offset_is_in_validity_ext_spec : forall ak n val iv o,
  offset_is_in_validity_ext ak n val iv = true -> gamma_ival_in_ext iv o ->
  in_validity_surely ak n val o.
Proof.
  intros ak n [| | lo hi | lo kh hi | w mn mx] iv o H G;
    cbn [offset_is_in_validity_ext in_validity_surely] in *.
  - apply andb_true_iff in H. destruct H as [Ha Hz].
    destruct ak; cbn [is_anyptr] in Ha; try discriminate.
    split; [reflexivity | exact (ii_ext_is_zero_spec iv o Hz G)].
  - apply andb_true_iff in H. destruct H as [He Hz].
    split; [exact He | exact (ii_ext_is_zero_spec iv o Hz G)].
  - exact (ii_ext_bounds_ok_spec ak n iv lo hi o H G).
  - apply andb_true_iff in H. destruct H as [Hk Hb]. apply Z.leb_le in Hk.
    split; [exact Hk | exact (ii_ext_bounds_ok_spec ak n iv lo kh o Hb G)].
  - exact (ii_ext_bounds_ok_spec ak n iv 0 mn o H G).
Qed.

Definition is_valid_offset_ext (env : model_env) (ak : access_kind) (n : Z) (b : base_id)
  (iv : ival_in_ext) : bool :=
  ii_ext_is_bottom iv ||
  (negb (is_write ak && bi_read_only (env b)) &&
   (offset_is_in_validity_ext ak n (bi_validity (env b)) iv ||
    (is_anyptr ak && bi_is_null (env b) && ii_ext_is_zero iv))).

Lemma is_valid_offset_ext_spec : forall env ak n b iv o,
  is_valid_offset_ext env ak n b iv = true -> gamma_ival_in_ext iv o ->
  surely_valid env ak n b o.
Proof.
  intros env ak n b iv o H G. unfold is_valid_offset_ext in H.
  apply orb_true_iff in H. destruct H as [H | H].
  - exfalso. exact (ii_ext_is_bottom_spec iv H o G).
  - apply andb_true_iff in H. destruct H as [Hro H]. split.
    + intros [Hak Hr]. subst ak. rewrite Hr in Hro. discriminate.
    + apply orb_true_iff in H. destruct H as [H | H].
      * left. exact (offset_is_in_validity_ext_spec ak n _ iv o H G).
      * right. apply andb_true_iff in H. destruct H as [H Hz].
        apply andb_true_iff in H. destruct H as [Ha Hn].
        destruct ak; cbn [is_anyptr] in Ha; try discriminate.
        split; [reflexivity | split; [| exact (ii_ext_is_zero_spec iv o Hz G)]].
        unfold bi_is_null in Hn. destruct (bi_kind (env b)); try discriminate. reflexivity.
Qed.

(** Pairwise overlap test on [ival_in_ext] (exact on [IExtSet x IExtSet]). *)
Definition pair_may_overlap (size : Z) (strict : bool) (o1 o2 : Z) : bool :=
  (1 <=? size) && (o1 - o2 <=? size - 1) && (o2 - o1 <=? size - 1) &&
  (negb strict || negb (o1 =? o2)).

Lemma pair_may_overlap_iff : forall size strict o1 o2,
  pair_may_overlap size strict o1 o2 = true <->
  (1 <= size /\ o1 - o2 <= size - 1 /\ o2 - o1 <= size - 1 /\ (strict = true -> o1 <> o2)).
Proof.
  intros size strict o1 o2. unfold pair_may_overlap.
  rewrite !andb_true_iff, orb_true_iff, !Z.leb_le, !negb_true_iff, Z.eqb_neq.
  destruct strict; simpl; intuition discriminate || lia.
Qed.

Definition diff_may_be_small_ext (iv1 iv2 : ival_in_ext) (size : Z) (strict : bool) : bool :=
  match iv1, iv2 with
  | IExtBot, _ | _, IExtBot => false
  | IExtSet l1, IExtSet l2 =>
      existsb (fun o1 => existsb (fun o2 => pair_may_overlap size strict o1 o2) l2) l1
  | IExtSet l1, IExtItv l2 h2 r2 m2 =>
      existsb (fun o1 => diff_may_be_small (ival_in_singleton o1) (IRange l2 h2 r2 m2) size strict) l1
  | IExtItv l1 h1 r1 m1, IExtSet l2 =>
      existsb (fun o2 => diff_may_be_small (IRange l1 h1 r1 m1) (ival_in_singleton o2) size strict) l2
  | IExtItv l1 h1 r1 m1, IExtItv l2 h2 r2 m2 =>
      diff_may_be_small (IRange l1 h1 r1 m1) (IRange l2 h2 r2 m2) size strict
  end.

Lemma diff_may_be_small_ext_sound : forall iv1 iv2 size strict o1 o2,
  gamma_ival_in_ext iv1 o1 -> gamma_ival_in_ext iv2 o2 -> 1 <= size ->
  o1 - o2 <= size - 1 -> o2 - o1 <= size - 1 -> (strict = true -> o1 <> o2) ->
  diff_may_be_small_ext iv1 iv2 size strict = true.
Proof.
  intros [| l1 | l1 h1 r1 m1] [| l2 | l2 h2 r2 m2] size strict o1 o2 G1 G2 Hs D1 D2 Hst;
    cbn [diff_may_be_small_ext gamma_ival_in_ext] in *; try contradiction.
  - apply existsb_exists. exists o1. split; [exact G1 |].
    apply existsb_exists. exists o2. split; [exact G2 |].
    apply pair_may_overlap_iff. repeat split; assumption.
  - apply existsb_exists. exists o1. split; [exact G1 |].
    eapply diff_may_be_small_sound; [| exact G2 | exact Hs | exact D1 | exact D2 | exact Hst].
    apply gamma_ival_in_singleton. reflexivity.
  - apply existsb_exists. exists o2. split; [exact G2 |].
    eapply diff_may_be_small_sound; [exact G1 | | exact Hs | exact D1 | exact D2 | exact Hst].
    apply gamma_ival_in_singleton. reflexivity.
  - eapply diff_may_be_small_sound; eassumption.
Qed.

(** ========================================================================= *)
(** Section 2: Extended bit addresses and locations                           *)
(** ========================================================================= *)

Inductive addr_bits_ext : Type :=
| ABExtTop (bs : base_set) (org : origin)
| ABExtMap (m : list (base_id * ival_in_ext)).

Record location_ext : Type := mk_loc_ext {
  loc_ext_addr : addr_bits_ext;
  loc_ext_size : size_or_top
}.

Definition ab_ext_ok (k : Z) (iv : ival_in_ext) : Prop :=
  0 <= k /\ wf_ival_in_ext iv /\ ii_ext_is_bottom iv = false.

Definition wf_addr_ext (a : addr_bits_ext) : Prop :=
  match a with
  | ABExtTop bs _ => wf_bs bs
  | ABExtMap m => sorted_keys m /\ Forall (fun kv => ab_ext_ok (fst kv) (snd kv)) m
  end.

Definition gamma_addr_ext (a : addr_bits_ext) (b : base_id) (o : Z) : Prop :=
  match a with
  | ABExtTop bs _ => bs_mem b bs
  | ABExtMap m => exists iv, am_find b m = Some iv /\ gamma_ival_in_ext iv o
  end.

Definition wf_loc_ext (l : location_ext) : Prop :=
  wf_addr_ext (loc_ext_addr l) /\
  match loc_ext_size l with
  | SValue n => 0 <= n
  | STop => True
  end.

Definition gamma_loc_ext (l : location_ext) (b : base_id) (o : Z) : Prop :=
  gamma_addr_ext (loc_ext_addr l) b o.

(** Embedding legacy [addr_bits] / [location] into [addr_bits_ext] / [location_ext]. *)
Definition addr_to_ext (a : addr_bits) : addr_bits_ext :=
  match a with
  | ABTop bs org => ABExtTop bs org
  | ABMap m => ABExtMap (am_map (fun _ iv => ival_in_to_ext iv) m)
  end.

Definition loc_to_ext (l : location) : location_ext :=
  mk_loc_ext (addr_to_ext (loc_addr l)) (loc_size l).

Lemma wf_abext_iff : forall m,
  wf_addr_ext (ABExtMap m) <->
  sorted_keys m /\ forall k iv, am_find k m = Some iv -> ab_ext_ok k iv.
Proof.
  intros m. simpl. split.
  - intros [Hs Hf]. split; [exact Hs |]. exact (proj1 (am_forall_find _ ab_ext_ok m Hs) Hf).
  - intros [Hs Hf]. split; [exact Hs |]. exact (proj2 (am_forall_find _ ab_ext_ok m Hs) Hf).
Qed.

Lemma wf_abext_find : forall m k iv,
  wf_addr_ext (ABExtMap m) -> am_find k m = Some iv -> ab_ext_ok k iv.
Proof. intros m k iv H E. apply wf_abext_iff in H. exact (proj2 H k iv E). Qed.

Lemma gamma_abext_iff : forall m b o,
  gamma_addr_ext (ABExtMap m) b o <-> opt_gamma_ii_ext (am_find b m) o.
Proof.
  intros m b o. simpl. destruct (am_find b m) as [iv |]; simpl.
  - split; [intros [iv' [E H]]; inversion E; subst; exact H | intros H; exists iv; auto].
  - split; [intros [iv' [E _]]; discriminate | contradiction].
Qed.

Lemma gamma_abext_in : forall m b o,
  wf_addr_ext (ABExtMap m) -> gamma_addr_ext (ABExtMap m) b o ->
  exists iv, am_find b m = Some iv /\ In (b, iv) m /\ gamma_ival_in_ext iv o /\ ab_ext_ok b iv.
Proof.
  intros m b o Ha [iv [E G]]. exists iv. split; [exact E |].
  split; [apply (am_find_In _ b iv m (proj1 Ha)); exact E |].
  split; [exact G | exact (wf_abext_find m b iv Ha E)].
Qed.

Definition afm_ext {A : Type} (g : Z -> A -> ival_in_ext) (m : list (Z * A))
  : list (Z * ival_in_ext) :=
  am_filter_map (fun k v => ii_ext_nonbot (g k v)) m.

Lemma afm_ext_wf : forall A (g : Z -> A -> ival_in_ext) (m : list (Z * A)),
  sorted_keys m ->
  (forall k v, am_find k m = Some v -> 0 <= k /\ wf_ival_in_ext (g k v)) ->
  wf_addr_ext (ABExtMap (afm_ext g m)).
Proof.
  intros A g m S H. apply wf_abext_iff. split; [apply am_filter_map_sorted; exact S |].
  intros k iv Hf. unfold afm_ext in Hf. rewrite am_find_filter_map in Hf by exact S.
  destruct (am_find k m) as [v |] eqn:E; [| discriminate].
  apply ii_ext_nonbot_some in Hf. destruct Hf as [Hiv Hn]. subst iv.
  destruct (H k v E) as [Hk Hw]. split; [exact Hk | split; [exact Hw | exact Hn]].
Qed.

Lemma afm_ext_gamma : forall A (g : Z -> A -> ival_in_ext) (m : list (Z * A)) b o,
  sorted_keys m ->
  (gamma_addr_ext (ABExtMap (afm_ext g m)) b o <->
   exists v, am_find b m = Some v /\ gamma_ival_in_ext (g b v) o).
Proof.
  intros A g m b o S. rewrite gamma_abext_iff. unfold afm_ext.
  rewrite am_find_filter_map by exact S.
  destruct (am_find b m) as [v |].
  - rewrite ii_ext_nonbot_gamma. split.
    + intros H. exists v. split; [reflexivity | exact H].
    + intros [v' [E H]]. inversion E; subst. exact H.
  - split; [intros H; exact (False_ind _ H) | intros [v' [E _]]; discriminate].
Qed.

Theorem addr_to_ext_wf : forall a, wf_addr a -> wf_addr_ext (addr_to_ext a).
Proof.
  intros [bs org | m] Ha; cbn [addr_to_ext]; [exact Ha |].
  pose proof (proj1 Ha) as S. apply wf_abext_iff.
  split; [apply am_map_sorted; exact S |].
  intros k iv Hf. rewrite am_find_map in Hf by exact S.
  destruct (am_find k m) as [iv0 |] eqn:E; [| discriminate].
  inversion Hf; subst iv.
  destruct (wf_abmap_find m k iv0 Ha E) as (Hk & Hw & Hn).
  split; [exact Hk | split; [apply ival_in_to_ext_wf; exact Hw |]].
  destruct iv0; [contradiction | reflexivity].
Qed.

Theorem addr_to_ext_gamma : forall a b o,
  wf_addr a -> (gamma_addr_ext (addr_to_ext a) b o <-> gamma_addr a b o).
Proof.
  intros [bs org | m] b o Ha; cbn [addr_to_ext]; [reflexivity |].
  pose proof (proj1 Ha) as S.
  rewrite gamma_abext_iff, gamma_abmap_iff, am_find_map by exact S.
  destruct (am_find b m) as [iv |]; simpl; [apply ival_in_to_ext_gamma | reflexivity].
Qed.

Theorem loc_to_ext_wf : forall l, wf_loc l -> wf_loc_ext (loc_to_ext l).
Proof.
  intros [a sz] [Ha Hs]. split; [apply addr_to_ext_wf; exact Ha | exact Hs].
Qed.

Theorem loc_to_ext_gamma : forall l b o,
  wf_loc l -> (gamma_loc_ext (loc_to_ext l) b o <-> gamma_loc l b o).
Proof.
  intros [a sz] b o [Ha _]. apply addr_to_ext_gamma. exact Ha.
Qed.

(** ========================================================================= *)
(** Section 3: Extended [Addresses.Bits] helpers                              *)
(** ========================================================================= *)

Definition ab_filter_base_ext (f : base_id -> bool) (a : addr_bits_ext) : addr_bits_ext :=
  match a with
  | ABExtTop CvalTypes.BSTop _ => a
  | ABExtTop (CvalTypes.BSFin l) o => ABExtTop (CvalTypes.BSFin (ls_filter f l)) o
  | ABExtMap m => ABExtMap (am_filter (fun k _ => f k) m)
  end.

Lemma ab_filter_base_ext_wf : forall f a,
  wf_addr_ext a -> wf_addr_ext (ab_filter_base_ext f a).
Proof.
  intros f [[| l] org | m] Ha; cbn [ab_filter_base_ext]; [exact Ha | |].
  - apply wf_bs_fin_iff in Ha. destruct Ha as [S P]. apply wf_bs_fin_iff.
    split; [apply ls_filter_sorted; exact S |].
    intros b Hb. apply ls_filter_in in Hb; [apply P; exact (proj2 Hb) | exact S].
  - pose proof (proj1 Ha) as S. apply wf_abext_iff.
    split; [apply am_filter_sorted; exact S |].
    intros k iv Hf. rewrite am_find_filter in Hf by exact S.
    destruct (am_find k m) as [v |] eqn:E; [| discriminate].
    destruct (f k); [| discriminate]. inversion Hf; subst.
    exact (wf_abext_find m k iv Ha E).
Qed.

Lemma ab_filter_base_ext_exact : forall f a b o,
  wf_addr_ext a ->
  (match a with ABExtTop CvalTypes.BSTop _ => False | _ => True end) ->
  (gamma_addr_ext (ab_filter_base_ext f a) b o <-> f b = true /\ gamma_addr_ext a b o).
Proof.
  intros f [[| l] org | m] b o Ha Hn; [contradiction | |].
  - apply wf_bs_fin_iff in Ha. simpl. apply ls_filter_in. exact (proj1 Ha).
  - pose proof (proj1 Ha) as S. cbn [ab_filter_base_ext].
    rewrite !gamma_abext_iff, am_find_filter by exact S.
    destruct (am_find b m) as [iv |]; simpl.
    + destruct (f b); simpl;
        [split; [intros H; split; [reflexivity | exact H] | intros [_ H]; exact H]
        | split; [contradiction | intros [H _]; discriminate]].
    + split; [contradiction | intros [_ H]; exact H].
Qed.

Definition ab_cardinal_zero_or_one_ext (env : model_env) (a : addr_bits_ext) : bool :=
  match a with
  | ABExtTop _ _ => false
  | ABExtMap [] => true
  | ABExtMap [(b, iv)] => negb (bi_is_weak (env b)) && ii_ext_card01 iv
  | ABExtMap _ => false
  end.

Lemma ab_cardinal_zero_or_one_ext_sound : forall env a b1 o1 b2 o2,
  ab_cardinal_zero_or_one_ext env a = true ->
  gamma_addr_ext a b1 o1 -> gamma_addr_ext a b2 o2 ->
  b1 = b2 /\ o1 = o2 /\ bi_is_weak (env b1) = false.
Proof.
  intros env [bs org | [| [b iv] [| kv r]]] b1 o1 b2 o2 H G1 G2;
    simpl in H; try discriminate.
  - destruct G1 as [x [E _]]. discriminate.
  - apply andb_true_iff in H. destruct H as [Hw Hc]. apply negb_true_iff in Hw.
    apply gamma_abext_iff in G1. apply gamma_abext_iff in G2. cbn [am_find] in G1, G2.
    destruct (Z.eqb_spec b b1) as [E1 | E1];
      [| destruct (b1 <? b); exact (False_ind _ G1)].
    destruct (Z.eqb_spec b b2) as [E2 | E2];
      [| destruct (b2 <? b); exact (False_ind _ G2)].
    subst b1 b2. simpl in G1, G2.
    split; [reflexivity | split; [exact (ii_ext_card01_spec iv o1 o2 Hc G1 G2) | exact Hw]].
Qed.

Definition ab_intersects_ext (a1 a2 : addr_bits_ext) : bool :=
  match a1, a2 with
  | ABExtTop bs1 _, ABExtTop bs2 _ => bs_intersects bs1 bs2
  | ABExtTop bs _, ABExtMap m | ABExtMap m, ABExtTop bs _ =>
      existsb (fun kv => bs_memb (fst kv) bs) m
  | ABExtMap m1, ABExtMap m2 =>
      existsb (fun kv => match am_find (fst kv) m2 with Some _ => true | None => false end) m1
  end.

Lemma ab_intersects_ext_sound : forall a1 a2 b o1 o2,
  wf_addr_ext a1 -> wf_addr_ext a2 ->
  gamma_addr_ext a1 b o1 -> gamma_addr_ext a2 b o2 ->
  ab_intersects_ext a1 a2 = true.
Proof.
  intros [bs1 org1 | m1] [bs2 org2 | m2] b o1 o2 H1 H2 G1 G2; cbn [ab_intersects_ext].
  - apply (bs_intersects_sound bs1 bs2 b G1 G2).
  - destruct (gamma_abext_in m2 b o2 H2 G2) as (iv & _ & Hin & _).
    apply existsb_exists. exists (b, iv). split; [exact Hin | apply bs_memb_spec; exact G1].
  - destruct (gamma_abext_in m1 b o1 H1 G1) as (iv & _ & Hin & _).
    apply existsb_exists. exists (b, iv). split; [exact Hin | apply bs_memb_spec; exact G2].
  - destruct (gamma_abext_in m1 b o1 H1 G1) as (iv1 & _ & Hin1 & _).
    destruct G2 as [iv2 [E2 _]].
    apply existsb_exists. exists (b, iv1). split; [exact Hin1 |]. cbn [fst]. rewrite E2. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: Extended [Locations] operations (10 core operations)           *)
(** ========================================================================= *)

(** 1. [loc_is_valid_ext] *)
Definition loc_is_valid_ext (env : model_env) (ak : access_kind) (l : location_ext) : bool :=
  match loc_ext_size l with
  | STop => false
  | SValue n =>
      match loc_ext_addr l with
      | ABExtTop _ _ => false
      | ABExtMap m => forallb (fun kv => is_valid_offset_ext env ak n (fst kv) (snd kv)) m
      end
  end.

Theorem loc_is_valid_ext_sound : forall env ak l n b o,
  wf_loc_ext l -> loc_is_valid_ext env ak l = true -> loc_ext_size l = SValue n ->
  gamma_loc_ext l b o -> surely_valid env ak n b o.
Proof.
  intros env ak [a sz] n b o [Ha _] H Hs G. cbn [loc_ext_size loc_ext_addr] in *. subst sz.
  unfold gamma_loc_ext in G. cbn [loc_ext_addr] in G. unfold loc_is_valid_ext in H.
  cbn [loc_ext_size loc_ext_addr] in H.
  destruct a as [bs org | m]; [discriminate |].
  destruct (gamma_abext_in m b o Ha G) as (iv & _ & Hi & Gi & _).
  rewrite forallb_forall in H. exact (is_valid_offset_ext_spec env ak n b iv o (H _ Hi) Gi).
Qed.

(** 2. [loc_valid_part_ext] *)
Definition vp_ival_ext (env : model_env) (ak : access_kind) (bitfield : bool) (n : Z)
  (b : base_id) (iv : ival_in_ext) : ival_in_ext :=
  ii_ext_narrow_ival iv (valid_offset env bitfield ak n b).

Lemma vp_ival_ext_wf : forall env ak bf n b iv,
  wf_ival_in_ext iv -> wf_ival_in_ext (vp_ival_ext env ak bf n b iv).
Proof.
  intros. apply ii_ext_narrow_ival_wf; [assumption | apply valid_offset_wf].
Qed.

Definition loc_valid_part_ext (env : model_env) (ak : access_kind) (bitfield : bool)
  (l : location_ext) : location_ext :=
  let n := proj_size (loc_ext_size l) in
  let a :=
    match loc_ext_addr l with
    | ABExtTop CvalTypes.BSTop _ => loc_ext_addr l
    | ABExtTop (CvalTypes.BSFin s) _ =>
        ABExtMap (afm_ext (fun b (_ : unit) => vp_ival_ext env ak bitfield n b ii_ext_top) (tag s))
    | ABExtMap m => ABExtMap (afm_ext (fun b iv => vp_ival_ext env ak bitfield n b iv) m)
    end in
  mk_loc_ext a (loc_ext_size l).

Theorem loc_valid_part_ext_wf : forall env ak bf l,
  wf_loc_ext l -> wf_loc_ext (loc_valid_part_ext env ak bf l).
Proof.
  intros env ak bf [a sz] [Ha Hs]. unfold loc_valid_part_ext. cbn [loc_ext_addr loc_ext_size] in *.
  split; [| exact Hs]. cbn [loc_ext_addr].
  destruct a as [[| s] org | m]; [exact Ha | |].
  - apply afm_ext_wf; [apply tag_sorted_wf; exact Ha |].
    intros k v E. split; [exact (tag_ok s k v Ha E) | apply vp_ival_ext_wf; exact ii_ext_top_wf].
  - apply afm_ext_wf; [exact (proj1 Ha) |].
    intros k v E. destruct (wf_abext_find m k v Ha E) as (Hk & Hw & _).
    split; [exact Hk | apply vp_ival_ext_wf; exact Hw].
Qed.

Theorem loc_valid_part_ext_reduce : forall env ak bf l b o,
  wf_loc_ext l -> gamma_loc_ext (loc_valid_part_ext env ak bf l) b o -> gamma_loc_ext l b o.
Proof.
  intros env ak bf [a sz] b o [Ha _] G. unfold loc_valid_part_ext, gamma_loc_ext in *.
  cbn [loc_ext_addr loc_ext_size] in *.
  destruct a as [[| s] org | m]; [exact G | |].
  - apply afm_ext_gamma in G; [| apply tag_sorted_wf; exact Ha].
    destruct G as [v [E _]]. simpl. apply (tag_mem s b Ha). exists v. exact E.
  - apply afm_ext_gamma in G; [| exact (proj1 Ha)].
    destruct G as [iv [E G]]. exists iv. split; [exact E |].
    destruct (wf_abext_find m b iv Ha E) as (_ & Hw & _).
    exact (ii_ext_narrow_ival_reduce_l iv _ o Hw (valid_offset_wf _ _ _ _ _) G).
Qed.

Theorem loc_valid_part_ext_sound : forall env ak bf l b o,
  wf_loc_ext l -> gamma_loc_ext l b o ->
  possibly_valid env ak (proj_size (loc_ext_size l)) b o ->
  (bf = false -> o mod 8 = 0) ->
  gamma_loc_ext (loc_valid_part_ext env ak bf l) b o.
Proof.
  intros env ak bf [a sz] b o [Ha _] G Hp H8. unfold loc_valid_part_ext, gamma_loc_ext in *.
  cbn [loc_ext_addr loc_ext_size] in *.
  pose proof (possibly_valid_bitfield env bf ak (proj_size sz) b o Hp H8) as Gv.
  destruct a as [[| s] org | m]; [exact G | |].
  - apply afm_ext_gamma; [apply tag_sorted_wf; exact Ha |].
    apply (tag_mem s b Ha) in G. destruct G as [v E]. exists v. split; [exact E |].
    apply ii_ext_narrow_ival_sound;
      [exact ii_ext_top_wf | apply valid_offset_wf | apply ii_ext_top_gamma | exact Gv].
  - apply afm_ext_gamma; [exact (proj1 Ha) |].
    destruct G as [iv [E G]]. exists iv. split; [exact E |].
    destruct (wf_abext_find m b iv Ha E) as (_ & Hw & _).
    apply ii_ext_narrow_ival_sound; [exact Hw | apply valid_offset_wf | exact G | exact Gv].
Qed.

(** 3. [loc_cardinal_zero_or_one_ext] *)
Definition loc_cardinal_zero_or_one_ext (env : model_env) (l : location_ext) : bool :=
  match loc_ext_size l with
  | STop => false
  | SValue _ => ab_cardinal_zero_or_one_ext env (loc_ext_addr l)
  end.

Theorem loc_cardinal_zero_or_one_ext_sound : forall env l b1 o1 b2 o2,
  loc_cardinal_zero_or_one_ext env l = true ->
  gamma_loc_ext l b1 o1 -> gamma_loc_ext l b2 o2 ->
  b1 = b2 /\ o1 = o2 /\ bi_is_weak (env b1) = false.
Proof.
  intros env [a [n |]] b1 o1 b2 o2 H G1 G2; cbn in H; [| discriminate].
  exact (ab_cardinal_zero_or_one_ext_sound env a b1 o1 b2 o2 H G1 G2).
Qed.

(** 4. [loc_valid_cardinal_zero_or_one_ext] *)
Definition loc_valid_cardinal_zero_or_one_ext (env : model_env) (for_writing : bool)
  (l : location_ext) : bool :=
  match loc_ext_addr l with
  | ABExtMap [] => true
  | ABExtTop _ _ => false
  | ABExtMap m =>
      match loc_ext_size l with
      | STop => false
      | SValue n =>
          let ak := if for_writing then AKWrite else AKRead in
          forallb (fun kv =>
                     negb (bi_is_weak (env (fst kv))) &&
                     (ii_ext_is_bottom (vp_ival_ext env ak true n (fst kv) (snd kv)) ||
                      ii_ext_card01 (vp_ival_ext env ak true n (fst kv) (snd kv)))) m &&
          Nat.leb (length (filter (fun kv =>
                     negb (ii_ext_is_bottom (vp_ival_ext env ak true n (fst kv) (snd kv)))) m)) 1
      end
  end.

Theorem loc_valid_cardinal_zero_or_one_ext_sound : forall env for_writing l n b1 o1 b2 o2,
  wf_loc_ext l -> loc_valid_cardinal_zero_or_one_ext env for_writing l = true ->
  loc_ext_size l = SValue n ->
  gamma_loc_ext l b1 o1 -> possibly_valid env (if for_writing then AKWrite else AKRead) n b1 o1 ->
  gamma_loc_ext l b2 o2 -> possibly_valid env (if for_writing then AKWrite else AKRead) n b2 o2 ->
  b1 = b2 /\ o1 = o2 /\ bi_is_weak (env b1) = false.
Proof.
  intros env fw [a sz] n b1 o1 b2 o2 [Ha _] H Hs G1 P1 G2 P2.
  unfold loc_valid_cardinal_zero_or_one_ext, gamma_loc_ext in *. cbn [loc_ext_addr loc_ext_size] in *.
  subst sz. set (ak := if fw then AKWrite else AKRead) in *.
  destruct a as [bs org | [| kv r]]; [discriminate | destruct G1 as [x [E _]]; discriminate |].
  set (m := kv :: r) in *.
  apply andb_true_iff in H. destruct H as [Hall Hlen]. apply Nat.leb_le in Hlen.
  destruct (gamma_abext_in m b1 o1 Ha G1) as (iv1 & _ & I1 & Gi1 & _ & W1 & _).
  destruct (gamma_abext_in m b2 o2 Ha G2) as (iv2 & _ & I2 & Gi2 & _ & W2 & _).
  assert (V1 : gamma_ival_in_ext (vp_ival_ext env ak true n b1 iv1) o1)
    by (apply ii_ext_narrow_ival_sound; [exact W1 | apply valid_offset_wf | exact Gi1 | exact P1]).
  assert (V2 : gamma_ival_in_ext (vp_ival_ext env ak true n b2 iv2) o2)
    by (apply ii_ext_narrow_ival_sound; [exact W2 | apply valid_offset_wf | exact Gi2 | exact P2]).
  assert (F1 : In (b1, iv1) (filter (fun kv =>
            negb (ii_ext_is_bottom (vp_ival_ext env ak true n (fst kv) (snd kv)))) m)).
  { apply filter_In. split; [exact I1 |]. simpl.
    destruct (ii_ext_is_bottom (vp_ival_ext env ak true n b1 iv1)) eqn:Eb; [| reflexivity].
    exfalso. exact (ii_ext_is_bottom_spec _ Eb o1 V1). }
  assert (F2 : In (b2, iv2) (filter (fun kv =>
            negb (ii_ext_is_bottom (vp_ival_ext env ak true n (fst kv) (snd kv)))) m)).
  { apply filter_In. split; [exact I2 |]. simpl.
    destruct (ii_ext_is_bottom (vp_ival_ext env ak true n b2 iv2)) eqn:Eb; [| reflexivity].
    exfalso. exact (ii_ext_is_bottom_spec _ Eb o2 V2). }
  pose proof (in_len_le1 _ _ _ _ F1 F2 Hlen) as Eq. inversion Eq; subst b2 iv2.
  rewrite forallb_forall in Hall. specialize (Hall _ I1). simpl in Hall.
  apply andb_true_iff in Hall. destruct Hall as [Hw Hc]. apply negb_true_iff in Hw.
  split; [reflexivity | split; [| exact Hw]].
  apply orb_true_iff in Hc. destruct Hc as [Hc | Hc].
  - exfalso. exact (ii_ext_is_bottom_spec _ Hc o1 V1).
  - exact (ii_ext_card01_spec _ o1 o2 Hc V1 V2).
Qed.

(** 5. [loc_filter_base_ext] *)
Definition loc_filter_base_ext (f : base_id -> bool) (l : location_ext) : location_ext :=
  mk_loc_ext (ab_filter_base_ext f (loc_ext_addr l)) (loc_ext_size l).

Theorem loc_filter_base_ext_wf : forall f l,
  wf_loc_ext l -> wf_loc_ext (loc_filter_base_ext f l).
Proof.
  intros f l [Ha Hs]. split; [apply ab_filter_base_ext_wf; exact Ha | exact Hs].
Qed.

Theorem loc_filter_base_ext_sound : forall f l b o,
  wf_loc_ext l -> f b = true -> gamma_loc_ext l b o ->
  gamma_loc_ext (loc_filter_base_ext f l) b o.
Proof.
  intros f [[bs org | m] sz] b o [Ha _] Hf G; cbn [loc_filter_base_ext gamma_loc_ext loc_ext_addr] in *.
  - destruct bs as [| l]; [exact G |].
    apply (proj2 (ab_filter_base_ext_exact f (ABExtTop (CvalTypes.BSFin l) org) b o Ha I)).
    split; assumption.
  - apply (proj2 (ab_filter_base_ext_exact f (ABExtMap m) b o Ha I)). split; assumption.
Qed.

Theorem loc_filter_base_ext_reduce : forall f l b o,
  wf_loc_ext l -> gamma_loc_ext (loc_filter_base_ext f l) b o -> gamma_loc_ext l b o.
Proof.
  intros f [[bs org | m] sz] b o [Ha _] G; cbn [loc_filter_base_ext gamma_loc_ext loc_ext_addr] in *.
  - destruct bs as [| l]; [exact G |].
    exact (proj2 (proj1 (ab_filter_base_ext_exact f (ABExtTop (CvalTypes.BSFin l) org) b o Ha I) G)).
  - exact (proj2 (proj1 (ab_filter_base_ext_exact f (ABExtMap m) b o Ha I) G)).
Qed.

(** 6. [loc_overlaps_ext] *)
Definition loc_overlaps_ext (partial : bool) (l1 l2 : location_ext) : bool :=
  match loc_ext_size l1, loc_ext_size l2 with
  | SValue n1, SValue n2 =>
      let size := Z.max n1 n2 in
      let strict := partial && Z.eqb n1 n2 in
      match loc_ext_addr l1, loc_ext_addr l2 with
      | ABExtMap m1, ABExtMap m2 =>
          existsb (fun kv => match am_find (fst kv) m2 with
                             | Some iv2 => diff_may_be_small_ext (snd kv) iv2 size strict
                             | None => false
                             end) m1
      | a1, a2 => ab_intersects_ext a1 a2
      end
  | _, _ => true
  end.

Theorem loc_overlaps_ext_sound : forall partial l1 l2 b o1 o2,
  wf_loc_ext l1 -> wf_loc_ext l2 -> gamma_loc_ext l1 b o1 -> gamma_loc_ext l2 b o2 ->
  (forall n1 n2, loc_ext_size l1 = SValue n1 -> loc_ext_size l2 = SValue n2 ->
     (exists k, o1 <= k < o1 + n1 /\ o2 <= k < o2 + n2) /\
     (partial = true -> o1 <> o2 \/ n1 <> n2)) ->
  loc_overlaps_ext partial l1 l2 = true.
Proof.
  intros partial [a1 sz1] [a2 sz2] b o1 o2 [H1 _] [H2 _] G1 G2 H.
  unfold loc_overlaps_ext, gamma_loc_ext in *. cbn [loc_ext_addr loc_ext_size] in *.
  destruct sz1 as [n1 |]; destruct sz2 as [n2 |]; try reflexivity.
  destruct (H n1 n2 eq_refl eq_refl) as [[k [K1 K2]] P].
  destruct a1 as [s1 org1 | m1]; destruct a2 as [s2 org2 | m2];
    try exact (ab_intersects_ext_sound _ _ b o1 o2 H1 H2 G1 G2).
  destruct (gamma_abext_in m1 b o1 H1 G1) as (iv1 & _ & I1 & Gi1 & _).
  destruct G2 as [iv2 [E2 Gi2]].
  apply existsb_exists. exists (b, iv1). split; [exact I1 |]. cbn [fst snd]. rewrite E2.
  apply diff_may_be_small_ext_sound with (o1 := o1) (o2 := o2); try assumption; try lia.
  intros Hst. apply andb_true_iff in Hst. destruct Hst as [Hp Hn]. apply Z.eqb_eq in Hn.
  destruct (P Hp) as [Hne | Hne]; [exact Hne | contradiction].
Qed.

(** Bit-interval helper parameterized by dynamic [plevel]. *)
Definition bits_of_ext (plevel : Z) (sz : size_or_top) (iv : ival_in_ext) : int_intervals :=
  match sz with
  | STop => if ii_ext_is_bottom iv then IItvBot else IItvTop
  | SValue n => itv_from_ival_size_ext plevel iv n
  end.

Lemma bits_of_ext_wf : forall plevel sz iv,
  wf_ival_in_ext iv -> wf_itvs (bits_of_ext plevel sz iv).
Proof.
  intros plevel [n |] iv Hw; cbn [bits_of_ext].
  - apply itv_from_ival_size_ext_wf. exact Hw.
  - destruct (ii_ext_is_bottom iv); exact I.
Qed.

Lemma bits_of_ext_sound : forall plevel sz iv o k,
  wf_ival_in_ext iv -> gamma_ival_in_ext iv o ->
  (match sz with SValue n => 0 <= k < n | STop => True end) ->
  gamma_itvs (bits_of_ext plevel sz iv) (o + k).
Proof.
  intros plevel [n |] iv o k Hw G Hk; cbn [bits_of_ext].
  - apply (itv_from_ival_size_ext_sound plevel iv n o (o + k) Hw G). lia.
  - destruct (ii_ext_is_bottom iv) eqn:Eb; [exfalso; exact (ii_ext_is_bottom_spec iv Eb o G) | exact I].
Qed.

(** 7. [loc_enumerate_bits_ext] *)
Definition loc_enumerate_bits_ext (plevel : Z) (l : location_ext) : zone :=
  match loc_ext_addr l with
  | ABExtTop CvalTypes.BSTop _ => z_top
  | ABExtTop (CvalTypes.BSFin s) _ =>
      ZMap (zfm (fun _ (_ : unit) => bits_of_ext plevel (loc_ext_size l) ii_ext_top) (tag s))
  | ABExtMap m => ZMap (zfm (fun _ iv => bits_of_ext plevel (loc_ext_size l) iv) m)
  end.

Theorem loc_enumerate_bits_ext_wf : forall plevel l,
  wf_loc_ext l -> wf_zone (loc_enumerate_bits_ext plevel l).
Proof.
  intros plevel [a sz] [Ha _]. unfold loc_enumerate_bits_ext. cbn [loc_ext_addr loc_ext_size] in *.
  destruct a as [[| s] org | m]; [exact z_top_wf | |].
  - apply zfm_wf; [apply tag_sorted_wf; exact Ha |].
    intros k v E. split; [exact (tag_ok s k v Ha E) | apply bits_of_ext_wf; exact ii_ext_top_wf].
  - apply zfm_wf; [exact (proj1 Ha) |].
    intros k v E. destruct (wf_abext_find m k v Ha E) as (Hk & Hw & _).
    split; [exact Hk | apply bits_of_ext_wf; exact Hw].
Qed.

Theorem loc_enumerate_bits_ext_sound : forall plevel l b o k,
  wf_loc_ext l -> gamma_loc_ext l b o ->
  (match loc_ext_size l with SValue n => 0 <= k < n | STop => True end) ->
  gamma_zone (loc_enumerate_bits_ext plevel l) b (o + k).
Proof.
  intros plevel [a sz] b o k [Ha _] G Hk. unfold loc_enumerate_bits_ext, gamma_loc_ext in *.
  cbn [loc_ext_addr loc_ext_size] in *.
  destruct a as [[| s] org | m]; [exact G | |].
  - apply zfm_gamma; [apply tag_sorted_wf; exact Ha |].
    apply (tag_mem s b Ha) in G. destruct G as [v E]. exists v. split; [exact E |].
    exact (bits_of_ext_sound plevel sz ii_ext_top o k ii_ext_top_wf (ii_ext_top_gamma o) Hk).
  - apply zfm_gamma; [exact (proj1 Ha) |].
    destruct G as [iv [E G]]. exists iv. split; [exact E |].
    destruct (wf_abext_find m b iv Ha E) as (_ & Hw & _).
    exact (bits_of_ext_sound plevel sz iv o k Hw G Hk).
Qed.

(** 8. [loc_enumerate_bits_under_ext] *)
Definition loc_enumerate_bits_under_ext (plevel : Z) (env : model_env) (l : location_ext) : zone :=
  match loc_ext_size l, loc_ext_addr l with
  | SValue n, ABExtMap m =>
      ZMap (zfm (fun b iv => if bi_is_weak (env b) then IItvBot
                             else itv_from_ival_size_under_ext plevel iv n) m)
  | _, _ => z_bottom
  end.

Theorem loc_enumerate_bits_under_ext_wf : forall plevel env l,
  wf_loc_ext l -> wf_zone (loc_enumerate_bits_under_ext plevel env l).
Proof.
  intros plevel env [a [n |]] [Ha _]; unfold loc_enumerate_bits_under_ext;
    cbn [loc_ext_addr loc_ext_size] in *; [| exact z_bottom_wf].
  destruct a as [bs org | m]; [exact z_bottom_wf |].
  apply zfm_wf; [exact (proj1 Ha) |].
  intros k v E. destruct (wf_abext_find m k v Ha E) as (Hk & Hw & _).
  split; [exact Hk |]. destruct (bi_is_weak (env k)); [exact I |].
  apply itv_from_ival_size_under_ext_wf. exact Hw.
Qed.

Theorem loc_enumerate_bits_under_ext_sound : forall plevel env l b p,
  wf_loc_ext l -> gamma_zone (loc_enumerate_bits_under_ext plevel env l) b p ->
  exists n, loc_ext_size l = SValue n /\ bi_is_weak (env b) = false /\
            exists o, gamma_loc_ext l b o /\ o <= p < o + n.
Proof.
  intros plevel env [a [n |]] b p [Ha _] G; unfold loc_enumerate_bits_under_ext, gamma_loc_ext in *;
    cbn [loc_ext_addr loc_ext_size] in *; [| exact (False_ind _ (z_bottom_empty b p G))].
  destruct a as [bs org | m]; [exact (False_ind _ (z_bottom_empty b p G)) |].
  apply zfm_gamma in G; [| exact (proj1 Ha)]. destruct G as [iv [E G]].
  exists n. split; [reflexivity |].
  destruct (bi_is_weak (env b)) eqn:Ew; [exact (False_ind _ G) |].
  split; [reflexivity |].
  destruct (wf_abext_find m b iv Ha E) as (_ & Hw & _).
  destruct (itv_from_ival_size_under_ext_sound plevel iv n p Hw G) as [o [Go Hp]].
  exists o. split; [exists iv; split; assumption | exact Hp].
Qed.

(** 9. [loc_enumerate_valid_bits_ext] *)
Definition loc_enumerate_valid_bits_ext (plevel : Z) (env : model_env) (ak : access_kind)
  (l : location_ext) : zone :=
  let n := proj_size (loc_ext_size l) in
  match loc_ext_addr l with
  | ABExtTop CvalTypes.BSTop _ => z_top
  | ABExtTop (CvalTypes.BSFin s) _ =>
      ZMap (zfm (fun b (_ : unit) =>
                   bits_of_ext plevel (loc_ext_size l) (vp_ival_ext env ak true n b ii_ext_top))
                (tag s))
  | ABExtMap m =>
      ZMap (zfm (fun b iv =>
                   bits_of_ext plevel (loc_ext_size l) (vp_ival_ext env ak true n b iv)) m)
  end.

Theorem loc_enumerate_valid_bits_ext_wf : forall plevel env ak l,
  wf_loc_ext l -> wf_zone (loc_enumerate_valid_bits_ext plevel env ak l).
Proof.
  intros plevel env ak [a sz] [Ha _]. unfold loc_enumerate_valid_bits_ext.
  cbn [loc_ext_addr loc_ext_size] in *.
  destruct a as [[| s] org | m]; [exact z_top_wf | |].
  - apply zfm_wf; [apply tag_sorted_wf; exact Ha |].
    intros k v E. split; [exact (tag_ok s k v Ha E) |].
    apply bits_of_ext_wf. apply vp_ival_ext_wf. exact ii_ext_top_wf.
  - apply zfm_wf; [exact (proj1 Ha) |].
    intros k v E. destruct (wf_abext_find m k v Ha E) as (Hk & Hw & _).
    split; [exact Hk | apply bits_of_ext_wf; apply vp_ival_ext_wf; exact Hw].
Qed.

Theorem loc_enumerate_valid_bits_ext_sound : forall plevel env ak l b o k,
  wf_loc_ext l -> gamma_loc_ext l b o ->
  possibly_valid env ak (proj_size (loc_ext_size l)) b o ->
  (match loc_ext_size l with SValue n => 0 <= k < n | STop => True end) ->
  gamma_zone (loc_enumerate_valid_bits_ext plevel env ak l) b (o + k).
Proof.
  intros plevel env ak [a sz] b o k [Ha _] G Hp Hk.
  unfold loc_enumerate_valid_bits_ext, gamma_loc_ext in *. cbn [loc_ext_addr loc_ext_size] in *.
  destruct a as [[| s] org | m]; [exact G | |].
  - apply zfm_gamma; [apply tag_sorted_wf; exact Ha |].
    apply (tag_mem s b Ha) in G. destruct G as [v E]. exists v. split; [exact E |].
    apply bits_of_ext_sound; [apply vp_ival_ext_wf; exact ii_ext_top_wf | | exact Hk].
    apply ii_ext_narrow_ival_sound;
      [exact ii_ext_top_wf | apply valid_offset_wf | apply ii_ext_top_gamma | exact Hp].
  - apply zfm_gamma; [exact (proj1 Ha) |].
    destruct G as [iv [E G]]. exists iv. split; [exact E |].
    destruct (wf_abext_find m b iv Ha E) as (_ & Hw & _).
    apply bits_of_ext_sound; [apply vp_ival_ext_wf; exact Hw | | exact Hk].
    apply ii_ext_narrow_ival_sound; [exact Hw | apply valid_offset_wf | exact G | exact Hp].
Qed.

(** 10. [loc_enumerate_valid_bits_under_ext] *)
Definition loc_enumerate_valid_bits_under_ext (plevel : Z) (env : model_env) (ak : access_kind)
  (l : location_ext) : zone :=
  match loc_ext_size l, loc_ext_addr l with
  | SValue n, ABExtMap m =>
      ZMap (zfm (fun b iv => if bi_is_weak (env b) then IItvBot
                             else itv_from_ival_size_under_ext plevel
                                    (vp_ival_ext env ak true n b iv) n) m)
  | _, _ => z_bottom
  end.

Theorem loc_enumerate_valid_bits_under_ext_wf : forall plevel env ak l,
  wf_loc_ext l -> wf_zone (loc_enumerate_valid_bits_under_ext plevel env ak l).
Proof.
  intros plevel env ak [a [n |]] [Ha _]; unfold loc_enumerate_valid_bits_under_ext;
    cbn [loc_ext_addr loc_ext_size] in *; [| exact z_bottom_wf].
  destruct a as [bs org | m]; [exact z_bottom_wf |].
  apply zfm_wf; [exact (proj1 Ha) |].
  intros k v E. destruct (wf_abext_find m k v Ha E) as (Hk & Hw & _).
  split; [exact Hk |]. destruct (bi_is_weak (env k)); [exact I |].
  apply itv_from_ival_size_under_ext_wf. apply vp_ival_ext_wf. exact Hw.
Qed.

Theorem loc_enumerate_valid_bits_under_ext_sound : forall plevel env ak l b p,
  wf_loc_ext l -> gamma_zone (loc_enumerate_valid_bits_under_ext plevel env ak l) b p ->
  exists n, loc_ext_size l = SValue n /\ bi_is_weak (env b) = false /\
            exists o, gamma_loc_ext l b o /\ possibly_valid env ak n b o /\ o <= p < o + n.
Proof.
  intros plevel env ak [a [n |]] b p [Ha _] G;
    unfold loc_enumerate_valid_bits_under_ext, gamma_loc_ext in *;
    cbn [loc_ext_addr loc_ext_size] in *; [| exact (False_ind _ (z_bottom_empty b p G))].
  destruct a as [bs org | m]; [exact (False_ind _ (z_bottom_empty b p G)) |].
  apply zfm_gamma in G; [| exact (proj1 Ha)]. destruct G as [iv [E G]].
  exists n. split; [reflexivity |].
  destruct (bi_is_weak (env b)) eqn:Ew; [exact (False_ind _ G) |].
  split; [reflexivity |].
  destruct (wf_abext_find m b iv Ha E) as (_ & Hw & _).
  pose proof (vp_ival_ext_wf env ak true n b iv Hw) as Wv.
  destruct (itv_from_ival_size_under_ext_sound plevel _ n p Wv G) as [o [Go Hp]].
  exists o. split; [exists iv; split; [exact E | exact (ii_ext_narrow_ival_reduce_l iv _ o Hw
                                                          (valid_offset_wf _ _ _ _ _) Go)] |].
  split; [| exact Hp].
  exact (ii_ext_narrow_ival_reduce_r1 iv _ o Hw (valid_offset_wf _ _ _ _ _) (valid_offset_modu1 _ _ _ _) Go).
Qed.

(** Exactness theorem: non-periodic [IExtSet] enumeration is exact (under = over)
    and avoids losing precision on gaps such as [{0; 32; 96}]. *)
Theorem loc_enumerate_bits_ext_set_exact : forall plevel b l n p,
  0 <= b -> 0 < n ->
  let loc := mk_loc_ext (ABExtMap [(b, IExtSet l)]) (SValue n) in
  (gamma_zone (loc_enumerate_bits_ext plevel loc) b p <->
   exists o, In o l /\ o <= p < o + n).
Proof.
  intros plevel b l n p Hb Hn loc. unfold loc, loc_enumerate_bits_ext.
  cbn [loc_ext_addr loc_ext_size].
  rewrite zfm_gamma by exact I.
  cbn [am_find]. rewrite Z.eqb_refl.
  split.
  - intros [iv [E G]]. inversion E; subst iv.
    exact (proj1 (proj1 (itv_from_ival_size_ext_set_exact plevel l n p Hn)) G).
  - intros H. exists (IExtSet l). split; [reflexivity |].
    exact (proj2 (proj1 (itv_from_ival_size_ext_set_exact plevel l n p Hn)) H).
Qed.

Theorem loc_enumerate_bits_ext_nonperiodic_precision :
  let loc := mk_loc_ext (ABExtMap [(1, IExtSet [0; 32; 96])]) (SValue 8) in
  loc_enumerate_bits_ext 200 loc = ZMap [(1, IItvList [(0, 7); (32, 39); (96, 103)])] /\
  ~ gamma_zone (loc_enumerate_bits_ext 200 loc) 1 64.
Proof.
  split; [vm_compute; reflexivity |].
  intros [s [Hs Hg]]. vm_compute in Hs. inversion Hs; subst s.
  simpl in Hg. lia.
Qed.
