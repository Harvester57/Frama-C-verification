(** * MemoryZone: verified model of Frama-C [Memory_zone] ([Locations.Zone]).

    Mirrors [Map_lattice.Make_MapSet_Lattice] instantiated with
    [Base.SetLattice] and [Int_Intervals], plus the extra functions of
    [memory_zone.ml].  Zones are the frozen [ModelTypes.zone]:
    - [ZTop bs org]: every bit of every base of [bs];
    - [ZMap m]: sorted map from bases to non-bottom bit-interval sets.

    Bottom is [ZMap []]; top is [ZTop CvalTypes.BSTop 0].  Origins are not
    part of the concretization; binary operations keep the left origin
    (as [CvalueVerified.CvalLattice] does for [Origin.join]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Generic helpers on sorted association maps                     *)
(** ========================================================================= *)

Lemma am_forall_find : forall A (P : Z -> A -> Prop) (m : list (Z * A)),
  sorted_keys m ->
  (Forall (fun kv => P (fst kv) (snd kv)) m <->
   forall k v, am_find k m = Some v -> P k v).
Proof.
  intros A P m Hs. rewrite Forall_forall. split.
  - intros H k v Hf. apply (am_find_In A k v m Hs) in Hf. exact (H (k, v) Hf).
  - intros H [k v] Hin. apply H. apply (am_find_In A k v m Hs). exact Hin.
Qed.

Lemma am_keys_iff : forall A (m : list (Z * A)) k,
  sorted_keys m -> (In k (map fst m) <-> exists v, am_find k m = Some v).
Proof.
  intros A m k Hs. split.
  - intros Hin. destruct (am_find k m) as [v |] eqn:E; [exists v; reflexivity |].
    apply (am_find_none_iff A k m Hs) in E. contradiction.
  - intros [v Hv]. exact (am_find_some_key A k v m Hs Hv).
Qed.

Lemma existsb_eqb_iff : forall b l, existsb (Z.eqb b) l = true <-> In b l.
Proof.
  intros b l. rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply Z.eqb_eq in Heq. subst x. exact Hin.
  - intros Hin. exists b. split; [exact Hin | apply Z.eqb_refl].
Qed.

Lemma existsb_eqb_false : forall b l, existsb (Z.eqb b) l = false <-> ~ In b l.
Proof.
  intros b l. rewrite <- existsb_eqb_iff. destruct (existsb (Z.eqb b) l); split;
    intros H; [discriminate | exfalso; apply H; reflexivity | intros H'; discriminate
              | reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** Sorted lists of base identifiers, as association maps to [unit]         *)
(** ------------------------------------------------------------------------- *)

Definition tag (l : list Z) : list (Z * unit) := map (fun b => (b, tt)) l.

Lemma tag_keys : forall l, map fst (tag l) = l.
Proof.
  induction l as [| x r IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma tag_sorted : forall l, CvalTypes.sorted_strict l -> sorted_keys (tag l).
Proof. intros l H. unfold sorted_keys. rewrite tag_keys. exact H. Qed.

Lemma unit_keys_iff : forall (M : list (Z * unit)) k,
  sorted_keys M -> (In k (map fst M) <-> am_find k M = Some tt).
Proof.
  intros M k Hs. rewrite (am_keys_iff unit M k Hs). split.
  - intros [[] Hv]. exact Hv.
  - intros H. exists tt. exact H.
Qed.

Lemma tag_find : forall l k,
  CvalTypes.sorted_strict l -> (In k l <-> am_find k (tag l) = Some tt).
Proof.
  intros l k Hs. rewrite <- (unit_keys_iff (tag l) k (tag_sorted l Hs)).
  rewrite tag_keys. tauto.
Qed.

Lemma unit_opt_cases : forall (o : option unit), o = Some tt \/ o = None.
Proof. intros [[] |]; [left | right]; reflexivity. Qed.

Definition ls_union (l1 l2 : list Z) : list Z :=
  map fst (am_merge (fun _ _ _ => Some tt) (fun _ _ => Some tt) (fun _ _ => Some tt)
             (tag l1) (tag l2)).

Definition ls_inter (l1 l2 : list Z) : list Z :=
  map fst (am_merge (fun _ _ _ => Some tt) (fun _ _ => None) (fun _ _ => None)
             (tag l1) (tag l2)).

Definition ls_add (b : Z) (l : list Z) : list Z := map fst (am_add b tt (tag l)).

Definition ls_remove (b : Z) (l : list Z) : list Z := map fst (am_remove b (tag l)).

Definition ls_filter (f : Z -> bool) (l : list Z) : list Z :=
  map fst (am_filter (fun k _ => f k) (tag l)).

Lemma ls_union_sorted : forall l1 l2,
  CvalTypes.sorted_strict l1 -> CvalTypes.sorted_strict l2 ->
  CvalTypes.sorted_strict (ls_union l1 l2).
Proof.
  intros l1 l2 H1 H2. apply am_merge_sorted; apply tag_sorted; assumption.
Qed.

Lemma ls_union_in : forall l1 l2 k,
  CvalTypes.sorted_strict l1 -> CvalTypes.sorted_strict l2 ->
  (In k (ls_union l1 l2) <-> In k l1 \/ In k l2).
Proof.
  intros l1 l2 k H1 H2. unfold ls_union.
  rewrite unit_keys_iff by (apply am_merge_sorted; apply tag_sorted; assumption).
  rewrite am_find_merge by (apply tag_sorted; assumption).
  rewrite (tag_find l1 k H1), (tag_find l2 k H2).
  destruct (unit_opt_cases (am_find k (tag l1))) as [E1 | E1]; rewrite E1;
  destruct (unit_opt_cases (am_find k (tag l2))) as [E2 | E2]; rewrite E2;
  simpl; split; intros; try tauto; try discriminate;
  destruct H as [H | H]; discriminate.
Qed.

Lemma ls_inter_sorted : forall l1 l2,
  CvalTypes.sorted_strict l1 -> CvalTypes.sorted_strict l2 ->
  CvalTypes.sorted_strict (ls_inter l1 l2).
Proof.
  intros l1 l2 H1 H2. apply am_merge_sorted; apply tag_sorted; assumption.
Qed.

Lemma ls_inter_in : forall l1 l2 k,
  CvalTypes.sorted_strict l1 -> CvalTypes.sorted_strict l2 ->
  (In k (ls_inter l1 l2) <-> In k l1 /\ In k l2).
Proof.
  intros l1 l2 k H1 H2. unfold ls_inter.
  rewrite unit_keys_iff by (apply am_merge_sorted; apply tag_sorted; assumption).
  rewrite am_find_merge by (apply tag_sorted; assumption).
  rewrite (tag_find l1 k H1), (tag_find l2 k H2).
  destruct (unit_opt_cases (am_find k (tag l1))) as [E1 | E1]; rewrite E1;
  destruct (unit_opt_cases (am_find k (tag l2))) as [E2 | E2]; rewrite E2;
  simpl; split; intros; try tauto; try discriminate;
  destruct H as [Ha Hb]; discriminate.
Qed.

Lemma ls_add_sorted : forall b l,
  CvalTypes.sorted_strict l -> CvalTypes.sorted_strict (ls_add b l).
Proof. intros b l H. apply am_add_sorted. apply tag_sorted. exact H. Qed.

Lemma ls_add_in : forall b l k,
  CvalTypes.sorted_strict l -> (In k (ls_add b l) <-> k = b \/ In k l).
Proof.
  intros b l k H. unfold ls_add.
  rewrite unit_keys_iff by (apply am_add_sorted; apply tag_sorted; exact H).
  rewrite am_find_add by (apply tag_sorted; exact H).
  rewrite (tag_find l k H).
  destruct (Z.eqb_spec b k) as [E | E].
  - subst. tauto.
  - split; [intros Hf; right; exact Hf |].
    intros [Hk | Hk]; [congruence | exact Hk].
Qed.

Lemma ls_remove_sorted : forall b l,
  CvalTypes.sorted_strict l -> CvalTypes.sorted_strict (ls_remove b l).
Proof. intros b l H. apply am_remove_sorted. apply tag_sorted. exact H. Qed.

Lemma ls_remove_in : forall b l k,
  CvalTypes.sorted_strict l -> (In k (ls_remove b l) <-> k <> b /\ In k l).
Proof.
  intros b l k H. unfold ls_remove.
  rewrite unit_keys_iff by (apply am_remove_sorted; apply tag_sorted; exact H).
  rewrite am_find_remove by (apply tag_sorted; exact H).
  rewrite (tag_find l k H).
  destruct (Z.eqb_spec b k) as [E | E].
  - subst. split; [discriminate | intros [Hk _]; congruence].
  - split; [intros Hf; split; [congruence | exact Hf] | intros [_ Hf]; exact Hf].
Qed.

Lemma ls_filter_sorted : forall f l,
  CvalTypes.sorted_strict l -> CvalTypes.sorted_strict (ls_filter f l).
Proof. intros f l H. apply am_filter_sorted. apply tag_sorted. exact H. Qed.

Lemma ls_filter_in : forall f l k,
  CvalTypes.sorted_strict l -> (In k (ls_filter f l) <-> f k = true /\ In k l).
Proof.
  intros f l k H. unfold ls_filter.
  rewrite unit_keys_iff by (apply am_filter_sorted; apply tag_sorted; exact H).
  rewrite am_find_filter by (apply tag_sorted; exact H).
  rewrite (tag_find l k H).
  destruct (unit_opt_cases (am_find k (tag l))) as [E | E]; rewrite E.
  - destruct (f k); split; intros Hx; try discriminate; try tauto.
    destruct Hx as [Hx _]. discriminate.
  - split; [discriminate | intros [_ Hx]; discriminate].
Qed.

(** ------------------------------------------------------------------------- *)
(** Base sets ([Base.SetLattice])                                           *)
(** ------------------------------------------------------------------------- *)

Lemma wf_bs_fin_iff : forall l,
  wf_bs (CvalTypes.BSFin l) <->
  CvalTypes.sorted_strict l /\ forall b, In b l -> 0 <= b.
Proof.
  intros l. simpl. rewrite Forall_forall. tauto.
Qed.

Lemma bs_mem_nonneg : forall b bs, wf_bs bs -> bs_mem b bs -> 0 <= b.
Proof.
  intros b [| l] Hwf Hm; simpl in *; [exact Hm |].
  apply wf_bs_fin_iff in Hwf. apply (proj2 Hwf). exact Hm.
Qed.

Definition bs_union (s1 s2 : base_set) : base_set :=
  match s1, s2 with
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => CvalTypes.BSFin (ls_union l1 l2)
  | _, _ => CvalTypes.BSTop
  end.

Definition bs_inter (s1 s2 : base_set) : base_set :=
  match s1, s2 with
  | CvalTypes.BSTop, s | s, CvalTypes.BSTop => s
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => CvalTypes.BSFin (ls_inter l1 l2)
  end.

Definition bs_included (s1 s2 : base_set) : bool :=
  match s1, s2 with
  | _, CvalTypes.BSTop => true
  | CvalTypes.BSTop, CvalTypes.BSFin _ => false
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => forallb (fun b => existsb (Z.eqb b) l2) l1
  end.

Definition bs_intersects (s1 s2 : base_set) : bool :=
  match s1, s2 with
  | CvalTypes.BSTop, _ | _, CvalTypes.BSTop => true
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => existsb (fun b => existsb (Z.eqb b) l2) l1
  end.

Lemma bs_union_wf : forall s1 s2, wf_bs s1 -> wf_bs s2 -> wf_bs (bs_union s1 s2).
Proof.
  intros [| l1] [| l2] H1 H2; simpl; try exact I.
  apply wf_bs_fin_iff in H1. apply wf_bs_fin_iff in H2. apply wf_bs_fin_iff.
  destruct H1 as [S1 P1]. destruct H2 as [S2 P2].
  split; [apply ls_union_sorted; assumption |].
  intros b Hb. apply ls_union_in in Hb; [| assumption | assumption].
  destruct Hb as [Hb | Hb]; [apply P1 | apply P2]; exact Hb.
Qed.

Lemma bs_union_mem : forall s1 s2 b, wf_bs s1 -> wf_bs s2 ->
  (bs_mem b (bs_union s1 s2) <-> bs_mem b s1 \/ bs_mem b s2).
Proof.
  intros [| l1] [| l2] b H1 H2; simpl.
  - tauto.
  - split; [tauto |]. intros [Hb | Hb]; [exact Hb | apply (bs_mem_nonneg b _ H2 Hb)].
  - split; [tauto |]. intros [Hb | Hb]; [apply (bs_mem_nonneg b _ H1 Hb) | exact Hb].
  - apply wf_bs_fin_iff in H1. apply wf_bs_fin_iff in H2.
    apply ls_union_in; [exact (proj1 H1) | exact (proj1 H2)].
Qed.

Lemma bs_inter_wf : forall s1 s2, wf_bs s1 -> wf_bs s2 -> wf_bs (bs_inter s1 s2).
Proof.
  intros [| l1] [| l2] H1 H2; simpl; try assumption.
  apply wf_bs_fin_iff in H1. apply wf_bs_fin_iff in H2. apply wf_bs_fin_iff.
  destruct H1 as [S1 P1]. destruct H2 as [S2 P2].
  split; [apply ls_inter_sorted; assumption |].
  intros b Hb. apply ls_inter_in in Hb; [| assumption | assumption].
  apply P1. exact (proj1 Hb).
Qed.

Lemma bs_inter_mem : forall s1 s2 b, wf_bs s1 -> wf_bs s2 ->
  bs_mem b s1 -> bs_mem b s2 -> bs_mem b (bs_inter s1 s2).
Proof.
  intros [| l1] [| l2] b H1 H2 Hb1 Hb2; simpl in *; try assumption.
  apply wf_bs_fin_iff in H1. apply wf_bs_fin_iff in H2.
  apply ls_inter_in; [exact (proj1 H1) | exact (proj1 H2) | split; assumption].
Qed.

Lemma bs_included_sound : forall s1 s2 b, wf_bs s1 ->
  bs_included s1 s2 = true -> bs_mem b s1 -> bs_mem b s2.
Proof.
  intros [| l1] [| l2] b H1 Hi Hb; simpl in *; try discriminate; try exact Hb.
  - apply (bs_mem_nonneg b (CvalTypes.BSFin l1) H1). exact Hb.
  - rewrite forallb_forall in Hi. apply existsb_eqb_iff. apply Hi. exact Hb.
Qed.

Lemma bs_included_fin : forall l1 l2,
  (forall b, In b l1 -> In b l2) ->
  bs_included (CvalTypes.BSFin l1) (CvalTypes.BSFin l2) = true.
Proof.
  intros l1 l2 H. simpl. apply forallb_forall. intros b Hb.
  apply existsb_eqb_iff. apply H. exact Hb.
Qed.

Lemma bs_included_refl : forall s, bs_included s s = true.
Proof.
  intros [| l]; [reflexivity |]. apply bs_included_fin. tauto.
Qed.

Lemma bs_intersects_sound : forall s1 s2 b,
  bs_mem b s1 -> bs_mem b s2 -> bs_intersects s1 s2 = true.
Proof.
  intros [| l1] [| l2] b H1 H2; simpl in *; try reflexivity.
  apply existsb_exists. exists b. split; [exact H1 | apply existsb_eqb_iff; exact H2].
Qed.

(** ========================================================================= *)
(** Section 2: Zone helpers                                                   *)
(** ========================================================================= *)

Definition zb_ok (k : Z) (s : int_intervals) : Prop :=
  0 <= k /\ wf_itvs s /\ s <> IItvBot.

Lemma wf_zmap_iff : forall m,
  wf_zone (ZMap m) <->
  sorted_keys m /\ forall k s, am_find k m = Some s -> zb_ok k s.
Proof.
  intros m. simpl. split.
  - intros [Hs Hf]. split; [exact Hs |].
    exact (proj1 (am_forall_find _ zb_ok m Hs) Hf).
  - intros [Hs Hf]. split; [exact Hs |].
    exact (proj2 (am_forall_find _ zb_ok m Hs) Hf).
Qed.

Lemma wf_zmap_find : forall m k s,
  wf_zone (ZMap m) -> am_find k m = Some s -> zb_ok k s.
Proof.
  intros m k s Hwf Hf. apply wf_zmap_iff in Hwf. apply (proj2 Hwf k s Hf).
Qed.

Lemma wf_zmap_sorted : forall m, wf_zone (ZMap m) -> sorted_keys m.
Proof. intros m H. exact (proj1 H). Qed.

Definition opt_gamma (o : option int_intervals) (p : Z) : Prop :=
  match o with
  | Some s => gamma_itvs s p
  | None => False
  end.

Lemma gamma_zmap_iff : forall m b p,
  gamma_zone (ZMap m) b p <-> opt_gamma (am_find b m) p.
Proof.
  intros m b p. simpl. destruct (am_find b m) as [s |]; simpl.
  - split; [intros [s' [E H]]; inversion E; subst; exact H | intros H; exists s; auto].
  - split; [intros [s' [E _]]; discriminate | contradiction].
Qed.

Lemma itv_nonbot_inhabited : forall s,
  wf_itvs s -> s <> IItvBot -> exists p, gamma_itvs s p.
Proof.
  intros [| | l] Hwf Hne.
  - congruence.
  - exists 0. exact I.
  - destruct Hwf as [Hl Hw]. exact (wf_itv_list_nonempty_inhabited l Hl Hw).
Qed.

Definition itv_nonbot (s : int_intervals) : option int_intervals :=
  if itv_is_bottom s then None else Some s.

Lemma itv_nonbot_some : forall s s',
  itv_nonbot s = Some s' -> s' = s /\ s <> IItvBot.
Proof.
  intros [| | l] s' H; unfold itv_nonbot in H; simpl in H; try discriminate;
    inversion H; subst; split; congruence.
Qed.

Lemma itv_nonbot_gamma : forall s p,
  opt_gamma (itv_nonbot s) p <-> gamma_itvs s p.
Proof.
  intros [| | l] p; unfold itv_nonbot; simpl; tauto.
Qed.

Lemma itv_diff_reduce : forall s1 s2 p,
  wf_itvs s1 -> wf_itvs s2 -> gamma_itvs (itv_diff s1 s2) p -> gamma_itvs s1 p.
Proof.
  intros s1 s2 p H1 H2 H.
  destruct s1 as [| | l1]; destruct s2 as [| | l2];
    try (apply (proj1 (itv_diff_finite_iff l1 l2 p H1 H2)) in H; exact (proj1 H));
    simpl in *; tauto.
Qed.

Lemma itv_join_nonbot : forall s1 s2, s1 <> IItvBot -> itv_join s1 s2 <> IItvBot.
Proof.
  intros [| | l1] [| | l2] H; simpl; congruence.
Qed.

(** ========================================================================= *)
(** Section 3: Bottom, top, inject, add, find                                 *)
(** ========================================================================= *)

Definition z_bottom : zone := ZMap [].
Definition z_top : zone := ZTop CvalTypes.BSTop 0.

(** Frama-C [is_bottom = equal bottom], [is_top = equal top] (structural,
    the origin is compared as well). *)
Definition z_is_bottom (z : zone) : bool :=
  match z with
  | ZMap [] => true
  | _ => false
  end.

Definition z_is_top (z : zone) : bool :=
  match z with
  | ZTop CvalTypes.BSTop o => Z.eqb o 0
  | _ => false
  end.

Theorem z_bottom_wf : wf_zone z_bottom.
Proof. split; [exact I | constructor]. Qed.

Theorem z_top_wf : wf_zone z_top.
Proof. exact I. Qed.

Theorem z_bottom_empty : forall b p, ~ gamma_zone z_bottom b p.
Proof. intros b p [s [E _]]. discriminate. Qed.

Theorem z_top_full : forall b p, 0 <= b -> gamma_zone z_top b p.
Proof. intros b p H. exact H. Qed.

Theorem z_is_bottom_sound : forall z,
  z_is_bottom z = true -> forall b p, ~ gamma_zone z b p.
Proof.
  intros [bs o | [| kv r]] H b p; simpl in H; try discriminate.
  apply z_bottom_empty.
Qed.

Theorem z_is_bottom_complete : forall m,
  wf_zone (ZMap m) -> (forall b p, ~ gamma_zone (ZMap m) b p) ->
  z_is_bottom (ZMap m) = true.
Proof.
  intros [| [k s] r] Hwf H; [reflexivity |]. exfalso.
  assert (Hf : am_find k ((k, s) :: r) = Some s) by (simpl; rewrite Z.eqb_refl; reflexivity).
  destruct (wf_zmap_find _ _ _ Hwf Hf) as (_ & Hw & Hn).
  destruct (itv_nonbot_inhabited s Hw Hn) as [p Hp].
  apply (H k p). exists s. split; assumption.
Qed.

Theorem z_is_top_sound : forall z,
  z_is_top z = true -> forall b p, 0 <= b -> gamma_zone z b p.
Proof.
  intros [[| l] o | m] H b p Hb; simpl in H; try discriminate. exact Hb.
Qed.

(** [inject b s]: bottom when [s] is bottom. *)
Definition z_inject (b : base_id) (s : int_intervals) : zone :=
  if itv_is_bottom s then ZMap [] else ZMap [(b, s)].

Theorem z_inject_wf : forall b s, 0 <= b -> wf_itvs s -> wf_zone (z_inject b s).
Proof.
  intros b s Hb Hs. unfold z_inject.
  destruct s as [| | l] eqn:Es; simpl; [apply z_bottom_wf | |];
    (split; [exact I | constructor; [| constructor]]); simpl;
    (split; [exact Hb | split; [exact Hs | discriminate]]).
Qed.

Theorem z_inject_iff : forall b s b' p,
  gamma_zone (z_inject b s) b' p <-> b' = b /\ gamma_itvs s p.
Proof.
  intros b s b' p. unfold z_inject.
  destruct (itv_is_bottom s) eqn:Eb; rewrite gamma_zmap_iff.
  - simpl. destruct s; simpl in Eb; try discriminate. simpl. tauto.
  - simpl. destruct (Z.eqb_spec b b') as [E | E]; simpl.
    + subst. tauto.
    + destruct (b' <? b); simpl; (split; [contradiction | intros [H _]; congruence]).
Qed.

(** [add b s z]: replace-binding semantics of [Make_MapSet_Lattice.add]
    ([remove] when [s] is bottom). *)
Definition z_add (b : base_id) (s : int_intervals) (z : zone) : zone :=
  if itv_is_bottom s then
    match z with
    | ZTop CvalTypes.BSTop _ => z
    | ZTop (CvalTypes.BSFin l) o => ZTop (CvalTypes.BSFin (ls_remove b l)) o
    | ZMap m => ZMap (am_remove b m)
    end
  else
    match z with
    | ZTop CvalTypes.BSTop _ => z
    | ZTop (CvalTypes.BSFin l) o => ZTop (CvalTypes.BSFin (ls_add b l)) o
    | ZMap m => ZMap (am_add b s m)
    end.

Theorem z_add_wf : forall b s z,
  0 <= b -> wf_itvs s -> wf_zone z -> wf_zone (z_add b s z).
Proof.
  intros b s z Hb Hs Hz. unfold z_add.
  destruct (itv_is_bottom s) eqn:Eb; destruct z as [[| l] o | m]; try exact Hz.
  - apply wf_bs_fin_iff in Hz. destruct Hz as [S P]. apply wf_bs_fin_iff.
    split; [apply ls_remove_sorted; exact S |].
    intros k Hk. apply ls_remove_in in Hk; [| exact S]. apply P. exact (proj2 Hk).
  - apply wf_zmap_iff in Hz. destruct Hz as [S P]. apply wf_zmap_iff.
    split; [apply am_remove_sorted; exact S |].
    intros k v Hf. rewrite am_find_remove in Hf by exact S.
    destruct (Z.eqb b k); [discriminate | apply P; exact Hf].
  - apply wf_bs_fin_iff in Hz. destruct Hz as [S P]. apply wf_bs_fin_iff.
    split; [apply ls_add_sorted; exact S |].
    intros k Hk. apply ls_add_in in Hk; [| exact S].
    destruct Hk as [Hk | Hk]; [lia | apply P; exact Hk].
  - apply wf_zmap_iff in Hz. destruct Hz as [S P]. apply wf_zmap_iff.
    split; [apply am_add_sorted; exact S |].
    intros k v Hf. rewrite am_find_add in Hf by exact S.
    destruct (Z.eqb_spec b k) as [E | E].
    + inversion Hf; subst. split; [exact Hb | split; [exact Hs |]].
      intros Hbot. subst. discriminate.
    + apply P. exact Hf.
Qed.

Theorem z_add_map_iff : forall b s m b' p,
  wf_zone (ZMap m) ->
  (gamma_zone (z_add b s (ZMap m)) b' p <->
   (b' = b /\ gamma_itvs s p) \/ (b' <> b /\ gamma_zone (ZMap m) b' p)).
Proof.
  intros b s m b' p Hz. pose proof (wf_zmap_sorted m Hz) as S.
  unfold z_add.
  destruct (itv_is_bottom s) eqn:Eb; rewrite !gamma_zmap_iff.
  - destruct s; simpl in Eb; try discriminate.
    rewrite am_find_remove by exact S. simpl.
    destruct (Z.eqb_spec b b') as [E | E]; simpl.
    + subst. split; [contradiction | intros [[_ []] | [H _]]; congruence].
    + split; [intros H; right; split; [congruence | exact H] |].
      intros [[_ []] | [_ H]]. exact H.
  - rewrite am_find_add by exact S.
    destruct (Z.eqb_spec b b') as [E | E]; simpl.
    + subst. split; [intros H; left; tauto |].
      intros [[_ H] | [H _]]; [exact H | congruence].
    + split; [intros H; right; split; [congruence | exact H] |].
      intros [[H _] | [_ H]]; [congruence | exact H].
Qed.

Theorem z_add_sound : forall b s z b' p,
  0 <= b -> wf_zone z ->
  (b' = b /\ gamma_itvs s p) \/ (b' <> b /\ gamma_zone z b' p) ->
  gamma_zone (z_add b s z) b' p.
Proof.
  intros b s [[| l] o | m] b' p Hb Hz H.
  - unfold z_add. destruct (itv_is_bottom s); simpl;
      (destruct H as [[E _] | [_ H]]; [subst; exact Hb | exact H]).
  - pose proof Hz as Hz'. apply wf_bs_fin_iff in Hz'. destruct Hz' as [S _].
    unfold z_add. destruct (itv_is_bottom s) eqn:Eb; simpl.
    + destruct H as [[_ Hp] | [Hne H]].
      * destruct s; simpl in Eb; try discriminate. contradiction.
      * apply ls_remove_in; [exact S | split; assumption].
    + apply ls_add_in; [exact S |].
      destruct H as [[E _] | [_ H]]; [left; exact E | right; exact H].
  - apply z_add_map_iff; assumption.
Qed.

(** [find b z]: top if [b] is in a Top set, bottom if absent. *)
Definition z_find (b : base_id) (z : zone) : int_intervals :=
  match z with
  | ZTop bs _ => if bs_memb b bs then IItvTop else IItvBot
  | ZMap m => match am_find b m with Some s => s | None => IItvBot end
  end.

Theorem z_find_wf : forall b z, wf_zone z -> wf_itvs (z_find b z).
Proof.
  intros b [bs o | m] Hz; simpl.
  - destruct (bs_memb b bs); exact I.
  - destruct (am_find b m) as [s |] eqn:E; [| exact I].
    exact (proj1 (proj2 (wf_zmap_find m b s Hz E))).
Qed.

Theorem z_find_sound : forall b z p, gamma_zone z b p -> gamma_itvs (z_find b z) p.
Proof.
  intros b [bs o | m] p H; simpl in *.
  - apply bs_memb_spec in H. rewrite H. exact I.
  - destruct H as [s [E Hp]]. rewrite E. exact Hp.
Qed.

Theorem z_find_map_iff : forall b m p,
  gamma_zone (ZMap m) b p <-> gamma_itvs (z_find b (ZMap m)) p.
Proof.
  intros b m p. rewrite gamma_zmap_iff. simpl.
  destruct (am_find b m); simpl; tauto.
Qed.

(** [mem_base b z]. *)
Definition z_mem_base (b : base_id) (z : zone) : bool :=
  match z with
  | ZTop bs _ => bs_memb b bs
  | ZMap m => match am_find b m with Some _ => true | None => false end
  end.

Theorem z_mem_base_map_iff : forall b m,
  wf_zone (ZMap m) ->
  (z_mem_base b (ZMap m) = true <-> exists p, gamma_zone (ZMap m) b p).
Proof.
  intros b m Hz. simpl. destruct (am_find b m) as [s |] eqn:E.
  - split; [| intros _; reflexivity]. intros _.
    destruct (wf_zmap_find m b s Hz E) as (_ & Hw & Hn).
    destruct (itv_nonbot_inhabited s Hw Hn) as [p Hp].
    exists p. exists s. split; [reflexivity | assumption].
  - split; [discriminate |]. intros [p [s [E' _]]]. congruence.
Qed.

Theorem z_mem_base_top_iff : forall b bs o,
  z_mem_base b (ZTop bs o) = true <-> bs_mem b bs.
Proof. intros b bs o. simpl. apply bs_memb_spec. Qed.

Theorem z_mem_base_sound : forall b z p,
  gamma_zone z b p -> z_mem_base b z = true.
Proof.
  intros b [bs o | m] p H; simpl in *.
  - apply bs_memb_spec. exact H.
  - destruct H as [s [E _]]. rewrite E. reflexivity.
Qed.

(** [get_bases z]. *)
Definition z_get_bases (z : zone) : base_set :=
  match z with
  | ZTop bs _ => bs
  | ZMap m => CvalTypes.BSFin (map fst m)
  end.

Theorem z_get_bases_wf : forall z, wf_zone z -> wf_bs (z_get_bases z).
Proof.
  intros [bs o | m] Hz; [exact Hz |]. simpl.
  apply wf_bs_fin_iff. split; [exact (proj1 Hz) |].
  intros b Hb. apply (am_keys_iff _ m b (proj1 Hz)) in Hb. destruct Hb as [s Hs].
  exact (proj1 (wf_zmap_find m b s Hz Hs)).
Qed.

Theorem z_get_bases_sound : forall z b p,
  wf_zone z -> gamma_zone z b p -> bs_mem b (z_get_bases z).
Proof.
  intros [bs o | m] b p Hz H; [exact H |]. simpl.
  destruct H as [s [E _]]. exact (am_find_some_key _ b s m (proj1 Hz) E).
Qed.

Lemma gamma_zmap_wf : forall m b p,
  wf_zone (ZMap m) -> gamma_zone (ZMap m) b p -> 0 <= b.
Proof.
  intros m b p Hz [s [E _]]. exact (proj1 (wf_zmap_find m b s Hz E)).
Qed.

Lemma gamma_zone_nonneg : forall z b p, wf_zone z -> gamma_zone z b p -> 0 <= b.
Proof.
  intros [bs o | m] b p Hz H; [exact (bs_mem_nonneg b bs Hz H) |].
  exact (gamma_zmap_wf m b p Hz H).
Qed.

(** Generic filtering of a zone map by a predicate on keys. *)

Lemma zmap_filter_wf : forall (g : Z -> int_intervals -> bool) m,
  wf_zone (ZMap m) -> wf_zone (ZMap (am_filter g m)).
Proof.
  intros g m Hz. pose proof (wf_zmap_sorted m Hz) as S. apply wf_zmap_iff.
  split; [apply am_filter_sorted; exact S |].
  intros k s Hf. rewrite am_find_filter in Hf by exact S.
  destruct (am_find k m) as [s0 |] eqn:E; [| discriminate].
  destruct (g k s0); [| discriminate]. inversion Hf; subst.
  exact (wf_zmap_find m k s Hz E).
Qed.

Lemma zmap_filter_key_iff : forall (g : Z -> bool) m b p,
  sorted_keys m ->
  (gamma_zone (ZMap (am_filter (fun k _ => g k) m)) b p <->
   g b = true /\ gamma_zone (ZMap m) b p).
Proof.
  intros g m b p S. rewrite !gamma_zmap_iff. rewrite am_find_filter by exact S.
  destruct (am_find b m) as [s |]; simpl.
  - destruct (g b); simpl.
    + split; [intros H; split; [reflexivity | exact H] | intros [_ H]; exact H].
    + split; [contradiction | intros [H _]; discriminate].
  - split; [contradiction | intros [_ H]; exact H].
Qed.

(** ========================================================================= *)
(** Section 4: [of_bases]                                                     *)
(** ========================================================================= *)

(** Bits of a base used by [of_bases]: [0 .. size - 1] when the size is
    known and positive, all bits when the size is unknown or for [NULL],
    nothing for a zero-size base.  Frama-C binds [inject_bounds 0 size]
    (inclusive), which contains one bit too many. *)
Definition base_bits (env : model_env) (b : base_id) : option int_intervals :=
  match bi_kind (env b) with
  | BKNull => Some IItvTop
  | _ =>
      match size_from_validity (bi_validity (env b)) with
      | Bottom => Some IItvTop
      | Value sz => if 0 <? sz then Some (IItvList [(0, sz - 1)]) else None
      end
  end.

Lemma base_bits_ok : forall env b s,
  0 <= b -> base_bits env b = Some s -> zb_ok b s.
Proof.
  intros env b s Hb H. unfold base_bits in H.
  assert (Htop : Some IItvTop = Some s -> zb_ok b s).
  { intros Hs. inversion Hs; subst. split; [exact Hb | split; [exact I | discriminate]]. }
  assert (Hgen : forall sz,
    (if 0 <? sz then Some (IItvList [(0, sz - 1)]) else None) = Some s -> zb_ok b s).
  { intros sz Hs. destruct (Z.ltb_spec 0 sz); [| discriminate]. inversion Hs; subst.
    split; [exact Hb |]. split; [| discriminate].
    split; [discriminate | simpl; split; [lia | exact I]]. }
  destruct (bi_kind (env b)); try exact (Htop H);
    (destruct (size_from_validity (bi_validity (env b))); [exact (Htop H) | exact (Hgen _ H)]).
Qed.

Fixpoint zob (env : model_env) (l : list base_id) : list (base_id * int_intervals) :=
  match l with
  | [] => []
  | b :: r =>
      if 0 <=? b then
        match base_bits env b with
        | Some s => am_add b s (zob env r)
        | None => zob env r
        end
      else zob env r
  end.

Lemma zob_sorted : forall env l, sorted_keys (zob env l).
Proof.
  intros env l. induction l as [| b r IH]; simpl; [exact I |].
  destruct (0 <=? b); [| exact IH].
  destruct (base_bits env b); [apply am_add_sorted; exact IH | exact IH].
Qed.

Lemma zob_find : forall env l k,
  am_find k (zob env l) =
  if (0 <=? k) && existsb (Z.eqb k) l then base_bits env k else None.
Proof.
  intros env l k. induction l as [| b r IH]; simpl.
  - rewrite andb_false_r. reflexivity.
  - destruct (Z.leb_spec 0 b) as [Hb | Hb].
    + destruct (base_bits env b) as [s |] eqn:Ebb.
      * rewrite am_find_add by apply zob_sorted. rewrite IH.
        destruct (Z.eqb_spec b k) as [E | E].
        -- subst k. rewrite Z.eqb_refl.
           replace (0 <=? b) with true by (symmetry; apply Z.leb_le; exact Hb).
           simpl. symmetry. exact Ebb.
        -- rewrite (proj2 (Z.eqb_neq k b)) by congruence. reflexivity.
      * rewrite IH. destruct (Z.eqb_spec k b) as [E | E].
        -- subst k. rewrite Ebb.
           repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
             reflexivity.
        -- reflexivity.
    + rewrite IH. destruct (Z.eqb_spec k b) as [E | E].
      * subst k. replace (0 <=? b) with false by (symmetry; apply Z.leb_gt; lia).
        reflexivity.
      * reflexivity.
Qed.

Definition z_of_bases (env : model_env) (l : list base_id) : zone := ZMap (zob env l).

Definition bit_in_base (env : model_env) (b : base_id) (p : Z) : Prop :=
  opt_gamma (base_bits env b) p.

Theorem z_of_bases_wf : forall env l, wf_zone (z_of_bases env l).
Proof.
  intros env l. apply wf_zmap_iff. split; [apply zob_sorted |].
  intros k s Hf. rewrite zob_find in Hf.
  destruct (Z.leb_spec 0 k) as [Hk | Hk]; simpl in Hf; [| discriminate].
  destruct (existsb (Z.eqb k) l); [| discriminate].
  exact (base_bits_ok env k s Hk Hf).
Qed.

Theorem z_of_bases_iff : forall env l b p,
  gamma_zone (z_of_bases env l) b p <-> In b l /\ 0 <= b /\ bit_in_base env b p.
Proof.
  intros env l b p. unfold z_of_bases. rewrite gamma_zmap_iff, zob_find.
  unfold bit_in_base. rewrite <- existsb_eqb_iff.
  destruct (Z.leb_spec 0 b) as [Hb | Hb]; simpl.
  - destruct (existsb (Z.eqb b) l); simpl.
    + split; [intros H; split; [reflexivity | split; assumption] | intros (_ & _ & H); exact H].
    + split; [contradiction | intros (H & _); discriminate].
  - split; [contradiction | intros (_ & H & _); lia].
Qed.

Theorem z_of_bases_covering : forall env l b p sz,
  In b l -> 0 <= b ->
  size_from_validity (bi_validity (env b)) = Value sz -> 0 <= p < sz ->
  gamma_zone (z_of_bases env l) b p.
Proof.
  intros env l b p sz Hin Hb Hsz Hp. apply z_of_bases_iff.
  split; [exact Hin | split; [exact Hb |]].
  unfold bit_in_base, base_bits.
  destruct (bi_kind (env b)); [exact I | ..]; rewrite Hsz;
    (destruct (Z.ltb_spec 0 sz); [simpl; left; lia | lia]).
Qed.

Theorem z_of_bases_covering_unknown : forall env l b p,
  In b l -> 0 <= b ->
  (bi_kind (env b) = BKNull \/ size_from_validity (bi_validity (env b)) = Bottom) ->
  gamma_zone (z_of_bases env l) b p.
Proof.
  intros env l b p Hin Hb Hk. apply z_of_bases_iff.
  split; [exact Hin | split; [exact Hb |]].
  unfold bit_in_base, base_bits.
  destruct Hk as [Hk | Hs]; [rewrite Hk; exact I |].
  destruct (bi_kind (env b)); [exact I | ..]; rewrite Hs; exact I.
Qed.

Theorem z_of_bases_precise : forall env l b p,
  gamma_zone (z_of_bases env l) b p ->
  In b l /\ 0 <= b /\
  forall sz, bi_kind (env b) <> BKNull ->
    size_from_validity (bi_validity (env b)) = Value sz -> 0 <= p < sz.
Proof.
  intros env l b p H. apply z_of_bases_iff in H. destruct H as (Hin & Hb & H).
  split; [exact Hin | split; [exact Hb |]].
  intros sz Hk Hsz. unfold bit_in_base, base_bits in H.
  destruct (bi_kind (env b)); [congruence | ..]; rewrite Hsz in H;
    (destruct (Z.ltb_spec 0 sz); simpl in H; [destruct H as [H | []]; lia | contradiction]).
Qed.

(** ========================================================================= *)
(** Section 5: Inclusion and join                                             *)
(** ========================================================================= *)

Definition z_is_included (z1 z2 : zone) : bool :=
  match z1, z2 with
  | ZTop s1 _, ZTop s2 _ => bs_included s1 s2
  | ZMap _, ZTop CvalTypes.BSTop _ => true
  | ZMap m, ZTop (CvalTypes.BSFin l) _ => forallb (fun kv => existsb (Z.eqb (fst kv)) l) m
  | ZTop _ _, ZMap _ => false
  | ZMap m1, ZMap m2 =>
      am_forall2 (fun _ a b => itv_is_included a b) (fun _ _ => false) (fun _ _ => true) m1 m2
  end.

Theorem z_is_included_sound : forall z1 z2,
  wf_zone z1 -> wf_zone z2 -> z_is_included z1 z2 = true ->
  forall b p, gamma_zone z1 b p -> gamma_zone z2 b p.
Proof.
  intros [s1 o1 | m1] [[| l2] o2 | m2] H1 H2 Hi b p Hg; simpl in Hi.
  - exact (bs_included_sound s1 _ b H1 Hi Hg).
  - exact (bs_included_sound s1 _ b H1 Hi Hg).
  - discriminate.
  - exact (gamma_zmap_wf m1 b p H1 Hg).
  - destruct Hg as [s [E _]]. rewrite forallb_forall in Hi.
    apply (am_find_In _ b s m1 (proj1 H1)) in E.
    pose proof (Hi _ E) as Hb. simpl in Hb. simpl. apply existsb_eqb_iff. exact Hb.
  - pose proof (proj1 (am_forall2_spec int_intervals int_intervals
      (fun _ a b => itv_is_included a b) (fun _ _ => false) (fun _ _ => true)
      m1 m2 (proj1 H1) (proj1 H2)) Hi) as Hall. clear Hi. rename Hall into Hi.
    specialize (Hi b). destruct Hg as [s [E Hp]]. rewrite E in Hi.
    destruct (am_find b m2) as [s2 |] eqn:E2; simpl in Hi; [| discriminate].
    exists s2. split; [exact E2 |].
    destruct (wf_zmap_find m1 b s H1 E) as (_ & Hw1 & _).
    destruct (wf_zmap_find m2 b s2 H2 E2) as (_ & Hw2 & _).
    exact (proj1 (itv_is_included_iff s s2 Hw1 Hw2) Hi p Hp).
Qed.

Theorem z_is_included_refl : forall z, wf_zone z -> z_is_included z z = true.
Proof.
  intros [s o | m] Hz; simpl; [apply bs_included_refl |].
  apply (am_forall2_spec _ _ _ _ _ m m (proj1 Hz) (proj1 Hz)).
  intros k. destruct (am_find k m) as [s |] eqn:E; simpl; [| exact I].
  destruct (wf_zmap_find m k s Hz E) as (_ & Hw & _).
  apply (itv_is_included_iff s s Hw Hw). tauto.
Qed.

Definition z_join_map (m1 m2 : list (base_id * int_intervals))
  : list (base_id * int_intervals) :=
  am_merge (fun _ a b => Some (itv_join a b)) (fun _ a => Some a) (fun _ b => Some b) m1 m2.

Lemma z_join_map_find : forall m1 m2 k,
  sorted_keys m1 -> sorted_keys m2 ->
  am_find k (z_join_map m1 m2) =
  match am_find k m1, am_find k m2 with
  | Some a, Some b => Some (itv_join a b)
  | Some a, None => Some a
  | None, o => o
  end.
Proof.
  intros m1 m2 k S1 S2. unfold z_join_map. rewrite am_find_merge by assumption.
  destruct (am_find k m1), (am_find k m2); reflexivity.
Qed.

Lemma z_join_map_wf : forall m1 m2,
  wf_zone (ZMap m1) -> wf_zone (ZMap m2) -> wf_zone (ZMap (z_join_map m1 m2)).
Proof.
  intros m1 m2 H1 H2. pose proof (wf_zmap_sorted m1 H1) as S1.
  pose proof (wf_zmap_sorted m2 H2) as S2.
  apply wf_zmap_iff. split; [apply am_merge_sorted; assumption |].
  intros k s Hf. rewrite z_join_map_find in Hf by assumption.
  destruct (am_find k m1) as [a |] eqn:E1; destruct (am_find k m2) as [c |] eqn:E2;
    try discriminate; inversion Hf; subst.
  - destruct (wf_zmap_find m1 k a H1 E1) as (Hk & Ha & Hna).
    destruct (wf_zmap_find m2 k c H2 E2) as (_ & Hc & _).
    split; [exact Hk | split; [apply itv_join_wf; assumption | apply itv_join_nonbot; exact Hna]].
  - exact (wf_zmap_find m1 k s H1 E1).
  - exact (wf_zmap_find m2 k s H2 E2).
Qed.

Lemma z_join_map_iff : forall m1 m2 b p,
  wf_zone (ZMap m1) -> wf_zone (ZMap m2) ->
  (gamma_zone (ZMap (z_join_map m1 m2)) b p <->
   gamma_zone (ZMap m1) b p \/ gamma_zone (ZMap m2) b p).
Proof.
  intros m1 m2 b p H1 H2. pose proof (wf_zmap_sorted m1 H1) as S1.
  pose proof (wf_zmap_sorted m2 H2) as S2.
  rewrite !gamma_zmap_iff. rewrite z_join_map_find by assumption.
  destruct (am_find b m1) as [a |] eqn:E1; destruct (am_find b m2) as [c |] eqn:E2;
    simpl; try tauto.
  destruct (wf_zmap_find m1 b a H1 E1) as (_ & Ha & _).
  destruct (wf_zmap_find m2 b c H2 E2) as (_ & Hc & _).
  apply itv_join_iff; assumption.
Qed.

(** Frama-C [join]: a Top set absorbs the keys of a map. *)
Definition z_join (z1 z2 : zone) : zone :=
  match z1, z2 with
  | ZTop s1 o1, ZTop s2 _ => ZTop (bs_union s1 s2) o1
  | ZTop CvalTypes.BSTop _, ZMap _ => z1
  | ZMap _, ZTop CvalTypes.BSTop _ => z2
  | ZTop (CvalTypes.BSFin l) o, ZMap m => ZTop (CvalTypes.BSFin (ls_union l (map fst m))) o
  | ZMap m, ZTop (CvalTypes.BSFin l) o => ZTop (CvalTypes.BSFin (ls_union (map fst m) l)) o
  | ZMap m1, ZMap m2 => ZMap (z_join_map m1 m2)
  end.

Lemma z_join_top_case : forall z1 z2 b p,
  match z1, z2 with
  | ZMap _, ZMap _ => True
  | _, _ =>
      gamma_zone (z_join z1 z2) b p <->
      bs_mem b (bs_union (z_get_bases z1) (z_get_bases z2))
  end.
Proof.
  intros [[| l1] o1 | m1] [[| l2] o2 | m2] b p; simpl; tauto.
Qed.

Theorem z_join_wf : forall z1 z2, wf_zone z1 -> wf_zone z2 -> wf_zone (z_join z1 z2).
Proof.
  intros z1 z2 H1 H2.
  pose proof (z_get_bases_wf z1 H1) as G1. pose proof (z_get_bases_wf z2 H2) as G2.
  pose proof (bs_union_wf _ _ G1 G2) as U.
  destruct z1 as [[| l1] o1 | m1]; destruct z2 as [[| l2] o2 | m2]; simpl in *;
    try exact U; try exact I.
  apply z_join_map_wf; assumption.
Qed.

Theorem z_join_sound : forall z1 z2 b p,
  wf_zone z1 -> wf_zone z2 ->
  gamma_zone z1 b p \/ gamma_zone z2 b p -> gamma_zone (z_join z1 z2) b p.
Proof.
  intros z1 z2 b p H1 H2 H.
  pose proof (z_join_top_case z1 z2 b p) as T.
  pose proof (z_get_bases_wf z1 H1) as G1. pose proof (z_get_bases_wf z2 H2) as G2.
  assert (Hu : bs_mem b (bs_union (z_get_bases z1) (z_get_bases z2))).
  { apply bs_union_mem; [exact G1 | exact G2 |].
    destruct H as [H | H]; [left; exact (z_get_bases_sound z1 b p H1 H)
                           | right; exact (z_get_bases_sound z2 b p H2 H)]. }
  destruct z1 as [s1 o1 | m1]; destruct z2 as [s2 o2 | m2];
    try (apply (proj2 T); exact Hu).
  apply z_join_map_iff; assumption.
Qed.

Theorem z_join_included_l : forall z1 z2,
  wf_zone z1 -> wf_zone z2 -> z_is_included z1 (z_join z1 z2) = true.
Proof.
  intros [[| l1] o1 | m1] [[| l2] o2 | m2] H1 H2; simpl; try reflexivity.
  - apply bs_included_fin. intros b Hb.
    apply ls_union_in; [exact (proj1 H1) | exact (proj1 H2) | left; exact Hb].
  - apply bs_included_fin. intros b Hb.
    apply ls_union_in; [exact (proj1 H1) | exact (proj1 H2) | left; exact Hb].
  - apply forallb_forall. intros [k s] Hin. simpl. apply existsb_eqb_iff.
    apply ls_union_in; [exact (proj1 H1) | exact (proj1 H2) |].
    left. apply in_map_iff. exists (k, s). split; [reflexivity | exact Hin].
  - pose proof (wf_zmap_sorted m1 H1) as S1. pose proof (wf_zmap_sorted m2 H2) as S2.
    apply (am_forall2_spec _ _ _ _ _ m1 (z_join_map m1 m2) S1
             (am_merge_sorted _ _ _ _ _ _ m1 m2 S1 S2)).
    intros k. rewrite z_join_map_find by assumption.
    destruct (am_find k m1) as [a |] eqn:E1; destruct (am_find k m2) as [c |] eqn:E2;
      simpl; try exact I; try reflexivity.
    + destruct (wf_zmap_find m1 k a H1 E1) as (_ & Ha & _).
      destruct (wf_zmap_find m2 k c H2 E2) as (_ & Hc & _).
      apply (itv_is_included_iff a (itv_join a c) Ha (itv_join_wf a c Ha Hc)).
      intros p Hp. apply itv_join_iff; [exact Ha | exact Hc | left; exact Hp].
    + destruct (wf_zmap_find m1 k a H1 E1) as (_ & Ha & _).
      apply (itv_is_included_iff a a Ha Ha). tauto.
Qed.

(** ========================================================================= *)
(** Section 6: Narrow, diff                                                   *)
(** ========================================================================= *)

Definition z_narrow_map (m1 m2 : list (base_id * int_intervals))
  : list (base_id * int_intervals) :=
  am_merge (fun _ a b => itv_nonbot (itv_narrow a b)) (fun _ _ => None) (fun _ _ => None) m1 m2.

Definition z_narrow (z1 z2 : zone) : zone :=
  match z1, z2 with
  | ZTop s1 o1, ZTop s2 _ => ZTop (bs_inter s1 s2) o1
  | ZTop CvalTypes.BSTop _, ZMap _ => z2
  | ZMap _, ZTop CvalTypes.BSTop _ => z1
  | ZTop (CvalTypes.BSFin l) _, ZMap m
  | ZMap m, ZTop (CvalTypes.BSFin l) _ => ZMap (am_filter (fun k _ => existsb (Z.eqb k) l) m)
  | ZMap m1, ZMap m2 => ZMap (z_narrow_map m1 m2)
  end.

Theorem z_narrow_wf : forall z1 z2, wf_zone z1 -> wf_zone z2 -> wf_zone (z_narrow z1 z2).
Proof.
  intros [[| l1] o1 | m1] [[| l2] o2 | m2] H1 H2; cbn [z_narrow];
    try exact (bs_inter_wf _ _ H1 H2); try exact H1; try exact H2;
    try (apply zmap_filter_wf; assumption).
  pose proof (wf_zmap_sorted m1 H1) as S1. pose proof (wf_zmap_sorted m2 H2) as S2.
  apply wf_zmap_iff. split; [apply am_merge_sorted; assumption |].
  intros k s Hf. unfold z_narrow_map in Hf. rewrite am_find_merge in Hf by assumption.
  destruct (am_find k m1) as [a |] eqn:E1; destruct (am_find k m2) as [c |] eqn:E2;
    simpl in Hf; try discriminate.
  apply itv_nonbot_some in Hf. destruct Hf as [Hs Hn]. subst s.
  destruct (wf_zmap_find m1 k a H1 E1) as (Hk & Ha & _).
  destruct (wf_zmap_find m2 k c H2 E2) as (_ & Hc & _).
  split; [exact Hk | split; [apply itv_narrow_wf; assumption | exact Hn]].
Qed.

Theorem z_narrow_sound : forall z1 z2 b p,
  wf_zone z1 -> wf_zone z2 ->
  gamma_zone z1 b p -> gamma_zone z2 b p -> gamma_zone (z_narrow z1 z2) b p.
Proof.
  intros [[| l1] o1 | m1] [[| l2] o2 | m2] b p H1 H2 G1 G2; cbn [z_narrow];
    try exact (bs_inter_mem _ _ b H1 H2 G1 G2); try exact G1; try exact G2.
  - apply zmap_filter_key_iff; [exact (proj1 H2) |].
    split; [apply existsb_eqb_iff; exact G1 | exact G2].
  - apply zmap_filter_key_iff; [exact (proj1 H1) |].
    split; [apply existsb_eqb_iff; exact G2 | exact G1].
  - pose proof (wf_zmap_sorted m1 H1) as S1. pose proof (wf_zmap_sorted m2 H2) as S2.
    destruct G1 as [a [E1 Ha]]. destruct G2 as [c [E2 Hc]].
    apply gamma_zmap_iff. unfold z_narrow_map. rewrite am_find_merge by assumption.
    rewrite E1, E2. simpl. apply itv_nonbot_gamma.
    destruct (wf_zmap_find m1 b a H1 E1) as (_ & Wa & _).
    destruct (wf_zmap_find m2 b c H2 E2) as (_ & Wc & _).
    apply itv_narrow_iff; [exact Wa | exact Wc | split; assumption].
Qed.

Definition z_diff_map (m1 m2 : list (base_id * int_intervals))
  : list (base_id * int_intervals) :=
  am_merge (fun _ a b => itv_nonbot (itv_diff a b)) (fun _ a => Some a) (fun _ _ => None) m1 m2.

(** Frama-C returns [t1] whenever one side is Top.  We keep that for a Top
    left operand, and are exactly precise for a map minus a Top: all bases
    of a [BSTop] set, or the listed bases of a [BSFin] set, are removed. *)
Definition z_diff (z1 z2 : zone) : zone :=
  match z1, z2 with
  | ZTop _ _, _ => z1
  | ZMap _, ZTop CvalTypes.BSTop _ => ZMap []
  | ZMap m, ZTop (CvalTypes.BSFin l) _ =>
      ZMap (am_filter (fun k _ => negb (existsb (Z.eqb k) l)) m)
  | ZMap m1, ZMap m2 => ZMap (z_diff_map m1 m2)
  end.

Lemma z_diff_map_find : forall m1 m2 k,
  sorted_keys m1 -> sorted_keys m2 ->
  am_find k (z_diff_map m1 m2) =
  match am_find k m1, am_find k m2 with
  | Some a, Some b => itv_nonbot (itv_diff a b)
  | Some a, None => Some a
  | None, _ => None
  end.
Proof.
  intros m1 m2 k S1 S2. unfold z_diff_map. rewrite am_find_merge by assumption.
  destruct (am_find k m1), (am_find k m2); reflexivity.
Qed.

Theorem z_diff_wf : forall z1 z2, wf_zone z1 -> wf_zone z2 -> wf_zone (z_diff z1 z2).
Proof.
  intros [s1 o1 | m1] [[| l2] o2 | m2] H1 H2; simpl; try exact H1;
    try apply z_bottom_wf; try (apply zmap_filter_wf; exact H1).
  pose proof (wf_zmap_sorted m1 H1) as S1. pose proof (wf_zmap_sorted m2 H2) as S2.
  apply wf_zmap_iff. split; [apply am_merge_sorted; assumption |].
  intros k s Hf. rewrite z_diff_map_find in Hf by assumption.
  destruct (am_find k m1) as [a |] eqn:E1; [| discriminate].
  destruct (am_find k m2) as [c |] eqn:E2.
  - apply itv_nonbot_some in Hf. destruct Hf as [Hs Hn]. subst s.
    destruct (wf_zmap_find m1 k a H1 E1) as (Hk & Ha & _).
    destruct (wf_zmap_find m2 k c H2 E2) as (_ & Hc & _).
    split; [exact Hk | split; [apply itv_diff_wf; assumption | exact Hn]].
  - inversion Hf; subst. exact (wf_zmap_find m1 k s H1 E1).
Qed.

Theorem z_diff_sound : forall z1 z2 b p,
  wf_zone z1 -> wf_zone z2 ->
  gamma_zone z1 b p -> ~ gamma_zone z2 b p -> gamma_zone (z_diff z1 z2) b p.
Proof.
  intros [s1 o1 | m1] [[| l2] o2 | m2] b p H1 H2 G1 G2; simpl z_diff; try exact G1.
  - exfalso. apply G2. exact (gamma_zmap_wf m1 b p H1 G1).
  - apply zmap_filter_key_iff; [exact (proj1 H1) |]. split; [| exact G1].
    apply negb_true_iff. apply existsb_eqb_false. exact G2.
  - pose proof (wf_zmap_sorted m1 H1) as S1. pose proof (wf_zmap_sorted m2 H2) as S2.
    destruct G1 as [a [E1 Ha]].
    apply gamma_zmap_iff. rewrite z_diff_map_find by assumption. rewrite E1.
    destruct (am_find b m2) as [c |] eqn:E2; simpl; [| exact Ha].
    apply itv_nonbot_gamma.
    destruct (wf_zmap_find m1 b a H1 E1) as (_ & Wa & _).
    destruct (wf_zmap_find m2 b c H2 E2) as (_ & Wc & _).
    apply itv_diff_sound; [exact Wa | exact Wc | exact Ha |].
    intros Hc. apply G2. exists c. split; assumption.
Qed.

Theorem z_diff_reduce : forall z1 z2 b p,
  wf_zone z1 -> wf_zone z2 ->
  gamma_zone (z_diff z1 z2) b p -> gamma_zone z1 b p.
Proof.
  intros [s1 o1 | m1] [[| l2] o2 | m2] b p H1 H2 G; simpl z_diff in G; try exact G.
  - exfalso. exact (z_bottom_empty b p G).
  - apply zmap_filter_key_iff in G; [exact (proj2 G) | exact (proj1 H1)].
  - pose proof (wf_zmap_sorted m1 H1) as S1. pose proof (wf_zmap_sorted m2 H2) as S2.
    apply gamma_zmap_iff in G. rewrite z_diff_map_find in G by assumption.
    apply gamma_zmap_iff.
    destruct (am_find b m1) as [a |] eqn:E1; [| contradiction].
    destruct (am_find b m2) as [c |] eqn:E2; [| exact G].
    apply itv_nonbot_gamma in G. simpl.
    destruct (wf_zmap_find m1 b a H1 E1) as (_ & Wa & _).
    destruct (wf_zmap_find m2 b c H2 E2) as (_ & Wc & _).
    exact (itv_diff_reduce a c p Wa Wc G).
Qed.

(** ========================================================================= *)
(** Section 7: Intersection tests                                             *)
(** ========================================================================= *)

Definition zmap_intersects (m1 m2 : list (base_id * int_intervals)) : bool :=
  existsb (fun kv => match am_find (fst kv) m2 with
                     | Some s2 => itv_intersects (snd kv) s2
                     | None => false
                     end) m1.

Definition z_intersects (z1 z2 : zone) : bool :=
  match z1, z2 with
  | ZTop s1 _, ZTop s2 _ => bs_intersects s1 s2
  | ZTop CvalTypes.BSTop _, ZMap m
  | ZMap m, ZTop CvalTypes.BSTop _ => match m with [] => false | _ :: _ => true end
  | ZTop (CvalTypes.BSFin l) _, ZMap m
  | ZMap m, ZTop (CvalTypes.BSFin l) _ => existsb (fun kv => existsb (Z.eqb (fst kv)) l) m
  | ZMap m1, ZMap m2 => zmap_intersects m1 m2
  end.

Lemma zmap_nonempty : forall m b p, gamma_zone (ZMap m) b p ->
  match m with [] => false | _ :: _ => true end = true.
Proof.
  intros [| kv r] b p [s [E _]]; [discriminate | reflexivity].
Qed.

Lemma zmap_in_set : forall m l b p,
  wf_zone (ZMap m) -> gamma_zone (ZMap m) b p -> In b l ->
  existsb (fun kv => existsb (Z.eqb (fst kv)) l) m = true.
Proof.
  intros m l b p Hz [s [E _]] Hin. apply existsb_exists. exists (b, s).
  split; [apply (am_find_In _ b s m (proj1 Hz)); exact E |].
  simpl. apply existsb_eqb_iff. exact Hin.
Qed.

Lemma zmap_intersects_iff : forall m1 m2,
  wf_zone (ZMap m1) -> wf_zone (ZMap m2) ->
  (zmap_intersects m1 m2 = true <->
   exists b p, gamma_zone (ZMap m1) b p /\ gamma_zone (ZMap m2) b p).
Proof.
  intros m1 m2 H1 H2. unfold zmap_intersects. rewrite existsb_exists. split.
  - intros [[k s1] [Hin Hx]]. simpl in Hx.
    destruct (am_find k m2) as [s2 |] eqn:E2; [| discriminate].
    apply (am_find_In _ k s1 m1 (proj1 H1)) in Hin.
    destruct (wf_zmap_find m1 k s1 H1 Hin) as (_ & W1 & _).
    destruct (wf_zmap_find m2 k s2 H2 E2) as (_ & W2 & _).
    apply (itv_intersects_iff s1 s2 W1 W2) in Hx. destruct Hx as [p [P1 P2]].
    exists k, p. split; [exists s1; split; assumption | exists s2; split; assumption].
  - intros (b & p & [s1 [E1 P1]] & [s2 [E2 P2]]).
    exists (b, s1). split; [apply (am_find_In _ b s1 m1 (proj1 H1)); exact E1 |].
    simpl. rewrite E2.
    destruct (wf_zmap_find m1 b s1 H1 E1) as (_ & W1 & _).
    destruct (wf_zmap_find m2 b s2 H2 E2) as (_ & W2 & _).
    apply (itv_intersects_iff s1 s2 W1 W2). exists p. split; assumption.
Qed.

Theorem z_intersects_sound : forall z1 z2,
  wf_zone z1 -> wf_zone z2 ->
  (exists b p, gamma_zone z1 b p /\ gamma_zone z2 b p) -> z_intersects z1 z2 = true.
Proof.
  intros [[| l1] o1 | m1] [[| l2] o2 | m2] H1 H2 (b & p & G1 & G2); simpl z_intersects.
  - reflexivity.
  - reflexivity.
  - exact (zmap_nonempty m2 b p G2).
  - reflexivity.
  - exact (bs_intersects_sound _ _ b G1 G2).
  - exact (zmap_in_set m2 l1 b p H2 G2 G1).
  - exact (zmap_nonempty m1 b p G1).
  - exact (zmap_in_set m1 l2 b p H1 G1 G2).
  - apply zmap_intersects_iff; [exact H1 | exact H2 | exists b, p; split; assumption].
Qed.

Theorem z_intersects_map_iff : forall m1 m2,
  wf_zone (ZMap m1) -> wf_zone (ZMap m2) ->
  (z_intersects (ZMap m1) (ZMap m2) = true <->
   exists b p, gamma_zone (ZMap m1) b p /\ gamma_zone (ZMap m2) b p).
Proof. intros m1 m2 H1 H2. exact (zmap_intersects_iff m1 m2 H1 H2). Qed.

(** [valid_intersects]: Frama-C defines it as [intersects] ("assuming both
    zones contain only valid bases").  Ours only considers the bits that
    are within the validity bounds of their base. *)
Definition valid_itvs (env : model_env) (b : base_id) : int_intervals :=
  match validity_bounds (bi_validity (env b)) with
  | Some (lo, hi) => itv_inject_bounds lo hi
  | None => IItvBot
  end.

Definition valid_bit (env : model_env) (b : base_id) (p : Z) : Prop :=
  exists lo hi, validity_bounds (bi_validity (env b)) = Some (lo, hi) /\ lo <= p <= hi.

Lemma valid_itvs_wf : forall env b, wf_itvs (valid_itvs env b).
Proof.
  intros env b. unfold valid_itvs.
  destruct (validity_bounds (bi_validity (env b))) as [[lo hi] |];
    [apply itv_inject_bounds_wf | exact I].
Qed.

Lemma valid_itvs_iff : forall env b p,
  gamma_itvs (valid_itvs env b) p <-> valid_bit env b p.
Proof.
  intros env b p. unfold valid_itvs, valid_bit.
  destruct (validity_bounds (bi_validity (env b))) as [[lo hi] |].
  - rewrite itv_inject_bounds_iff. split.
    + intros H. exists lo, hi. split; [reflexivity | exact H].
    + intros (lo' & hi' & E & H). inversion E; subst. exact H.
  - simpl. split; [contradiction | intros (lo & hi & E & _); discriminate].
Qed.

Definition z_valid_intersects (env : model_env) (z1 z2 : zone) : bool :=
  match z1, z2 with
  | ZMap m1, ZMap m2 =>
      existsb (fun kv => match am_find (fst kv) m2 with
                         | Some s2 => itv_intersects (itv_narrow (snd kv) (valid_itvs env (fst kv))) s2
                         | None => false
                         end) m1
  | _, _ => z_intersects z1 z2
  end.

Theorem z_valid_intersects_sound : forall env z1 z2,
  wf_zone z1 -> wf_zone z2 ->
  (exists b p, valid_bit env b p /\ gamma_zone z1 b p /\ gamma_zone z2 b p) ->
  z_valid_intersects env z1 z2 = true.
Proof.
  intros env z1 z2 H1 H2 (b & p & V & G1 & G2).
  destruct z1 as [s1 o1 | m1]; destruct z2 as [s2 o2 | m2];
    try (apply z_intersects_sound; [exact H1 | exact H2 | exists b, p; split; assumption]).
  simpl. destruct G1 as [a [E1 P1]]. destruct G2 as [c [E2 P2]].
  apply existsb_exists. exists (b, a).
  split; [apply (am_find_In _ b a m1 (proj1 H1)); exact E1 |]. simpl. rewrite E2.
  destruct (wf_zmap_find m1 b a H1 E1) as (_ & W1 & _).
  destruct (wf_zmap_find m2 b c H2 E2) as (_ & W2 & _).
  pose proof (valid_itvs_wf env b) as Wv.
  apply (itv_intersects_iff _ c (itv_narrow_wf a _ W1 Wv) W2).
  exists p. split; [| exact P2].
  apply itv_narrow_iff; [exact W1 | exact Wv | split; [exact P1 | apply valid_itvs_iff; exact V]].
Qed.

Theorem z_valid_intersects_intersects : forall env z1 z2,
  wf_zone z1 -> wf_zone z2 ->
  z_valid_intersects env z1 z2 = true -> z_intersects z1 z2 = true.
Proof.
  intros env z1 z2 H1 H2 H.
  destruct z1 as [s1 o1 | m1]; destruct z2 as [s2 o2 | m2]; try exact H.
  simpl in H. apply existsb_exists in H. destruct H as [[k a] [Hin Hx]]. simpl in Hx.
  destruct (am_find k m2) as [c |] eqn:E2; [| discriminate].
  apply (am_find_In _ k a m1 (proj1 H1)) in Hin.
  destruct (wf_zmap_find m1 k a H1 Hin) as (_ & W1 & _).
  destruct (wf_zmap_find m2 k c H2 E2) as (_ & W2 & _).
  pose proof (valid_itvs_wf env k) as Wv.
  apply (itv_intersects_iff _ c (itv_narrow_wf a _ W1 Wv) W2) in Hx.
  destruct Hx as [p [P1 P2]]. apply (itv_narrow_iff a _ p W1 Wv) in P1.
  apply z_intersects_sound; [exact H1 | exact H2 |].
  exists k, p. split; [exists a; split; [exact Hin | exact (proj1 P1)] | exists c; split; assumption].
Qed.

(** ========================================================================= *)
(** Section 8: Filtering and link                                             *)
(** ========================================================================= *)

Definition z_filter_base (f : base_id -> bool) (z : zone) : zone :=
  match z with
  | ZTop CvalTypes.BSTop _ => z
  | ZTop (CvalTypes.BSFin l) o => ZTop (CvalTypes.BSFin (ls_filter f l)) o
  | ZMap m => ZMap (am_filter (fun k _ => f k) m)
  end.

Theorem z_filter_base_wf : forall f z, wf_zone z -> wf_zone (z_filter_base f z).
Proof.
  intros f [[| l] o | m] Hz; simpl; [exact I | | apply zmap_filter_wf; exact Hz].
  apply wf_bs_fin_iff in Hz. destruct Hz as [S P]. apply wf_bs_fin_iff.
  split; [apply ls_filter_sorted; exact S |].
  intros b Hb. apply ls_filter_in in Hb; [apply P; exact (proj2 Hb) | exact S].
Qed.

Theorem z_filter_base_fin_iff : forall f l o b p,
  wf_zone (ZTop (CvalTypes.BSFin l) o) ->
  (gamma_zone (z_filter_base f (ZTop (CvalTypes.BSFin l) o)) b p <->
   f b = true /\ gamma_zone (ZTop (CvalTypes.BSFin l) o) b p).
Proof.
  intros f l o b p Hz. apply wf_bs_fin_iff in Hz. simpl. apply ls_filter_in. exact (proj1 Hz).
Qed.

Theorem z_filter_base_map_iff : forall f m b p,
  wf_zone (ZMap m) ->
  (gamma_zone (z_filter_base f (ZMap m)) b p <-> f b = true /\ gamma_zone (ZMap m) b p).
Proof.
  intros f m b p Hz. simpl. apply zmap_filter_key_iff. exact (proj1 Hz).
Qed.

Theorem z_filter_base_sound : forall f z b p,
  wf_zone z -> f b = true -> gamma_zone z b p -> gamma_zone (z_filter_base f z) b p.
Proof.
  intros f [[| l] o | m] b p Hz Hf G.
  - exact G.
  - apply z_filter_base_fin_iff; [exact Hz | split; assumption].
  - apply z_filter_base_map_iff; [exact Hz | split; assumption].
Qed.

Theorem z_filter_base_reduce : forall f z b p,
  wf_zone z -> gamma_zone (z_filter_base f z) b p -> gamma_zone z b p.
Proof.
  intros f [[| l] o | m] b p Hz G.
  - exact G.
  - apply z_filter_base_fin_iff in G; [exact (proj2 G) | exact Hz].
  - apply z_filter_base_map_iff in G; [exact (proj2 G) | exact Hz].
Qed.

(** [link]: under-approximation of the union
    ([Lattice_type.With_Under_Approximation]).  Mirrors Frama-C: a Top
    operand against a map is returned as is; Map/Map uses the per-base
    exact union. *)
Definition z_link (z1 z2 : zone) : zone :=
  match z1, z2 with
  | ZTop _ _, ZMap _ => z1
  | ZMap _, ZTop _ _ => z2
  | ZTop s1 o1, ZTop s2 _ => ZTop (bs_union s1 s2) o1
  | ZMap m1, ZMap m2 => ZMap (z_join_map m1 m2)
  end.

Theorem z_link_wf : forall z1 z2, wf_zone z1 -> wf_zone z2 -> wf_zone (z_link z1 z2).
Proof.
  intros [s1 o1 | m1] [s2 o2 | m2] H1 H2; simpl; try assumption.
  - apply bs_union_wf; assumption.
  - apply z_join_map_wf; assumption.
Qed.

Theorem z_link_under : forall z1 z2 b p,
  wf_zone z1 -> wf_zone z2 ->
  gamma_zone (z_link z1 z2) b p -> gamma_zone z1 b p \/ gamma_zone z2 b p.
Proof.
  intros [s1 o1 | m1] [s2 o2 | m2] b p H1 H2 G; simpl z_link in G.
  - apply (bs_union_mem s1 s2 b H1 H2). exact G.
  - left. exact G.
  - right. exact G.
  - apply z_join_map_iff; assumption.
Qed.
